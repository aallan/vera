"""The class instrument for #2137: a pure built-in has one result for each
list of arguments, and the verifier says nothing else of that result.

The class is every built-in of the registry, in every place a pair of its
calls can stand.  `BUILTIN_NAMES` is the registry, and whether a built-in is
pure is its record's own effect row, so a built-in added later is a row of
this matrix without a line here.

- `COLUMNS` is where the two calls stand, on arguments that are equal: the row
  is proved.  A built-in whose calls the rule does not reach (`_reached`) is
  held to the run-time check instead, so the test fails when that changes.
- `test_no_claim_about_the_value` holds what must not be proved: calls on
  arguments nothing shows equal, and a claim that depends on the value.  Where
  the verifier has no model of the built-in, neither may be refuted either:
  the counterexample would name a value the built-in does not give.
- `test_every_argument_is_read` is the same for two calls that differ in one
  argument, each position in turn, and `test_an_argument_with_no_term` for a
  call on an argument the verifier has no term for.
- `test_a_premise_alone_refutes_nothing` has the result in a premise and not
  in the goal: what an argument owes a callee.
- `test_a_run_gives_one_result` is the oracle.  It reads nothing of the
  verifier: it runs each pure built-in twice on arguments built twice, and
  compares what the two results print.
"""
from __future__ import annotations

import random
import re
from collections.abc import Callable
from pathlib import Path
from typing import NamedTuple

import pytest

from tests import pipeline
from vera.builtins import BUILTINS, Inline, listed_builtins
from vera.obligations.session import VerificationSession
from vera.smt import SmtContext
from vera.types import (
    INT,
    AdtType,
    FunctionType,
    PureEffectRow,
    Type,
    pretty_type,
    substitute,
)

pytestmark = pytest.mark.matrix(decides=["vera/smt.py", "vera/verifier.py"])

ROOT = Path(__file__).parent.parent
BUILTIN_NAMES = listed_builtins()
PURE_NAMES = [name for name in BUILTIN_NAMES
              if isinstance(BUILTINS[name].signature.effect, PureEffectRow)]


def fn(signature: str, body: str, *, requires: str = "true",
       ensures: str = "true", effects: str = "effects(pure)",
       visibility: str = "private ") -> str:
    return (f"{visibility}fn {signature}\n  requires({requires})\n"
            f"  ensures({ensures})\n  {effects}\n{{\n  {body}\n}}\n\n")


def rows(program: str | Path, kind: str,
         owner: str = "same", claim: str = "") -> list[tuple[str, str]]:
    """The (status, code) of each row of *kind* in *owner* whose text starts
    with *claim*, bar the trivial ones."""
    verified = pipeline.verify(program)
    assert verified.ran, verified.checked.errors
    return [(o.status, o.error_code) for o in verified.obligations
            if o.kind == kind and o.fn_name == owner
            and o.expr_text.startswith(claim)
            and o.expr_text not in ("requires(true)", "ensures(true)", "true")]


PROVED = [("verified", "")]


# =====================================================================
# A built-in's call, written from its record
# =====================================================================

def slots(types: list[str]) -> list[str]:
    """The reference to each parameter of a list of *types*."""
    return [f"@{t}.{types[i + 1:].count(t)}" for i, t in enumerate(types)]


class Call:
    """A built-in at its signature, every type variable an `Int`."""

    def __init__(self, name: str) -> None:
        signature = BUILTINS[name].signature
        at = {v: INT for v in signature.forall or ()}
        self.name = name
        self.params = [substitute(p, at) for p in signature.params]
        self.ret = pretty_type(substitute(signature.ret, at))
        self.pure = isinstance(signature.effect, PureEffectRow)
        self.effects = "effects(pure)" if self.pure else "effects(<Async>)"
        #: A function type is written by an alias, as a slot needs a name.
        aliases: dict[str, str] = {}
        self.types = []
        for param in self.params:
            text = pretty_type(param)
            if isinstance(param, FunctionType):
                text = aliases.setdefault(text, f"F{len(aliases)}")
            self.types.append(text)
        self.declares = "".join(
            f"type {alias} = {text};\n\n" for text, alias in aliases.items())
        #: What reads the result, whatever its type: a function of it.
        self.declares += fn(f"told(@{self.ret} -> @Bool)", "true")

    def text(self, copies: int = 1, copy: int = 0) -> str:
        """The call on the parameters of `signature(copies)`: the copy'th of
        the lists of arguments that it holds."""
        start = copy * len(self.types)
        return self.on(slots(self.types * copies)[
            start:start + len(self.types)])

    def on(self, arguments: list[str]) -> str:
        return f"{self.name}({', '.join(arguments)})"

    def signature(self, copies: int = 1) -> str:
        params = ", ".join(f"@{t}" for t in self.types * copies) or "@Unit"
        return f"same({params} -> @Bool)"


def _body(call: Call) -> tuple[str, str]:
    one = call.text()
    return "ensures", call.declares + fn(
        call.signature(), f"told({one}) == told({one})",
        ensures="@Bool.result", effects=call.effects)


def _requires(call: Call) -> tuple[str, str]:
    return "requires", call.declares + fn(
        call.signature(), "true", requires=f"told({call.text()})")


def _ensures(call: Call) -> tuple[str, str]:
    one = f"told({call.text()})"
    return "ensures", call.declares + fn(
        call.signature(), "true", requires=one, ensures=one)


def _passed_on(call: Call) -> tuple[str, str]:
    return "call_pre", call.declares + fn(
        f"need(@{call.ret} -> @Bool)", "true",
        requires=f"told(@{call.ret}.0)") + fn(
        call.signature(), f"need({call.text()})",
        requires=f"told({call.text()})")


COLUMNS: dict[str, Callable[[Call], tuple[str, str]]] = {
    "body": _body, "requires": _requires, "ensures": _ensures,
    "passed_on": _passed_on,
}


def _modelled(name: str, program: str,
              monkeypatch: pytest.MonkeyPatch) -> tuple[bool, list[tuple[str, str]]]:
    """Whether the verifier has a model of *name*'s call in *program*, read
    off the verifier, and the program's `ensures` rows."""
    modelled: set[bool] = set()
    model = SmtContext._builtin_model

    def seen(self, call, env):  # type: ignore[no-untyped-def]
        term = model(self, call, env)
        if call.name == name:
            modelled.add(term is not None)
        return term

    monkeypatch.setattr(SmtContext, "_builtin_model", seen)
    found = rows(program, "ensures")
    assert len(modelled) == 1, (name, modelled)
    return modelled.pop(), found


#: The result types the solver has no sort for, so that a call of one has no
#: term at all (spec §6.4.2).
NO_SORT = re.compile(
    r"\b(Byte|Decimal|Json|HtmlNode|MdBlock)\b|\b(Option|Result)<Array<")


def _reached(call: Call, modelled: bool) -> bool:
    """Whether the rule reaches a call of *call*'s built-in (spec §6.4.2).

    Two kinds it does not: a generic that code generation lowers itself, of
    which the verifier cannot name the instance, and a built-in whose result
    has a type the solver has no sort for."""
    spec = BUILTINS[call.name]
    return modelled or not (
        (spec.signature.forall and isinstance(spec.lowering, Inline))
        or NO_SORT.search(call.ret))


#: A contract is pure, so an effectful built-in has the one column.
CELLS = [pytest.param(name, column, id=f"{name}-{column}")
         for name in BUILTIN_NAMES for column in COLUMNS
         if name in PURE_NAMES or column == "body"]


@pytest.mark.parametrize("name, column", CELLS)
def test_a_pure_built_in_has_one_result_for_equal_arguments(
    name: str, column: str, monkeypatch: pytest.MonkeyPatch,
) -> None:
    call = Call(name)
    kind, program = COLUMNS[column](call)
    modelled, _ = _modelled(name, program, monkeypatch)
    # The built-in's own domain is a `call_pre` row too, and not the claim.
    found = rows(program, kind, claim="told(" if kind == "call_pre" else "")
    if call.pure and _reached(call, modelled):
        assert found == PROVED, program
    else:
        assert found and all(s == "tier3" for s, _ in found), (found, program)


@pytest.mark.parametrize("name", PURE_NAMES)
def test_no_claim_about_the_value(
    name: str, monkeypatch: pytest.MonkeyPatch,
) -> None:
    call = Call(name)
    one = f"told({call.text()})"
    modelled, found = _modelled(name, call.declares + fn(
        call.signature(), one, ensures="@Bool.result"), monkeypatch)
    assert [s for s, _ in found] == ["violated" if modelled else "tier3"]
    if not call.params:
        return
    pair = f"told({call.text(2)}) == told({call.text(2, 1)})"
    found = rows(call.declares + fn(
        call.signature(2), pair, ensures="@Bool.result"), "ensures")
    assert [s for s, _ in found] == ["violated" if modelled else "tier3"]


#: Each parameter of each pure built-in.
POSITIONS = [pytest.param(name, at, id=f"{name}-{at}")
             for name in PURE_NAMES for at in range(len(Call(name).params))]


@pytest.mark.parametrize("name, at", POSITIONS)
def test_every_argument_is_read(
    name: str, at: int, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Two calls that differ in the one argument: nothing says that it is
    the same value, so nothing says that the results are."""
    call = Call(name)
    types = [*call.types, call.types[at]]
    *first, other = slots(types)
    second = [*first[:at], other, *first[at + 1:]]
    signature = f"same({', '.join(f'@{t}' for t in types)} -> @Bool)"
    modelled, found = _modelled(name, call.declares + fn(
        signature, f"told({call.on(first)}) == told({call.on(second)})",
        ensures="@Bool.result"), monkeypatch)
    assert [s for s, _ in found] == ["violated" if modelled else "tier3"]


#: Two values of a type, written so that the verifier has no term for either.
NO_TERM: dict[str, tuple[str, str]] = {
    "HtmlNode": ('HtmlText("a")', 'HtmlText("bcd")'),
    "Json": ("JNumber(1.0)", "JNull"),
    "MdBlock": ("MdThematicBreak", 'MdCodeBlock("py", "x = 1")'),
    "fn(Int -> Int) effects(pure)": (
        "fn(@Int -> @Int) effects(pure) { @Int.0 }",
        "fn(@Int -> @Int) effects(pure) { 7 }"),
    "fn(Int -> Bool) effects(pure)": (
        "fn(@Int -> @Bool) effects(pure) { true }",
        "fn(@Int -> @Bool) effects(pure) { false }"),
}


@pytest.mark.parametrize("name, at", [
    cell for cell in POSITIONS
    if pretty_type(Call(str(cell.values[0])).params[
        int(str(cell.values[1]))]) in NO_TERM])
def test_an_argument_with_no_term(name: str, at: int) -> None:
    call = Call(name)
    given = slots(call.types)
    one, other = (
        call.on([*given[:at], written, *given[at + 1:]])
        for written in NO_TERM[pretty_type(call.params[at])])
    found = rows(call.declares + fn(
        call.signature(), f"told({one}) == told({other})",
        ensures="@Bool.result"), "ensures")
    assert [s for s, _ in found] == ["tier3"]


# =====================================================================
# The result in a premise alone
# =====================================================================

class Owed(NamedTuple):
    """A predicate that calls a built-in, an argument that meets it, and one
    that does not.  *given* is the part of it a caller states, where a part
    calls no built-in."""
    predicate: str
    meets: str
    fails: str
    given: str = "true"


OWED: dict[str, Owed] = {
    "above_0": Owed("string_length(@String.0) > 0", "hello", ""),
    "above_3": Owed("string_length(@String.0) > 3", "hello", "ab"),
    "at_least_8": Owed("string_length(@String.0) >= 8", "correct horse", "ab"),
    "text": Owed('string_upper(@String.0) == "HELLO"', "hello", "ab"),
    "two_parts": Owed(
        'string_length(@String.0) > 3 && @String.0 != "stop!"',
        "hello", "ab", '@String.0 != "stop!"'),
}

#: Where the callee states it: as its parameter's refinement, which main
#: assumes past the callee's check, or as its `requires`, without which no
#: fact of the callee is assumed.  With each, the caller's own verdict.
STATED: dict[str, tuple[str, str]] = {
    "parameter": ("Held", "verified"), "requires": ("String", "tier3")}

#: What the caller makes of the callee's result, which is 5: the kind of the
#: obligation that reads it, the body, and the caller's result.
USED: dict[str, tuple[str, str, int]] = {
    "ensures": ("ensures", "five(@String.0)", 5),
    "division": ("div_zero", "10 / five(@String.0)", 2),
    "precondition": ("call_pre", "wants(five(@String.0))", 5),
}


@pytest.mark.parametrize("used", USED)
@pytest.mark.parametrize("stated", STATED)
@pytest.mark.parametrize("owed", OWED)
def test_a_premise_alone_refutes_nothing(
    owed: str, stated: str, used: str,
) -> None:
    """The run is the oracle.  An argument that meets the predicate gives the
    result, and one that does not stops at the callee's check.  So nothing
    the caller states is ever broken, and no row of it may say so."""
    predicate, meets, fails, given = OWED[owed]
    parameter, verdict = STATED[stated]
    kind, body, result = USED[used]
    claim = f"@Int.result == {result}"
    program = (
        f"type Held = {{ @String | {predicate} }};\n\n"
        + fn(f"five(@{parameter} -> @Int)", "5",
             requires=predicate if stated == "requires" else "true",
             ensures="@Int.result == 5")
        + fn("wants(@Int -> @Int)", "@Int.0", requires="@Int.0 > 0",
             ensures="@Int.result == @Int.0")
        + fn("same(@String -> @Int)", body, requires=given, ensures=claim)
        + "".join(fn(f"{name}(@Unit -> @Int)", f'same("{text}")',
                     visibility="public ")
                  for name, text in (("met", meets), ("failed", fails))))
    assert pipeline.run(program, "met", []).value == result
    stopped = pipeline.run(program, "failed", []).trap
    assert "violation in five(" in str(stopped)
    every = {o.status for o in pipeline.verify(program).obligations}
    assert every <= {"verified", "tier3"}, program
    found = rows(program, kind, claim={
        "ensures": claim, "precondition": "@Int.0 > 0"}.get(used, ""))
    assert found and all(s == verdict for s, _ in found), (found, program)


# =====================================================================
# The oracle: a run
# =====================================================================

#: Values of each type a built-in takes, as Vera source.
VALUES: dict[str, list[str]] = {
    "Int": ["0", "1", "2", "3", "7"],
    "Nat": ["0", "1", "2", "3", "7"],
    "Byte": ["0", "65", "255"],
    "Bool": ["true", "false"],
    "Float64": ["0.0", "-0.0", "1.5", "-2.25", "0.1", "3.0"],
    "String": ['"12345678"', '"Hello, World"', '"<p class=\\"a\\">x</p>"',
               '"{\\"a\\": [1, 2.5]}"', '"a b  c\\nDEF"', '"[a-z]+9"',
               '"# One\\n\\ntext\\n"', '"https://a.b/c?d=e#f"'],
    "Array<Int>": ["[1, 2, 3]", "[7]", "[3, 1, 2, 1]"],
    "Array<Array<Int>>": ["[[1, 2], [3]]"],
    "Array<String>": ['["a", "b"]', '["x"]'],
    "Array<Byte>": ['string_to_bytes("abc")', 'string_to_bytes("")'],
    "Option<Int>": ["Some(4)", "None"],
    "Result<Int, Int>": ["Ok(4)", "Err(5)"],
    "Map<Int, Int>": [
        "map_insert(map_insert(map_new(), 1, 2), 3, 4)", "map_new()"],
    "Set<Int>": ["set_add(set_add(set_new(), 1), 3)", "set_new()"],
    "UrlParts": ['UrlParts("https", "a.b", "/c", "d=e", "f")'],
    "Json": ['JObject(map_insert(map_insert(map_new(), "a", JNumber(1.5)), '
             '"b", JString("x")))', "JArray([JNull, JBool(true)])",
             "JNumber(3.0)"],
    "HtmlNode": ['HtmlElement("p", map_insert(map_new(), "class", "a"), '
                 '[HtmlText("x")])', 'HtmlText("x")'],
    "MdBlock": ['md_parse("# One\\n\\n```py\\nx = 1\\n```\\n")'],
    "Decimal": ["decimal_from_int(3)", "decimal_from_float(1.25)"],
    "fn(Int -> Int) effects(pure)":
        ["fn(@Int -> @Int) effects(pure) { @Int.0 * 2 }"],
    "fn(Int -> Bool) effects(pure)":
        ["fn(@Int -> @Bool) effects(pure) { @Int.0 > 1 }"],
    "fn(Int, Nat -> Int) effects(pure)":
        ["fn(@Int, @Nat -> @Int) effects(pure) { @Int.0 + @Nat.0 }"],
    "fn(Int, Int -> Int) effects(pure)":
        ["fn(@Int, @Int -> @Int) effects(pure) { @Int.0 + @Int.1 }"],
    "fn(Int, Int -> Ordering) effects(pure)":
        ["fn(@Int, @Int -> @Ordering) effects(pure) "
         "{ compare(@Int.1, @Int.0) }"],
    "fn(Int -> Option<Int>) effects(pure)":
        ["fn(@Int -> @Option<Int>) effects(pure) { Some(@Int.0 + 1) }"],
}

#: The values of a parameter that its built-in's precondition limits to some
#: of its type's: the built-in and the parameter's index.
LIMITED: dict[tuple[str, int], list[str]] = {
    ("string_pad_start", 2): ['"x"', '"0"'],
    ("string_pad_end", 2): ['"x"', '"0"'],
    ("md_has_heading", 1): ["1", "2", "6"],
}

#: How a result is printed where `show` does not take it, or not all of it.
PRINTED: dict[str, str] = {
    # `show` prints the two zeros alike.
    "Float64": "string_concat(show(@Float64.0), "
               "show(1.0 / @Float64.0 > 0.0))",
    "Json": "json_stringify(@Json.0)",
    "Array<Json>": "json_stringify(JArray(@Array<Json>.0))",
    "Map<String, Json>": "json_stringify(JObject(@Map<String, Json>.0))",
    "Map<Int, Int>": "string_concat(show(map_keys(@Map<Int, Int>.0)), "
                     "show(map_values(@Map<Int, Int>.0)))",
    "Set<Int>": "show(set_to_array(@Set<Int>.0))",
    "HtmlNode": "html_to_string(@HtmlNode.0)",
    "Array<HtmlNode>": "html_to_string(HtmlDocument(None, @Array<HtmlNode>.0))",
    "MdBlock": "md_render(@MdBlock.0)",
}


def _printer(ty: Type) -> str:
    """`printed`, a function of *ty* that gives the text of its value."""
    text = pretty_type(ty)
    body = PRINTED.get(text, f"show(@{text}.0)")
    if isinstance(ty, AdtType) and ty.name in ("Option", "Result"):
        held = pretty_type(ty.type_args[0])
        if held in PRINTED:
            good, other = (("Some", "None -> \"none\"") if ty.name == "Option"
                           else ("Ok", "Err(@String) -> @String.0"))
            body = (f"match @{text}.0 {{ {good}(@{held}) -> {PRINTED[held]}, "
                    f"{other} }}")
    return fn(f"printed(@{text} -> @String)", body)


def _arguments(name: str, draw: random.Random) -> str:
    """One list of arguments that meets the built-in's domain."""
    call = Call(name)
    values = [draw.choice(LIMITED.get((name, i), VALUES[pretty_type(p)]))
              for i, p in enumerate(call.params)]
    if BUILTINS[name].domain is not None:
        # Each domain is an order between numbers or a range of a string.
        numbers = [i for i, p in enumerate(call.params)
                   if pretty_type(p) != "String"]
        for i, value in zip(numbers, sorted(
                (values[i] for i in numbers), key=float), strict=True):
            values[i] = value
        if name in ("clamp", "float_clamp"):
            values = [values[1], values[0], values[2]]
    return ", ".join(values)


@pytest.mark.parametrize("name", PURE_NAMES)
def test_a_run_gives_one_result(name: str) -> None:
    """The arguments are written out at each of the two calls, so the two
    calls share no value in memory."""
    signature = BUILTINS[name].signature
    result = substitute(
        signature.ret, {v: INT for v in signature.forall or ()})
    draw = random.Random(name)
    lists = sorted({_arguments(name, draw) for _ in range(12)})
    program = _printer(result) + "".join(
        fn(f"{side}{i}(@Unit -> @String)", f"printed({name}({written}))",
           visibility="public ")
        for i, written in enumerate(lists) for side in ("left", "right"))
    compiled = pipeline.compile(program)
    assert compiled.ok, compiled.diagnostics
    both = "\n  ".join(
        f"IO.print(left{i}(()));\n  IO.print(\"\\u{{E000}}\");\n"
        f"  IO.print(right{i}(()));\n  IO.print(\"\\u{{E001}}\");"
        for i in range(len(lists)))
    ran = pipeline.run(program + fn(
        "main(@Unit -> @Unit)", both + "\n  ()", visibility="public ",
        effects="effects(<IO>)"), "main", [])
    assert ran.ok, ran.trap or ran.diagnostics
    pairs = ran.stdout.split("\ue001")[:-1]
    assert len(pairs) == len(lists)
    for written, pair in zip(lists, pairs, strict=True):
        left, right = pair.split("\ue000")
        assert left == right, f"{name}({written})"


# =====================================================================
# The programs of the issue
# =====================================================================

ISSUE = fn(
    "upper_twice(@String -> @Bool)",
    "string_upper(@String.0) == string_upper(@String.0)",
    ensures="@Bool.result", visibility="public ") + fn(
    "heading_twice(@MdBlock -> @Bool)",
    "md_has_heading(@MdBlock.0, 1) == md_has_heading(@MdBlock.0, 1)",
    ensures="@Bool.result", visibility="public ") + fn(
    "needs(@MdBlock -> @Bool)", "true",
    requires="md_has_heading(@MdBlock.0, 1)") + fn(
    "passes_on(@MdBlock -> @Bool)", "needs(@MdBlock.0)",
    requires="md_has_heading(@MdBlock.0, 1)", visibility="public ")


def test_repro_2137_the_five_obligations() -> None:
    assert rows(ISSUE, "ensures", "upper_twice") == PROVED
    assert rows(ISSUE, "ensures", "heading_twice") == PROVED
    assert rows(ISSUE, "requires", "needs") == PROVED
    assert rows(ISSUE, "requires", "passes_on") == PROVED
    assert rows(ISSUE, "call_pre", "passes_on", "md_has_heading") == PROVED


def test_repro_2137_a_requires_of_a_string_length() -> None:
    """The precondition of `examples/http.vera` and four other programs."""
    program = fn("same(@String -> @Bool)", "true",
                 requires="string_length(@String.0) > 0")
    assert rows(program, "requires") == PROVED


@pytest.mark.parametrize("clause", [
    "string_length(show(@Int.0)) > 0", "array_any([@Int.0], @P.0)",
], ids=["of_a_stand_in", "of_no_instance"])
def test_repro_2137_a_requires_the_arguments_do_not_decide(
    clause: str,
) -> None:
    """A call on a stand-in is as unknown as the stand-in, and one the rule
    does not reach is a stand-in itself: the clause is not read whole."""
    program = "type P = fn(Int -> Bool) effects(pure);\n\n" + fn(
        "same(@Int, @P -> @Bool)", "true", requires=clause)
    assert rows(program, "requires") == [("tier3", "E521")]


def test_repro_2137_a_tree_rendered_twice_is_one_text() -> None:
    program = fn(
        "same(@HtmlNode -> @Bool)",
        "html_to_string(@HtmlNode.0) == html_to_string(@HtmlNode.0)",
        ensures="@Bool.result")
    assert rows(program, "ensures") == PROVED


def test_repro_2137_a_parsed_tree_is_not_known_to_be_writable() -> None:
    """The two calls of `html_to_string` in `ch09_html.vera` stay run-time
    checks: each tree is one `html_parse` gave, and that function's contract
    does not say that `html_to_string` can write it.  No second call of the
    predicate is there to agree with."""
    program = ROOT / "tests" / "conformance" / "ch09_html.vera"
    for owner in ("test_html_to_string", "rendered"):
        assert ("tier3", "E532") in rows(program, "call_pre", owner)


def test_repro_2137_arguments_a_fact_makes_equal() -> None:
    def program(requires: str) -> str:
        return fn("same(@Int, @Int -> @Bool)",
                  "int_to_string(@Int.0) == int_to_string(@Int.1)",
                  requires=requires, ensures="@Bool.result")

    assert rows(program("@Int.0 == @Int.1"), "ensures") == PROVED
    assert rows(program("true"), "ensures") == [("tier3", "E522")]


def test_repro_2137_two_instances_are_two_functions() -> None:
    """`Nat` and `Int` are one sort, so the arguments' terms are equal and the
    instance alone keeps the two calls apart."""
    def program(left: str, right: str) -> str:
        return fn("same(@Nat, @Int -> @Bool)",
                  f"option_unwrap_or(None, {left}) "
                  f"== option_unwrap_or(None, {right})",
                  requires="@Nat.0 == @Int.0", ensures="@Bool.result")

    assert rows(program("@Nat.0", "@Nat.0"), "ensures") == PROVED
    assert rows(program("@Nat.0", "@Int.0"), "ensures") == [("tier3", "E522")]


def test_repro_2137_a_known_call_keeps_its_value() -> None:
    """A call on known arguments is its value and has no symbol, so it is not
    known to equal a call on a slot a fact fixes (spec §6.4.2)."""
    program = fn("same(@Int -> @Bool)",
                 "int_to_string(@Int.0) == int_to_string(5)",
                 requires="@Int.0 == 5", ensures="@Bool.result")
    assert rows(program, "ensures") == [("tier3", "E522")]
    known = fn("same(@Unit -> @Bool)", "nat_to_string(5) == nat_to_string(6)",
               ensures="@Bool.result")
    assert [s for s, _ in rows(known, "ensures")] == ["violated"]


def test_repro_2137_a_float_result_may_be_nan() -> None:
    program = fn("same(@Float64 -> @Bool)",
                 "sqrt(@Float64.0) == sqrt(@Float64.0)",
                 ensures="@Bool.result") + fn(
        "go(@Unit -> @Bool)", "same(-1.0)", visibility="public ")
    assert pipeline.run(program, "go", []).trap is not None
    assert [s for s, _ in rows(program, "ensures")] == ["tier3"]


def test_repro_2137_the_zeros_are_two_arguments() -> None:
    """`0.0 == -0.0` holds and `atan2` tells the two apart."""
    program = fn("same(@Float64, @Float64 -> @Bool)",
                 "(atan2(@Float64.0, -1.0) > 0.0) "
                 "== (atan2(@Float64.1, -1.0) > 0.0)",
                 requires="@Float64.0 == @Float64.1",
                 ensures="@Bool.result") + fn(
        "go(@Unit -> @Bool)", "same(0.0, -0.0)", visibility="public ")
    assert pipeline.run(program, "go", []).trap is not None
    assert [s for s, _ in rows(program, "ensures")] == ["tier3"]


def _held(predicate: str) -> str:
    return (f"type Held = {{ @String | {predicate} }};\n\n"
            + fn("cost(@Held -> @Int)", "12", ensures="@Int.result > 0"))


@pytest.mark.parametrize("predicate", [
    "string_length(@String.0) > 0", "string_length(@String.0) >= 8",
    'string_upper(@String.0) == "CORRECT HORSE"',
    "string_length(@String.0) >= 8 && string_length(@String.0) < 100",
], ids=["one_value_fails_it", "many_values_fail_it", "a_text", "two_parts"])
def test_repro_2137_a_caller_keeps_what_its_callee_promises(
    predicate: str,
) -> None:
    """A parameter's refinement calls a built-in, and the caller states
    nothing of it.  The callee checks it at run time, so what the callee
    promises holds of every run past the call."""
    program = _held(predicate) + fn(
        "same(@String -> @Int)", "1000 / cost(@String.0)",
        ensures="@Int.result >= 0") + fn(
        "go(@Unit -> @Int)", 'same("correct horse")', visibility="public ")
    assert pipeline.run(program, "go", []).value == 83
    assert rows(program, "ensures") == PROVED
    assert rows(program, "div_zero") == PROVED
    assert rows(program, "refine_bind") == [("tier3", "E506")]


def test_repro_2137_a_caller_that_states_the_predicate_proves_it() -> None:
    program = _held("string_length(@String.0) >= 8") + fn(
        "same(@String -> @Int)", "1000 / cost(@String.0)",
        requires="string_length(@String.0) >= 8",
        ensures="@Int.result >= 0")
    for kind in ("requires", "refine_bind", "div_zero", "ensures"):
        assert rows(program, kind) == PROVED


def test_repro_2137_a_goal_that_reads_the_result_is_not_refuted() -> None:
    """Whatever the caller owes of the result itself: the solver would choose
    a length the string does not have."""
    program = fn("wants(@Nat -> @Nat)", "@Nat.0", requires="@Nat.0 > 3") + fn(
        "same(@String -> @Nat)",
        "assert(string_length(@String.0) < 100);\n"
        "  10 / wants(string_length(@String.0))",
        ensures="string_length(@String.0) > 3")
    found = {kind: rows(program, kind)
             for kind in ("ensures", "assert", "call_pre", "div_zero")}
    assert all(found.values()), found
    assert {s for of in found.values() for s, _ in of} == {"tier3"}, found


@pytest.mark.parametrize("callee", [
    "private forall<T> fn size(@T, @String -> @Nat)\n  requires(true)\n"
    "  ensures(true)\n  effects(pure)\n{\n  string_length(@String.0)\n}\n\n",
    fn("size(@Int, @String -> @Nat)", "string_length(@String.0)",
       requires="@Int.0 > 1"),
    fn("size(@Int, @String -> @Nat)", "string_length(@String.0)",
       ensures="@Nat.result == string_length(@String.0)"),
], ids=["a_generic", "a_precondition_not_established",
        "a_promise_that_calls_a_built_in"])
def test_repro_2137_a_requires_of_a_declared_function(callee: str) -> None:
    """The calls of a declared function are its one result too, where its
    facts are not assumed and where one of them calls a built-in, so a
    `requires` that reads one is read whole."""
    program = callee + fn(
        "same(@Int, @String -> @Bool)", "true",
        requires="size(@Int.0, @String.0) > 2",
        ensures="size(@Int.0, @String.0) > 2")
    assert rows(program, "requires", claim="size(") == PROVED
    assert rows(program, "ensures", claim="size(") == PROVED


def test_repro_2137_two_trees_are_two_arguments() -> None:
    """A tree written out has no term, and a call on one is no call on
    another."""
    program = fn(
        "same(@Unit -> @Bool)",
        'string_length(html_text(HtmlText("a"))) '
        '== string_length(html_text(HtmlText("bcd")))',
        ensures="@Bool.result") + fn(
        "go(@Unit -> @Bool)", "same(())", visibility="public ")
    assert pipeline.run(program, "go", []).trap is not None
    assert [s for s, _ in rows(program, "ensures")] == ["tier3"]


def test_repro_2137_the_second_argument_is_read() -> None:
    program = fn(
        "same(@MdBlock -> @Bool)",
        "md_has_heading(@MdBlock.0, 1) == md_has_heading(@MdBlock.0, 2)",
        ensures="@Bool.result") + fn(
        "go(@Unit -> @Bool)", 'same(md_parse("# One"))',
        visibility="public ")
    assert pipeline.run(program, "go", []).trap is not None
    assert [s for s, _ in rows(program, "ensures")] == ["tier3"]


def test_repro_2137_a_predicate_is_not_read_of_an_element() -> None:
    program = ("type Held = { @String | string_length(@String.0) == 1 };\n\n"
               + fn("same(@Array<Held> -> @Bool)",
                    "@Array<Held>.0[0] == @Array<Held>.0[1]",
                    requires="array_length(@Array<Held>.0) == 2",
                    ensures="@Bool.result"))
    assert all(s != "verified" for s, _ in rows(program, "ensures"))


def test_repro_2137_a_nest_translates_each_argument_once(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The precondition, the model and the result of a built-in's call read
    one translation of its arguments."""
    read = 0
    model = SmtContext._builtin_model

    def counted(self, call, env):  # type: ignore[no-untyped-def]
        nonlocal read
        read += 1
        # A nest read twice at every level would not end for minutes.
        assert read < 1000
        return model(self, call, env)

    monkeypatch.setattr(SmtContext, "_builtin_model", counted)

    def cost(depth: int) -> int:
        nonlocal read
        read = 0
        rows(fn("same(@Int -> @Int)", "float_to_int(int_to_float(" * depth
                + "@Int.0" + "))" * depth), "ensures")
        return read

    shallow, deep = cost(4), cost(8)
    assert 0 < shallow
    assert deep <= 4 * shallow, (shallow, deep)


def test_repro_2137_a_warm_session_answers_as_a_cold_one(
    tmp_path: Path,
) -> None:
    def statuses(session: VerificationSession, source: str) -> list[str]:
        result = session.verify_source(source, file=str(tmp_path / "p.vera"))
        return [o.status for o in result.obligations]

    edited = ISSUE.replace("string_upper(@String.0) ==",
                           "string_lower(@String.0) ==")
    warm = VerificationSession()
    statuses(warm, ISSUE)
    assert statuses(warm, edited) == statuses(VerificationSession(), edited)
    assert statuses(warm, ISSUE) == statuses(VerificationSession(), ISSUE)
