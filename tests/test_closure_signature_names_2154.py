"""Class instrument for #2154: a module gives each closure signature one
WAT type name, and no two signatures the same one.

A closure's signature becomes a `(type $closure_sig_N ...)` declaration,
and each `call_indirect` spells that name.  The name was the size of a table
at the moment the signature was first met.  A function's code counted in a
copy of the module's table, a lifted closure's code in the table itself, and
the lift added the names it had not registered yet to a third count.  Where
two of the three agreed on a number, two signatures got one name.

The class is every program whose closures reach two or more of the places
that name a signature.  Its programs are generated:

- `test_depth`: how a closure is called (`FORMS`), crossed with how deep the
  closures nest and which levels share a signature (`PATTERNS`), the
  outermost called where it is written or by a later function;
- `test_pair`: each form inside each other form, with one signature and with
  two;
- `test_place`: where the nest stands (`PLACES`): a closure another function
  calls, two functions, a generic function with three instances, a
  precondition, a postcondition, after a function code generation drops, and
  beside a closure whose body alone names a signature;
- `test_mixed`: seeded programs that draw all of these at random.

`FORMS` is held to the built-in registry, so a built-in that takes a
function joins the instrument or fails it by name.

The oracle is outside the compiler: `Nest.value` computes in Python what the
program `Nest.text` writes prints, from the one description both read.  Every
closure's answer depends on its argument, on a value it captures and on a
constant of its level.  Every module, and that of every corpus program that
compiles, is also read for its shape (`assert_types_named_once`).
"""

from __future__ import annotations

import ast as python_ast
import json
import random
import re
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from functools import cmp_to_key
from pathlib import Path

import pytest

from tests import pipeline
from tests.corpus_helpers import CONFORMANCE, ROOT, parseable
from vera.builtins import BUILTINS
from vera.codegen import core
from vera.skip import CodegenInvariantError
from vera.types import FunctionType
from vera.wasm import StringPool
from vera.wasm.closures import ClosureSignatures
from vera.wasm.context import WasmContext

pytestmark = pytest.mark.matrix(decides=[
    "vera/wasm/closures.py",
    "vera/wasm/calls_arrays.py",
    "vera/wasm/context.py",
    "vera/codegen/closures.py",
    "vera/codegen/core.py",
    "vera/codegen/functions.py",
])

# ---------------------------------------------------------------------
# The shape of a module
# ---------------------------------------------------------------------

_TYPE = re.compile(r"(?m)^\s*\(type (\$[^\s()]+) (.*)\)$")
_INDIRECT = re.compile(r"(?m)^\s*(?:return_)?call_indirect\b.*\(type ([^\s()]+)\)")


def assert_types_named_once(wat: str) -> dict[str, str]:
    """No two type declarations share a name or, among the closures', a
    signature, and every indirect call names a declared type.  Returns the
    closures' declarations."""
    declared = _TYPE.findall(wat)
    names = [name for name, _ in declared]
    assert len(names) == len(set(names)), sorted(declared)
    closures = {name: text for name, text in declared
                if name.startswith("$closure_sig_")}
    assert len(closures) == len(set(closures.values())), closures
    assert set(_INDIRECT.findall(wat)) <= set(names), closures
    return closures


# ---------------------------------------------------------------------
# The generator: one description, a program and a value
# ---------------------------------------------------------------------

#: Every number a program computes is kept below this.
_LIMIT = 1009


@dataclass(frozen=True)
class Carrier:
    """A type a number is carried in: the WAT it is passed as, how a number
    is put into it and taken out, and the number that comes out."""

    type: str
    into: str
    out: str
    keeps: Callable[[int], int]


INT = Carrier("Int", "({})", "({})", lambda n: n)
TEXT = Carrier("String", "to_text({})", "of_text({})", lambda n: n)
FLOAT = Carrier("Float64", "to_float({})", "of_float({})", lambda n: n)
FLAG = Carrier("Bool", "to_flag({})", "of_flag({})", lambda n: n % 2)
BOX = Carrier("Box", "B({})", "of_box({})", lambda n: n)
CARRIERS = (INT, TEXT, FLOAT, FLAG, BOX)


def _fn(name: str, sig: str, body: str, *, vis: str = "private",
        forall: str = "", requires: str = "true", ensures: str = "true",
        row: str = "pure") -> str:
    return (f"{vis} {forall}fn {name}({sig})\n  requires({requires})\n"
            f"  ensures({ensures})\n  effects({row})\n{{\n  {body}\n}}\n\n")


_PREAMBLE = (
    "private data Box { B(Int) }\n\n"
    + "".join(f"type {p.type}To{c.type} = fn({p.type} -> {c.type}) effects(pure);\n"
              for p in CARRIERS for c in CARRIERS)
    + "\n"
    + _fn("to_text", "@Int -> @String", "int_to_string(@Int.0)")
    + _fn("of_text", "@String -> @Int",
          "match parse_int(@String.0) { Ok(@Int) -> @Int.0, Err(@String) -> 0 - 1 }")
    + _fn("to_float", "@Int -> @Float64", "int_to_float(@Int.0)")
    + _fn("of_float", "@Float64 -> @Int", "float_to_int(@Float64.0)")
    + _fn("to_flag", "@Int -> @Bool", "@Int.0 % 2 == 1")
    + _fn("of_flag", "@Bool -> @Int", "if @Bool.0 then { 1 } else { 0 }")
    + _fn("of_box", "@Box -> @Int", "match @Box.0 { B(@Int) -> @Int.0 }")
    + "".join(_fn(f"ok_{c.type.lower()}", f"@{c.type} -> @Result<{c.type}, String>",
                  f"Ok(@{c.type}.0)") for c in CARRIERS))


@dataclass(frozen=True)
class Level:
    """One closure of a nest: how it is called, what it takes and gives,
    and the constant its answer turns on."""

    form: str
    takes: Carrier
    gives: Carrier
    constant: int


@dataclass(frozen=True)
class Closure:
    """What a form writes its closure's text and value from."""

    level: Level
    inner: Nest

    def text(self, params: Sequence[Carrier | str], result: str,
             reads: str, finish: str) -> str:
        """A closure literal over *params*.  *reads* is what it computes its
        number from (`{0}`, `{1}` its parameters as numbers, `{x}` the
        captured one); the levels below it run on that number, and *finish*
        writes the answer from `{w}`, and from the parameters again."""
        types = [p if isinstance(p, str) else p.type for p in params]

        def slots(shift: int) -> dict[str, str]:
            """The parameters and the capture, under *shift* more `@Int`s."""
            out = {}
            for i, (param, kind) in enumerate(zip(params, types, strict=True)):
                index = types[i + 1:].count(kind) + (shift if kind == "Int" else 0)
                slot = f"@{kind}.{index}"
                out[f"p{i}"] = (f"nat_to_int({slot})" if isinstance(param, str)
                                else param.out.format(slot))
            out["x"] = f"@Int.{types.count('Int') + shift}"
            return out

        number = reads.format(**slots(0))
        answer = finish.format(
            w=f"((@Int.1 * 7 + @Int.0 + {self.level.constant}) % {_LIMIT})",
            **slots(2))
        return (f"fn({', '.join('@' + t for t in types)} -> @{result}) effects(pure) {{ "
                f"let @Int = ({number}) % {_LIMIT}; "
                f"let @Int = {self.inner.text()}; {answer} }}")

    def value(self, number: int) -> int:
        number %= _LIMIT
        return (number * 7 + self.inner.value(number) + self.level.constant) % _LIMIT


@dataclass(frozen=True)
class Form:
    """A way to call a closure: its text over `@Int.0`, and its value."""

    text: Callable[[Closure], str]
    value: Callable[[Closure, int], int]


def _one(c: Closure, *, into: str) -> str:
    """The closure of one argument whose answer is a number, in *into*."""
    return c.text([c.level.takes], c.level.gives.type,
                  "{p0} * 3 + {x}", into)


def _one_text(c: Closure) -> str:
    return _one(c, into=c.level.gives.into.format("{w}"))


def _one_value(c: Closure, n: int, x: int) -> int:
    return c.level.gives.keeps(c.value(c.level.takes.keeps(n) * 3 + x))


def _elements(c: Closure, *offsets: int) -> str:
    return "[" + ", ".join(
        c.level.takes.into.format(f"@Int.0 + {o}") for o in offsets) + "]"


def _apply_text(c: Closure) -> str:
    return c.level.gives.out.format(
        f"apply_fn({_one_text(c)}, {c.level.takes.into.format('@Int.0 + 1')})")


def _returned_text(c: Closure) -> str:
    """A closure that returns the level's closure, applied twice."""
    takes, gives = c.level.takes, c.level.gives
    outer = ("fn(@{t} -> @{t}To{g}) effects(pure) {{ let @Int = ({read} * 3 + @Int.{up}) % {m}; {inner} }}"
             .format(t=takes.type, g=gives.type,
                     read=takes.out.format(f"@{takes.type}.0"),
                     up=int(takes is INT), m=_LIMIT, inner=_one_text(c)))
    return gives.out.format(
        f"apply_fn(apply_fn({outer}, {takes.into.format('@Int.0 + 1')}), "
        f"{takes.into.format('@Int.0 + 2')})")


def _returned_value(c: Closure, x: int) -> int:
    held = (c.level.takes.keeps(x + 1) * 3 + x) % _LIMIT
    return _one_value(c, x + 2, held)


def _map_text(c: Closure) -> str:
    return c.level.gives.out.format(
        f"array_map({_elements(c, 1, 2)}, {_one_text(c)})[1]")


def _mapi_text(c: Closure) -> str:
    closure = c.text([c.level.takes, "Nat"], c.level.gives.type,
                     "{p0} * 3 + {x} + {p1}", c.level.gives.into.format("{w}"))
    return c.level.gives.out.format(f"array_mapi({_elements(c, 1, 2)}, {closure})[1]")


def _fold_text(c: Closure) -> str:
    takes, gives = c.level.takes, c.level.gives
    closure = c.text([gives, takes], gives.type,
                     "{p1} * 3 + {x} + {p0}", gives.into.format("{w}"))
    return gives.out.format(
        f"array_fold({_elements(c, 1, 2)}, {gives.into.format('@Int.0 + 4')}, {closure})")


def _fold_value(c: Closure, x: int) -> int:
    total = c.level.gives.keeps(x + 4)
    for n in (x + 1, x + 2):
        total = c.level.gives.keeps(
            c.value(c.level.takes.keeps(n) * 3 + x + total))
    return total


def _predicate(c: Closure) -> str:
    return c.text([c.level.takes], "Bool", "{p0} * 3 + {x}", "{w} % 2 == 0")


def _holds(c: Closure, n: int, x: int) -> bool:
    return c.value(c.level.takes.keeps(n) * 3 + x) % 2 == 0


def _filter_text(c: Closure) -> str:
    return (f"((array_length(array_filter({_elements(c, 1, 2, 3)}, "
            f"{_predicate(c)})) * 17 + @Int.0) % {_LIMIT})")


def _filter_value(c: Closure, x: int) -> int:
    kept = [n for n in (x + 1, x + 2, x + 3) if _holds(c, n, x)]
    return (len(kept) * 17 + x) % _LIMIT


def _decides(name: str, decide: Callable[[Sequence[bool]], bool]) -> Form:
    return Form(
        lambda c: (f"(if {name}({_elements(c, 1, 2)}, {_predicate(c)}) "
                   f"then {{ @Int.0 + 17 }} else {{ @Int.0 + 34 }})"),
        lambda c, x: x + (17 if decide([_holds(c, n, x) for n in (x + 1, x + 2)])
                          else 34))


def _find_text(c: Closure) -> str:
    takes = c.level.takes
    return (f"(match array_find({_elements(c, 1, 2, 3)}, {_predicate(c)}) {{ "
            f"Some(@{takes.type}) -> {takes.out.format(f'@{takes.type}.0')}, None -> 900 }})")


def _find_value(c: Closure, x: int) -> int:
    return next((c.level.takes.keeps(n) for n in (x + 1, x + 2, x + 3)
                 if _holds(c, n, x)), 900)


def _sort_text(c: Closure) -> str:
    """The levels below decide the order, from the captured number alone, so
    every comparison of one sort agrees."""
    comparator = c.text(
        [c.level.takes, c.level.takes], "Ordering", "{x} * 3 + 1",
        "if {p0} == {p1} then {{ Equal }} else {{ "
        "if ({p0} < {p1}) == ({w} % 2 == 0) then {{ Less }} else {{ Greater }} }}")
    return c.level.takes.out.format(
        f"array_sort_by({_elements(c, 2, 1, 3)}, {comparator})[0]")


def _sort_value(c: Closure, x: int) -> int:
    up = c.value(x * 3 + 1) % 2 == 0

    def compare(a: int, b: int) -> int:
        return 0 if a == b else -1 if (a < b) == up else 1

    return sorted((c.level.takes.keeps(n) for n in (x + 2, x + 1, x + 3)),
                  key=cmp_to_key(compare))[0]


def _wrapped(name: str, make: str, some: str, other: str) -> Form:
    """`option_map` and `result_map`, over one present value."""
    def text(c: Closure) -> str:
        gives = c.level.gives
        value = make.format(c.level.takes.into.format("@Int.0 + 1"),
                            kind=c.level.takes.type.lower())
        return (f"(match {name}({value}, {_one_text(c)}) {{ "
                f"{some}(@{gives.type}) -> {gives.out.format(f'@{gives.type}.0')}, "
                f"{other} -> 900 }})")
    return Form(text, lambda c, x: _one_value(c, x + 1, x))


def _and_then_text(c: Closure) -> str:
    gives = c.level.gives
    closure = c.text([c.level.takes], f"Option<{gives.type}>", "{p0} * 3 + {x}",
                     f"if {{w}} % 2 == 0 then {{{{ Some({gives.into.format('{w}')}) }}}} else {{{{ None }}}}")
    return (f"(match option_and_then(Some({c.level.takes.into.format('@Int.0 + 1')}), {closure}) {{ "
            f"Some(@{gives.type}) -> {gives.out.format(f'@{gives.type}.0')}, None -> 900 }})")


def _and_then_value(c: Closure, x: int) -> int:
    answer = c.value(c.level.takes.keeps(x + 1) * 3 + x)
    return c.level.gives.keeps(answer) if answer % 2 == 0 else 900


#: Every way a closure is called: `apply_fn` on a literal, `apply_fn` on a
#: closure a closure returned, and each built-in that takes a function.
FORMS: dict[str, Form] = {
    "apply": Form(_apply_text, lambda c, x: _one_value(c, x + 1, x)),
    "returned": Form(_returned_text, _returned_value),
    "array_map": Form(_map_text, lambda c, x: _one_value(c, x + 2, x)),
    "array_mapi": Form(_mapi_text, lambda c, x: c.level.gives.keeps(
        c.value(c.level.takes.keeps(x + 2) * 3 + x + 1))),
    "array_fold": Form(_fold_text, _fold_value),
    "array_filter": Form(_filter_text, _filter_value),
    "array_any": _decides("array_any", any),
    "array_all": _decides("array_all", all),
    "array_find": Form(_find_text, _find_value),
    "array_sort_by": Form(_sort_text, _sort_value),
    "option_map": _wrapped("option_map", "Some({})", "Some", "None"),
    "result_map": _wrapped("result_map", "ok_{kind}({})", "Ok", "Err(@String)"),
    "option_and_then": Form(_and_then_text, _and_then_value),
}


@dataclass(frozen=True)
class Nest:
    """Closures, each written in the body of the one before."""

    levels: tuple[Level, ...]

    def _closure(self) -> Closure:
        return Closure(self.levels[0], Nest(self.levels[1:]))

    def text(self) -> str:
        """The nest as an expression over `@Int.0`."""
        if not self.levels:
            return f"(@Int.0 * 5 + 3) % {_LIMIT}"
        return FORMS[self.levels[0].form].text(self._closure())

    def value(self, x: int) -> int:
        """What it gives where `@Int.0` is *x*."""
        if not self.levels:
            return (x * 5 + 3) % _LIMIT
        return FORMS[self.levels[0].form].value(self._closure(), x)


def _level(form: str, takes: Carrier, gives: Carrier, depth: int) -> Level:
    if form == "array_find" and takes not in (INT, FLOAT):
        # #1525: `array_find` lays out the `Some` it returns by a rule of its
        # own, and gives a wrong value over any other element.
        takes = FLOAT if takes is TEXT else INT
    return Level(form, takes, gives, 11 + 6 * depth)


# ---------------------------------------------------------------------
# Where a nest stands
# ---------------------------------------------------------------------


def _main(*calls: str) -> str:
    body = " ".join(f'IO.print(int_to_string({call})); IO.print(" ");' for call in calls)
    return _fn("main", "@Unit -> @Unit", f"{body} ()", vis="public", row="<IO>")


def _in_a_body(a: Nest, b: Nest) -> tuple[str, list[int]]:
    return (_fn("f", "@Int -> @Int", a.text()) + _main("f(11)", "f(12)"),
            [a.value(11), a.value(12)])


def _escaping(a: Nest, b: Nest) -> tuple[str, list[int]]:
    """The outer closure is returned by one function and called by the
    next, so its signature is named by its lift and by no call before it."""
    level = a.levels[0]
    alias = f"{level.takes.type}To{level.gives.type}"
    closure = Closure(level, Nest(a.levels[1:]))
    call = level.gives.out.format(
        f"apply_fn(make(@Int.0), {level.takes.into.format('@Int.0 + 1')})")
    return (_fn("make", f"@Int -> @{alias}", _one_text(closure))
            + _fn("f", "@Int -> @Int", call) + _main("f(11)", "f(12)"),
            [_one_value(closure, x + 1, x) for x in (11, 12)])


def _in_two_functions(a: Nest, b: Nest) -> tuple[str, list[int]]:
    return (_fn("f", "@Int -> @Int", a.text()) + _fn("g", "@Int -> @Int", b.text())
            + _main("f(11)", "g(12)"),
            [a.value(11), b.value(12)])


def _in_a_generic(a: Nest, b: Nest) -> tuple[str, list[int]]:
    """The nest is in a closure that takes a `T`, so each instance of the
    generic has a signature of its own for it."""
    body = (f"apply_fn(fn(@T, @Int -> @Int) effects(pure) {{ let @Int = @Int.0 + @Int.1; "
            f"{a.text()} }}, @T.0, 1)")
    return (_fn("h", "@T, @Int -> @Int", body, forall="forall<T> ")
            + _main('h("a", 11)', "h(4.5, 12)", "h(7, 13)"),
            [a.value(12), a.value(13), a.value(14)])


def _in_a_precondition(a: Nest, b: Nest) -> tuple[str, list[int]]:
    """The check runs, and passes for the one argument the call hands it."""
    return (_fn("f", "@Int -> @Int", b.text(),
                requires=f"{a.text()} == {a.value(11)}") + _main("f(11)"),
            [b.value(11)])


def _in_a_postcondition(a: Nest, b: Nest) -> tuple[str, list[int]]:
    """A closure in a postcondition is lifted by a second pass (#1245),
    after the body's have been."""
    return (_fn("f", "@Int -> @Int", b.text(),
                ensures=f"{a.text()} == {a.value(11)}") + _main("f(11)"),
            [b.value(11)])


#: A function whose code names a signature nothing else has, and which code
#: generation then drops (E602), before its closure is lifted.
_DROPPED = _fn(
    "gone", "@Unit -> @Int",
    "let @Int = string_length(apply_fn(fn(@Bool, @Float64 -> @String) effects(pure) "
    '{ "a" }, true, 1.5)); let @Int = hash(None); @Int.1', vis="public")


def _after_a_dropped_function(a: Nest, b: Nest) -> tuple[str, list[int]]:
    """The dropped function's signature leaves the table, so every later one
    is renamed, in the text of the functions and of the lifted closures."""
    program, values = _escaping(a, b)
    return _DROPPED + program, values


def _beside_an_uncreated_closure(a: Nest, b: Nest) -> tuple[str, list[int]]:
    """A closure's body calls its parameter, whose signature no closure of
    the program has: the text of the lifted closure alone names it."""
    held = ("let @TakesUncreated = fn(@Uncreated -> @Int) effects(pure) "
            f"{{ let @Int = apply_fn(@Uncreated.0, true, 1.5); {a.text()} }}; ")
    return ("type Uncreated = fn(Bool, Float64 -> Int) effects(pure);\n"
            "type TakesUncreated = fn(Uncreated -> Int) effects(pure);\n\n"
            + _fn("f", "@Int -> @Int", held + b.text()) + _main("f(11)"),
            [b.value(11)])


PLACES: dict[str, Callable[[Nest, Nest], tuple[str, list[int]]]] = {
    "escaping": _escaping,
    "two-functions": _in_two_functions,
    "generic": _in_a_generic,
    "precondition": _in_a_precondition,
    "postcondition": _in_a_postcondition,
    "after-dropped": _after_a_dropped_function,
    "uncreated": _beside_an_uncreated_closure,
}


def _holds_its_value(program: str, values: Sequence[int]) -> None:
    """*program* compiles whole, names each closure type once, runs, and
    prints *values*."""
    source = _PREAMBLE + program
    compiled = pipeline.compile(source)
    assert compiled.ok, [d.format() for d in compiled.diagnostics] + [program]
    assert [d.error_code for d in compiled.warnings] == (
        ["E602"] if _DROPPED in program else []), [d.format() for d in compiled.warnings]
    assert assert_types_named_once(compiled.wat)
    ran = pipeline.run(compiled)
    assert ran.stdout.split() == [str(v) for v in values], program


# ---------------------------------------------------------------------
# The class
# ---------------------------------------------------------------------

#: The signature of each level, outermost first.
PATTERNS: dict[str, tuple[tuple[Carrier, Carrier], ...]] = {
    "same": ((INT, INT),) * 5,
    "all-differ": ((INT, INT), (TEXT, INT), (INT, FLOAT), (FLOAT, TEXT), (BOX, INT)),
    "alternate": ((INT, TEXT), (TEXT, INT)) * 2 + ((INT, TEXT),),
    "ends-agree": ((INT, FLOAT), (TEXT, TEXT), (TEXT, TEXT), (FLOAT, INT), (INT, FLOAT)),
    # Two Vera types of one WAT type, so two function types share a signature.
    "one-wat-type": ((FLAG, INT), (BOX, INT)) * 2 + ((FLAG, INT),),
}


def _nest(forms: Sequence[str], signatures: Sequence[tuple[Carrier, Carrier]]) -> Nest:
    return Nest(tuple(_level(form, takes, gives, depth) for depth, (form, (takes, gives))
                      in enumerate(zip(forms, signatures, strict=True))))


@pytest.mark.parametrize("pattern", PATTERNS)
@pytest.mark.parametrize("depth", range(1, 6))
@pytest.mark.parametrize("form", FORMS)
@pytest.mark.parametrize("place", [_in_a_body, _escaping], ids=["called", "escaping"])
def test_depth(place: Callable[[Nest, Nest], tuple[str, list[int]]],
               form: str, depth: int, pattern: str) -> None:
    nest = _nest([form] * depth, PATTERNS[pattern][:depth])
    _holds_its_value(*place(nest, nest))


@pytest.mark.parametrize("agree", [True, False], ids=["agree", "differ"])
@pytest.mark.parametrize("inner", FORMS)
@pytest.mark.parametrize("outer", FORMS)
def test_pair(outer: str, inner: str, agree: bool) -> None:
    """The third level's signature is the outer one's again."""
    signatures = [(INT, INT), (INT, INT) if agree else (FLOAT, TEXT), (INT, INT)]
    nest = _nest([outer, inner, "apply"], signatures)
    _holds_its_value(*_in_a_body(nest, nest))


@pytest.mark.parametrize("agree", [True, False], ids=["agree", "differ"])
@pytest.mark.parametrize("form", FORMS)
@pytest.mark.parametrize("place", PLACES)
def test_place(place: str, form: str, agree: bool) -> None:
    first = _nest([form, "array_map", form], PATTERNS["all-differ"][:3])
    second = _nest(["returned", form],
                   PATTERNS["all-differ"][:2] if agree else PATTERNS["one-wat-type"][:2])
    _holds_its_value(*PLACES[place](first, second))


def _drawn(rng: random.Random) -> Nest:
    depth = rng.randint(1, 5)
    return _nest([rng.choice(list(FORMS)) for _ in range(depth)],
                 [(rng.choice(CARRIERS), rng.choice(CARRIERS)) for _ in range(depth)])


@pytest.mark.parametrize("seed", range(60))
def test_mixed(seed: int) -> None:
    rng = random.Random(seed)
    _holds_its_value(*rng.choice(list(PLACES.values()))(_drawn(rng), _drawn(rng)))


def test_the_forms_are_every_builtin_that_takes_a_function() -> None:
    takers = {name for name, spec in BUILTINS.items()
              if any(isinstance(p, FunctionType) for p in spec.signature.params)}
    assert set(FORMS) - {"apply", "returned"} == takers


# ---------------------------------------------------------------------
# The corpus
# ---------------------------------------------------------------------

_CORPUS = parseable(sorted(
    [*(ROOT / "examples").glob("*.vera"), *CONFORMANCE.glob("*.vera")]))
#: The programs the manifest does not say compile: the negatives, and those
#: held at `check` alone (a typed hole, E614).
_MAY_BE_REFUSED = {entry["file"] for entry in json.loads(
    (CONFORMANCE / "manifest.json").read_text(encoding="utf-8"))
    if "expected_error" in entry or entry["level"] == "check"}


@pytest.mark.parametrize("path", _CORPUS, ids=lambda p: p.relative_to(ROOT).as_posix())
def test_corpus(path: Path) -> None:
    """The modules these programs import are compiled into them."""
    compiled = pipeline.compile(path)
    if compiled.ok:
        assert_types_named_once(compiled.wat)
    else:
        assert path.name in _MAY_BE_REFUSED, [d.format() for d in compiled.diagnostics]
        assert "E699" not in {d.error_code for d in compiled.diagnostics}


# ---------------------------------------------------------------------
# The reported instance, and the parts of the fix
# ---------------------------------------------------------------------

_THREE_DEEP = """\
type A = fn(Int -> Int) effects(pure);

type B = fn(Int -> A) effects(pure);

private fn make(@Int -> @B)
  requires(true)
  ensures(true)
  effects(pure)
{
  fn(@Int -> @A) effects(pure) {
    fn(@Int -> @Int) effects(pure) {
      apply_fn(fn(@Int -> @Int) effects(pure) { @Int.0 * 1000 + @Int.1 * 100 + @Int.2 * 10 + @Int.3 }, @Int.0 + 1)
    }
  }
}

public fn f(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  apply_fn(apply_fn(make(@Int.0), @Int.0 + 2), 6)
}
"""


def test_repro_2154_closures_nested_three_deep_compile_and_run() -> None:
    """`make` captures 3, its closure is handed 5, the one that returns 6,
    and the innermost 7.  No call names a signature before the lifts do."""
    compiled = pipeline.compile(_THREE_DEEP)
    assert compiled.ok, [d.format() for d in compiled.diagnostics]
    assert set(assert_types_named_once(compiled.wat).values()) == {
        "(func (param i32) (param i64) (result i32))",
        "(func (param i32) (param i64) (result i64))"}
    assert pipeline.run(compiled, "f", [3]).value == 7653


def test_repro_2154_a_closure_nothing_calls_declares_its_signature() -> None:
    """The reported program: `f` calls neither of the outer two closures,
    so the lift alone names the signature of the one that returns one."""
    compiled = pipeline.compile("""\
type A = fn(Int -> Int) effects(pure);

type B = fn(Int -> A) effects(pure);

public fn f(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @B = fn(@Int -> @A) effects(pure) { fn(@Int -> @Int) effects(pure) { apply_fn(fn(@Int -> @Int) effects(pure) { @Int.0 }, @Int.0) } };
  @Int.0 + 41
}
""")
    assert compiled.ok, [d.format() for d in compiled.diagnostics]
    assert set(assert_types_named_once(compiled.wat).values()) == {
        "(func (param i32) (param i64) (result i32))",
        "(func (param i32) (param i64) (result i64))"}
    assert pipeline.run(compiled, "f", [1]).value == 42


def test_repro_2154_a_postcondition_s_closure_after_a_nested_body() -> None:
    """The body's lift names signatures after the function's code named its
    own, and the postcondition then names one more."""
    first = _nest(["array_map", "array_fold"], PATTERNS["all-differ"][:2])
    second = _nest(["apply", "array_mapi", "returned"], PATTERNS["ends-agree"][:3])
    _holds_its_value(*_in_a_postcondition(first, second))


def test_a_function_dropped_before_its_lift_leaves_no_signature() -> None:
    """The dropped function's code named a signature of its own in the
    module's table; the module declares the survivor's alone, from 0."""
    survivor = _fn("main", "@Unit -> @Int",
                   "apply_fn(fn(@Int -> @Int) effects(pure) { @Int.0 + 1 }, 41)", vis="public")
    compiled = pipeline.compile(_DROPPED + survivor)
    assert compiled.ok, [d.format() for d in compiled.diagnostics]
    assert [d.error_code for d in compiled.warnings] == ["E602"]
    assert assert_types_named_once(compiled.wat) == {
        "$closure_sig_0": "(func (param i32) (param i64) (result i64))"}
    assert pipeline.run(compiled).value == 42


def test_a_call_in_a_lifted_closure_follows_the_renaming() -> None:
    """`gone` names the first signature and is dropped, so the survivors'
    move down by one.  The call of the innermost closure is in the text of a
    lifted closure, and names the type its signature ends at."""
    compiled = pipeline.compile(_DROPPED + _THREE_DEEP)
    assert compiled.ok, [d.format() for d in compiled.diagnostics]
    declared = assert_types_named_once(compiled.wat)
    assert set(declared) == {"$closure_sig_0", "$closure_sig_1"}
    lifted = "".join(re.findall(r"(?ms)^  \(func \$anon_\d+ .*?^  \)$", compiled.wat))
    [called] = _INDIRECT.findall(lifted)
    assert declared[called] == "(func (param i32) (param i64) (result i64))"
    assert pipeline.run(compiled, "f", [3]).value == 7653


def test_a_signature_only_a_lifted_closure_s_text_names_is_declared() -> None:
    """The closure's body calls its parameter, a function of a signature no
    closure of the program has, so no lift records it."""
    compiled = pipeline.compile(
        "type Uncreated = fn(Bool, Float64 -> String) effects(pure);\n"
        "type Takes = fn(Uncreated -> Int) effects(pure);\n\n"
        + _fn("f", "@Int -> @Int",
              "let @Takes = fn(@Uncreated -> @Int) effects(pure) "
              "{ string_length(apply_fn(@Uncreated.0, true, 1.5)) }; @Int.0 + 41", vis="public"))
    assert compiled.ok, [d.format() for d in compiled.diagnostics]
    assert set(assert_types_named_once(compiled.wat).values()) == {
        "(func (param i32) (param i32) (result i64))",
        "(func (param i32) (param i32) (param f64) (result i32 i32))"}
    assert pipeline.run(compiled, "f", [1]).value == 42


def test_every_closure_nothing_calls_declares_its_signature() -> None:
    """Each closure a function lifts, not the first alone."""
    compiled = pipeline.compile(
        "type A = fn(Bool -> Int) effects(pure);\ntype B = fn(Float64 -> Int) effects(pure);\n\n"
        + _fn("f", "@Int -> @Int",
              "let @A = fn(@Bool -> @Int) effects(pure) { 1 }; "
              "let @B = fn(@Float64 -> @Int) effects(pure) { 2 }; @Int.0", vis="public"))
    assert compiled.ok, [d.format() for d in compiled.diagnostics]
    assert set(assert_types_named_once(compiled.wat).values()) == {
        "(func (param i32) (param i32) (result i64))",
        "(func (param i32) (param f64) (result i64))"}


def test_two_compiles_share_no_table() -> None:
    """A module's names start at 0 whatever was compiled before it."""
    first = pipeline.compile(_THREE_DEEP)
    pipeline.compile(_PREAMBLE + _in_a_body(
        _nest(["array_fold"] * 3, PATTERNS["ends-agree"][:3]), Nest(()))[0])
    assert pipeline.compile(_THREE_DEEP).wat == first.wat
    a, b = (core.CodeGenerator(pipeline.check(_THREE_DEEP).typed) for _ in range(2))
    assert a._closure_sigs is not b._closure_sigs


def test_a_signature_keeps_its_name() -> None:
    table = ClosureSignatures()
    assert [table.name_of(c) for c in ("(param i32)", "(param i64)", "(param i32)", "")] == [
        "$closure_sig_0", "$closure_sig_1", "$closure_sig_0", "$closure_sig_2"]
    assert list(table.items()) == [
        ("(param i32)", "$closure_sig_0"), ("(param i64)", "$closure_sig_1"), ("", "$closure_sig_2")]


def test_the_kept_signatures_are_named_afresh() -> None:
    """By content, by name, or both; the rest go, and the order stays."""
    table = ClosureSignatures()
    for content in "abcd":
        table.name_of(content)
    kept, renamed = table.kept({"d", "b"}, {"$closure_sig_1", "$closure_sig_2"})
    assert list(kept.items()) == [
        ("b", "$closure_sig_0"), ("c", "$closure_sig_1"), ("d", "$closure_sig_2")]
    assert renamed == {"$closure_sig_1": "$closure_sig_0",
                       "$closure_sig_2": "$closure_sig_1",
                       "$closure_sig_3": "$closure_sig_2"}


def test_a_context_without_a_module_has_a_table_of_its_own() -> None:
    a, b = WasmContext(StringPool()), WasmContext(StringPool())
    assert a._closure_sigs is not b._closure_sigs
    empty = ClosureSignatures()
    assert WasmContext(StringPool(), closure_sigs=empty)._closure_sigs is empty


class _OneName(ClosureSignatures):
    """A table that gives every signature one name."""

    def name_of(self, content: str) -> str:
        return self._names.setdefault(content, "$closure_sig_0")


def test_two_signatures_under_one_name_are_an_internal_error(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """The compile ends in the compiler's own E699, which names both
    signatures, and never in the assembler's words."""
    table = _OneName()
    table.name_of("(param i32)")
    table.name_of("(param i64)")
    with pytest.raises(CodegenInvariantError, match=re.escape(
            "$closure_sig_0: '(param i32)' and '(param i64)'")):
        table.kept(set(), set())
    monkeypatch.setattr(core, "ClosureSignatures", _OneName)
    compiled = pipeline.compile(_THREE_DEEP)
    assert not compiled.ok
    assert compiled.exports == ["f"]
    [error] = compiled.diagnostics
    assert error.error_code == "E699"
    assert "duplicate type identifier" not in error.description
    for content in ("(param i32) (param i64) (result i32)",
                    "(param i32) (param i64) (result i64)"):
        assert f"'{content}'" in error.description


def _texts(path: Path) -> list[str]:
    """The string constants of a module, its docstrings apart."""
    tree = python_ast.parse(path.read_text(encoding="utf-8"))
    prose = {id(node.value) for node in python_ast.walk(tree)
             if isinstance(node, python_ast.Expr)}
    return [node.value for node in python_ast.walk(tree)
            if isinstance(node, python_ast.Constant) and isinstance(node.value, str)
            and id(node) not in prose]


def test_one_line_of_the_compiler_writes_a_signature_s_name() -> None:
    """The other two texts that spell the prefix read it: the pattern that
    renames, and the trap reader's list of generated names."""
    spelled = sorted(
        (path.relative_to(ROOT).as_posix(), text)
        for path in (ROOT / "vera").rglob("*.py")
        for text in _texts(path) if "closure_sig_" in text)
    assert spelled == [
        ("vera/codegen/core.py", r"\$closure_sig_\d+"),
        ("vera/runtime/traps.py", "closure_sig_"),
        ("vera/wasm/closures.py", "$closure_sig_"),
    ]
