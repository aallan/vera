"""``json_as_int`` gives ``Some(n)`` exactly when the JSON value is a number
equal to the ``Int`` ``n``, and ``None`` otherwise (spec section 9.6.23).

It truncated before, so ``{"score": 82.5}`` read as ``82`` with nothing said.
A program that wants the fraction dropped writes the conversion:
``json_as_number``, then ``float_to_int``.

The class: every ``Json`` value, read by every accessor that yields an
``Int``.  The rule is written once, in the contract of ``json_as_int`` in
``vera/library/json.vera``, and ``json_get_int`` calls it;
`test_the_accessors_that_yield_an_int` holds that list to the library's own
declarations and `test_one_function_converts` holds the conversion to one
function.  The matrix is the value by the accessor, by where the ``Json`` came
from (a constructor, or ``json_parse``), by the runtime (native, and the
browser's under Node).  The values are in two halves:

- the numbers, by their shape: whole and fractional of each sign, both zeros,
  the doubles nearest a whole number, above 2^53, each side of each bound of
  ``Int``, far outside it.  The expected value is computed in Python from the
  double;
- the values of every other constructor the library's ``Json`` declares, which
  give ``None``.  A constructor with no value here is a cell that fails.

Each row is a function of its own in one compiled module, so a row that stops
the program fails its own cells and no others.  Each cell first holds that the
value reached the accessor, so a ``None`` is the accessor's answer.

The matrix runs the library's own body, and a correct body does not show what
its contract would let through.  `test_repro_the_contract_refuses_a_wrong_body`
runs wrong bodies under the contract's own text, at least one for each way to
break the rule, and each stops with a postcondition failure.

NaN and the infinities reach no accessor: ``JNumber``'s field is refined to
the finite values (spec section 9.7.1), so building one stops the program, and
``json_parse`` refuses each.  `test_no_non_finite_number_reaches_an_accessor`
holds that, and `test_a_number_that_is_not_finite_is_none` that the function's
own answer for each is ``None``, from its text over a type with no refinement.
"""

from __future__ import annotations

import math
from collections.abc import Callable
from dataclasses import fields
from decimal import Decimal
from functools import cache
from typing import TypeAlias

import pytest

from tests import pipeline
from tests.node_helpers import needs_node
from tests.test_browser import _run_node
from vera import ast
from vera.codegen.api import CompileResult
from vera.obligations.table import FLOAT_CONVERSIONS
from vera.prelude import _library_file, library_source

pytestmark = pytest.mark.matrix(decides=["vera/library/json.vera"])

Runner: TypeAlias = Callable[[str, str], tuple[str, str | None]]

ACCESSORS = ("json_as_int", "json_get_int")
SOURCES = ("built", "parsed")
HOSTS = ("native", pytest.param("browser", marks=needs_node))

NUMBERS: dict[str, float] = {
    "whole": 42.0,
    "whole_negative": -42.0,
    "zero": 0.0,
    "negative_zero": -0.0,
    "fraction": 42.7,
    "fraction_negative": -3.9,
    "half": 82.5,
    "below_one": 0.5,
    "above_minus_one": -0.5,
    "just_above_whole": math.nextafter(42.0, math.inf),
    "just_below_whole": math.nextafter(42.0, 0.0),
    "just_above_whole_negative": math.nextafter(-42.0, 0.0),
    "just_below_whole_negative": math.nextafter(-42.0, -math.inf),
    "smallest": 5e-324,
    "smallest_negative": -5e-324,
    # `-1e-20 % 1.0` rounds to `1.0` (spec section 4.4), not to a zero.
    "remainder_rounds_up": -1e-20,
    "largest_fraction": 2.0**52 - 0.5,
    "largest_fraction_negative": 0.5 - 2.0**52,
    "two_to_53": 2.0**53,
    "above_two_to_53": 2.0**53 + 2.0,
    "below_minus_two_to_53": -(2.0**53) - 2.0,
    "largest_int": math.nextafter(2.0**63, 0.0),
    "upper_bound": 2.0**63,
    "above_upper_bound": math.nextafter(2.0**63, math.inf),
    "above_lower_bound": math.nextafter(-(2.0**63), 0.0),
    "lower_bound": -(2.0**63),
    "below_lower_bound": math.nextafter(-(2.0**63), -math.inf),
    "far_above": 1e30,
    "far_below": -1e30,
    "largest_float": 1.7976931348623157e308,
    "largest_float_negative": -1.7976931348623157e308,
}

#: A document's own spellings of a number, whole and not.
SPELLINGS = ("42", "42.0", "4.2e1", "420E-1", "-42.000", "42.7", "427e-1",
             "-39e-1", "9223372036854775807", "-9223372036854775808",
             "-9223372036854775809", "1e18", "1e19",
             "9007199254740993")

#: The constructors of `Json`, as the library declares them.
CONSTRUCTORS = tuple(
    constructor.name for tld in _library_file("json").declarations
    if isinstance(tld.decl, ast.DataDecl) and tld.decl.name == "Json"
    for constructor in tld.decl.constructors)

#: Values of each constructor that is not a number, each as Vera builds it and
#: as `json_stringify` writes it.
NOT_NUMBERS: dict[str, dict[str, tuple[str, str]]] = {
    "JNull": {"null": ("JNull", "null")},
    "JBool": {"true": ("JBool(true)", "true"),
              "false": ("JBool(false)", "false")},
    "JString": {"string_empty": ('JString("")', '""'),
                "string_whole": ('JString("42")', '"42"'),
                "string_fraction": ('JString("42.7")', '"42.7"')},
    "JArray": {"array_empty": ("JArray([])", "[]"),
               "array_whole": ("JArray([JNumber(42.0)])", "[42]")},
    "JObject": {"object_empty": ("JObject(map_new())", "{}"),
                "object_whole": (
                    'JObject(map_insert(map_new(), "n", JNumber(42.0)))',
                    '{"n":42}')},
}

#: Every value that is not a number, by its constructor.  A constructor with
#: none in `NOT_NUMBERS` has one entry, whose cells fail.
OTHERS = [(constructor, value) for constructor in CONSTRUCTORS
          if constructor != "JNumber"
          for value in NOT_NUMBERS.get(constructor, ("no_value",))]

NON_FINITE = {"nan": "nan()", "inf": "infinity()", "minus_inf": "-infinity()"}

WHOLE = """\
private fn whole(@Option<Int> -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @Option<Int>.0 {
    Some(@Int) -> int_to_string(@Int.0),
    None -> "None"
  }
}
"""

SHOW = WHOLE + """
private fn document(@String -> @Json)
  requires(true)
  ensures(true)
  effects(pure)
{
  match json_parse(@String.0) {
    Ok(@Json) -> @Json.0,
    Err(@String) -> JString(@String.0)
  }
}

-- The object whose "n" is the value, then the value.  Prints the number the
-- value holds, what each accessor gives, and both as JSON text.
private fn show(@Json, @Json -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  let @String = match json_as_number(@Json.0) {
    Some(@Float64) -> float_to_string(@Float64.0),
    None -> "no number"
  };
  let @String = whole(json_as_int(@Json.0));
  let @String = whole(json_get_int(@Json.1, "n"));
  let @String = json_stringify(@Json.0);
  let @String = json_stringify(@Json.1);
  IO.print("\\(@String.4)|\\(@String.3)|\\(@String.2)|\\(@String.1)|\\(@String.0)")
}
"""


def expected(number: float) -> str:
    """What an accessor gives for *number*, by the rule."""
    if number.is_integer() and -(2**63) <= number < 2**63:
        return str(int(number))
    return "None"


def _built(value: str) -> str:
    """The call of `show` for a value built by the expression *value*."""
    return f'show(JObject(map_insert(map_new(), "n", {value})), {value})'


def _parsed(text: str) -> str:
    """The call of `show` for the value of the JSON *text*."""
    quoted = text.replace('"', '\\"')
    return f'show(document("{{\\"n\\":{quoted}}}"), document("{quoted}"))'


def _number(number: float) -> str:
    """The `JNumber` of *number*, with every digit of the double."""
    literal = format(Decimal(number), "f")
    return f"JNumber({literal if '.' in literal else literal + '.0'})"


def _spelling(text: str) -> str:
    """The function whose row is the spelling *text*."""
    return f"spelling_{SPELLINGS.index(text)}"


def _function(name: str, call: str) -> str:
    return (f"\npublic fn {name}(@Unit -> @Unit)\n  requires(true)\n"
            f"  ensures(true)\n  effects(<IO>)\n{{\n  {call}\n}}\n")


@cache
def _module() -> CompileResult:
    """One module, a function for each row: `built_<value>` and
    `parsed_<value>` for each number and each other value, `spelling_<i>` for
    each spelling, and `<value>_<accessor>` alone makes a `JNumber` of a
    number that is not finite and reads it."""
    rows = {}
    for name, number in NUMBERS.items():
        rows[f"built_{name}"] = _built(_number(number))
        rows[f"parsed_{name}"] = _parsed(repr(number))
    for values in NOT_NUMBERS.values():
        for name, (value, text) in values.items():
            rows[f"built_{name}"] = _built(value)
            rows[f"parsed_{name}"] = _parsed(text)
    for text in SPELLINGS:
        rows[_spelling(text)] = _parsed(text)
    for name, value in NON_FINITE.items():
        rows[f"{name}_as_int"] = f"IO.print(whole(json_as_int(JNumber({value}))))"
        rows[f"{name}_get_int"] = (
            "IO.print(whole(json_get_int(JObject(map_insert("
            f'map_new(), "n", JNumber({value}))), "n")))')
    compiled = pipeline.compile(
        SHOW + "".join(_function(*row) for row in rows.items()),
        file="json_int.vera")
    assert compiled.ok, [d.description for d in compiled.errors]
    return compiled.result


@pytest.fixture(scope="module")
def run(tmp_path_factory: pytest.TempPathFactory) -> Runner:
    """Run a function of the module on a host, once: its stdout and its
    trap's kind, `None` when it ends."""
    wasm = tmp_path_factory.mktemp("json_int") / "json_int.wasm"

    @cache  # kept-exempt: two hosts, by the module's one function for each row
    def ran(host: str, fn: str) -> tuple[str, str | None]:
        if host == "native":
            out = pipeline.run(_module(), fn)
            if out.trap is not None:
                return out.trap.stdout, out.trap.kind
            return out.stdout, None
        if not wasm.exists():
            wasm.write_bytes(_module().wasm_bytes)
        got = _run_node(wasm, fn=fn)
        return got["stdout"], got["trapKind"] if got["error"] is not None else None

    return ran


def _read(run: Runner, host: str, fn: str) -> tuple[str, str, dict[str, str]]:
    """The row *fn* prints: the number the value holds, the value's JSON
    text, and what each accessor gave."""
    stdout, trap = run(host, fn)
    assert trap is None, trap
    number, as_int, get_int, value, held = stdout.split("|")
    assert held == f'{{"n":{value}}}', "the object does not hold the value"
    return number, value, {"json_as_int": as_int, "json_get_int": get_int}


def _row(run: Runner, host: str, fn: str, number: float) -> dict[str, str]:
    """What each accessor gave in the row *fn*, whose number read back."""
    read, _, got = _read(run, host, fn)
    assert float(read) == number, "the number did not reach the accessor"
    return got


def _other(run: Runner, host: str, source: str, constructor: str,
           name: str) -> dict[str, str]:
    """What each accessor gave for the value *name*, which is not a number."""
    assert constructor in NOT_NUMBERS, (
        f"Json has the constructor {constructor}, and NOT_NUMBERS holds no "
        "value of it: add one")
    read, value, got = _read(run, host, f"{source}_{name}")
    assert (read, value) == ("no number", NOT_NUMBERS[constructor][name][1])
    return got


def test_repro_a_fraction_is_not_an_int(run: Runner) -> None:
    """The reported reading: `{"score": 82.5}` was `82`."""
    assert _row(run, "native", "parsed_half", 82.5) == {
        "json_as_int": "None", "json_get_int": "None"}
    assert _row(run, "native", "built_fraction", 42.7) == {
        "json_as_int": "None", "json_get_int": "None"}
    assert _row(run, "native", "built_whole", 42.0) == {
        "json_as_int": "42", "json_get_int": "42"}


@pytest.mark.parametrize("host", HOSTS)
@pytest.mark.parametrize("source", SOURCES)
@pytest.mark.parametrize("accessor", ACCESSORS)
@pytest.mark.parametrize("name", NUMBERS)
def test_an_accessor_gives_the_whole_number_or_none(
    name: str, accessor: str, source: str, host: str, run: Runner,
) -> None:
    number = NUMBERS[name]
    assert _row(run, host, f"{source}_{name}", number)[accessor] == expected(number)


@pytest.mark.parametrize("host", HOSTS)
@pytest.mark.parametrize("source", SOURCES)
@pytest.mark.parametrize("accessor", ACCESSORS)
@pytest.mark.parametrize(("constructor", "name"), OTHERS)
def test_a_value_that_is_not_a_number_is_none(
    constructor: str, name: str, accessor: str, source: str, host: str,
    run: Runner,
) -> None:
    assert _other(run, host, source, constructor, name)[accessor] == "None"


def test_no_constructor_but_a_number_is_an_int(run: Runner) -> None:
    """The cells above on one host, built, in every run: `true` is not `1`,
    `null` is not `0`, and `"42"` is not `42`."""
    assert "JNumber" in CONSTRUCTORS
    assert {(constructor, name): _other(run, "native", "built", constructor, name)
            for constructor, name in OTHERS} == {
        other: {"json_as_int": "None", "json_get_int": "None"}
        for other in OTHERS}


@pytest.mark.parametrize("host", HOSTS)
@pytest.mark.parametrize("text", SPELLINGS)
def test_the_value_decides_and_not_its_spelling(
    text: str, host: str, run: Runner,
) -> None:
    """`42`, `42.0` and `4.2e1` are one number."""
    got = _row(run, host, _spelling(text), float(text))
    assert set(got.values()) == {expected(float(text))}


@pytest.mark.parametrize("host", HOSTS)
@pytest.mark.parametrize("accessor", ("as_int", "get_int"))
@pytest.mark.parametrize("name", NON_FINITE)
def test_no_non_finite_number_reaches_an_accessor(
    name: str, accessor: str, host: str, run: Runner,
) -> None:
    """Making the `JNumber` stops the program, so nothing is printed."""
    assert run(host, f"{name}_{accessor}") == ("", "contract_violation")


def _both(run: Runner, name: str) -> set[str]:
    """What the two accessors gave for the number *name*, built natively."""
    return set(_row(run, "native", f"built_{name}", NUMBERS[name]).values())


def test_negative_zero_is_zero(run: Runner) -> None:
    assert _both(run, "negative_zero") == {"0"}


def test_two_to_the_63_is_none(run: Runner) -> None:
    assert NUMBERS["upper_bound"] == 9223372036854775808
    assert _both(run, "upper_bound") == {"None"}


def test_the_largest_double_below_two_to_the_63(run: Runner) -> None:
    assert _both(run, "largest_int") == {"9223372036854774784"}


def test_the_least_int_is_a_double(run: Runner) -> None:
    assert _both(run, "lower_bound") == {"-9223372036854775808"}


def test_the_double_below_the_least_int_is_none(run: Runner) -> None:
    assert NUMBERS["below_lower_bound"] == -9223372036854777856
    assert _both(run, "below_lower_bound") == {"None"}


def _own_text() -> str:
    """The library's text of `json_as_int`."""
    text = library_source("json")
    start = text.index("private fn json_as_int(")
    return text[start:text.index("private fn ", start + 1)]


def _of_a_number(result: str) -> str:
    """The body that gives *result* for the number `@Float64.0`, and `None`
    for any other value."""
    return f"match @Json.0 {{ JNumber(@Float64) -> {result}, _ -> None }}"


#: Bodies that break the rule: each body, a value it is wrong for, and what the
#: library's own body gives for that value.  A contract that says less than the
#: rule lets one of them through.  Where it allows `None` for a whole number in
#: range, that is `none`; where it allows `Some` for a fraction,
#: `fraction_dropped`; where it allows an `Int` below the number, `one_below`,
#: and above it, `one_above`.
WRONG_BODIES = {
    "none": ("None", _number(42.0), "42"),
    "one_below": (_of_a_number("Some(float_to_int(@Float64.0) - 1)"),
                  _number(42.0), "42"),
    "one_above": (_of_a_number("Some(float_to_int(@Float64.0) + 1)"),
                  _number(42.0), "42"),
    "fraction_dropped": (_of_a_number("Some(float_to_int(@Float64.0))"),
                         _number(42.7), "None"),
    "zero_for_a_fraction": ("Some(0)", _number(42.7), "None"),
    "zero_out_of_range": ("Some(0)", _number(1e30), "None"),
    "one_for_true": ("Some(1)", "JBool(true)", "None"),
}


@cache
def _under_the_contract() -> CompileResult:
    """One module: `json_as_int`'s own text as `own`, and under the same
    contract each wrong body, by its name.  `own_<name>` and `wrong_<name>`
    call the two with the value the wrong body is wrong for."""
    text = _own_text()
    head, opening, _ = text.partition("\n{\n")
    assert opening, "json_as_int's text has no line that opens its body"
    source = WHOLE + "\n" + text.replace("json_as_int", "own", 1)
    for name, (body, value, _) in WRONG_BODIES.items():
        source += head.replace("json_as_int", name, 1) + f"{opening}  {body}\n}}\n"
        source += _function(f"own_{name}", f"IO.print(whole(own({value})))")
        source += _function(f"wrong_{name}", f"IO.print(whole({name}({value})))")
    compiled = pipeline.compile(source, file="under_the_contract.vera")
    assert compiled.ok, [d.description for d in compiled.errors]

    # The splice left the contract as the library has it and changed the body.
    library = _functions()["json_as_int"]
    spliced = {tld.decl.name: tld.decl for tld in pipeline.parse(source).program.declarations
               if isinstance(tld.decl, ast.FnDecl)}
    assert spliced["own"].body == library.body
    for name in ("own", *WRONG_BODIES):
        assert spliced[name].contracts == library.contracts, name
        assert (spliced[name].body == library.body) == (name == "own"), name
    return compiled.result


@pytest.mark.parametrize("name", WRONG_BODIES)
def test_repro_the_contract_refuses_a_wrong_body(name: str) -> None:
    """A wrong body stops at `json_as_int`'s own postcondition, and the
    library's body gives its answer for the same value."""
    module = _under_the_contract()
    assert pipeline.run(module, f"own_{name}").stdout == WRONG_BODIES[name][2]
    trap = pipeline.run(module, f"wrong_{name}").trap
    assert trap is not None, "the contract let the wrong body through"
    assert trap.kind == "contract_violation"
    assert str(trap).startswith(f"Postcondition violation in {name}("), str(trap)


def test_a_number_that_is_not_finite_is_none() -> None:
    """`json_as_int`'s own text, over a type whose number has no refinement:
    it gives `None` for NaN and each infinity, and does not trap.  `42.0` is
    the control."""
    source = """\
private data Loose {
  JNull,
  JBool(Bool),
  JNumber(Float64),
  JString(String),
  JArray(Array<Loose>),
  JObject(Map<String, Loose>)
}

""" + _own_text().replace("Json", "Loose").replace("json_as", "loose_as")
    for name, value in {**NON_FINITE, "control": "42.0"}.items():
        source += f"""
public fn {name}_in(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{{
  match loose_as_int(JNumber({value})) {{
    Some(@Int) -> @Int.0,
    None -> -7
  }}
}}
"""
    compiled = pipeline.compile(source, file="loose.vera")
    assert compiled.ok, [d.description for d in compiled.errors]
    got = {name: pipeline.run(compiled.result, f"{name}_in").value
           for name in (*NON_FINITE, "control")}
    assert got == {"nan": -7, "inf": -7, "minus_inf": -7, "control": 42}


def test_a_document_rounds_an_integer_before_it_is_read(run: Runner) -> None:
    """`9007199254740993` is 2^53 + 1, which no `Float64` is."""
    got = _row(run, "native", _spelling("9007199254740993"), 9007199254740992.0)
    assert set(got.values()) == {"9007199254740992"}


def _functions() -> dict[str, ast.FnDecl]:
    return {tld.decl.name: tld.decl for tld in _library_file("json").declarations
            if isinstance(tld.decl, ast.FnDecl)}


def test_the_accessors_that_yield_an_int() -> None:
    """The matrix reads every library function from a `Json` to an
    `Option<Int>`."""
    assert {name for name, fn in _functions().items()
            if ast.format_type_expr(fn.return_type) == "@Option<Int>"
            or ast.format_type_expr(fn.return_type) == "Option<Int>"
            } == set(ACCESSORS)


def test_one_function_converts() -> None:
    """`json_as_int` alone turns a number into an `Int`: an accessor with a
    conversion of its own would hold a rule of its own."""
    def converts(node: object) -> bool:
        if isinstance(node, ast.FnCall) and node.name in FLOAT_CONVERSIONS:
            return True
        if isinstance(node, (tuple, list)):
            return any(converts(child) for child in node)
        return isinstance(node, ast.Node) and any(
            converts(getattr(node, field.name)) for field in fields(node))

    assert {name for name, fn in _functions().items() if converts(fn)} == {
        "json_as_int"}
