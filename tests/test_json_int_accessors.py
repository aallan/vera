"""``json_as_int`` gives ``Some(n)`` exactly when the JSON value is a number
equal to the ``Int`` ``n``, and ``None`` otherwise (spec section 9.6.23).

It truncated before, so ``{"score": 82.5}`` read as ``82`` with nothing said.
A program that wants the fraction dropped writes the conversion:
``json_as_number``, then ``float_to_int``.

The class: every number a ``JNumber`` can be given, read by every accessor
that yields an ``Int``.  The rule is written once, in the contract of
``json_as_int`` in ``vera/library/json.vera``, and ``json_get_int`` calls it;
`test_the_accessors_that_yield_an_int` holds that list to the library's own
declarations and `test_one_function_converts` holds the conversion to one
function.  The matrix is the number's shape (whole and fractional of each
sign, both zeros, the doubles nearest a whole number, above 2^53, each side of
each bound of ``Int``, far outside it) by the accessor, by where the ``Json``
came from (a constructor, or ``json_parse``), by the runtime (native, and the
browser's under Node).  The expected value is computed in Python from the
double.  Each cell first holds that ``json_as_number`` reads that double back,
so a ``None`` is the accessor's answer and not a number that never arrived.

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

NON_FINITE = {"nan": "nan()", "inf": "infinity()", "minus_inf": "-infinity()"}

SHOW = """\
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

-- A row's name, the object whose "n" is the number, then the number.
private fn show(@String, @Json, @Json -> @Unit)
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
  IO.print("\\(@String.3)|\\(@String.2)|\\(@String.1)|\\(@String.0)\\n")
}
"""


def expected(number: float) -> str:
    """What an accessor gives for *number*, by the rule."""
    if number.is_integer() and -(2**63) <= number < 2**63:
        return str(int(number))
    return "None"


def _show(name: str, number: float | str, source: str) -> str:
    """The call of `show` for one row."""
    if source == "parsed":
        text = number if isinstance(number, str) else repr(number)
        return (f'show("{name}", document("{{\\"n\\":{text}}}"), '
                f'document("{text}"))')
    # Every digit of the double, as Vera writes a literal.
    literal = format(Decimal(number), "f")
    value = f"JNumber({literal if '.' in literal else literal + '.0'})"
    return f'show("{name}", JObject(map_insert(map_new(), "n", {value})), {value})'


@cache
def _module() -> CompileResult:
    """One module: `built` and `parsed` print a row for each number,
    `spellings` one for each spelling, and `<value>` alone makes a `JNumber`
    of a number that is not finite and reads it."""
    def fn(name: str, calls: list[str]) -> str:
        return (f"\npublic fn {name}(@Unit -> @Unit)\n  requires(true)\n"
                "  ensures(true)\n  effects(<IO>)\n{\n  "
                + ";\n  ".join(calls) + "\n}\n")

    source = SHOW + "".join(
        fn(source, [_show(name, number, source)
                    for name, number in NUMBERS.items()])
        for source in SOURCES)
    source += fn("spellings", [_show(text, text, "parsed") for text in SPELLINGS])
    for name, value in NON_FINITE.items():
        source += fn(f"{name}_as_int",
                     [f"IO.print(whole(json_as_int(JNumber({value}))))"])
        source += fn(f"{name}_get_int",
                     ["IO.print(whole(json_get_int(JObject(map_insert("
                      f'map_new(), "n", JNumber({value}))), "n")))'])
    compiled = pipeline.compile(source, file="json_int.vera")
    assert compiled.ok, [d.description for d in compiled.errors]
    return compiled.result


@pytest.fixture(scope="module")
def run(tmp_path_factory: pytest.TempPathFactory) -> Runner:
    """Run a function of the module on a host, once: its stdout and its
    trap's kind, `None` when it ends."""
    wasm = tmp_path_factory.mktemp("json_int") / "json_int.wasm"

    @cache  # kept-exempt: two hosts, by the module's nine functions
    def ran(host: str, fn: str) -> tuple[str, str | None]:
        if host == "native":
            out = pipeline.run(_module(), fn)
            if out.trap is not None:
                return out.trap.stdout, out.trap.kind
            return out.stdout, None
        wasm.write_bytes(_module().wasm_bytes)
        got = _run_node(wasm, fn=fn)
        return got["stdout"], got["trapKind"] if got["error"] is not None else None

    return ran


def _row(run: Runner, host: str, fn: str, name: str, number: float) -> dict[str, str]:
    """What each accessor gave in the row *name*, whose number read back."""
    stdout, trap = run(host, fn)
    assert trap is None, trap
    rows = {row[0]: row[1:] for row in
            (line.split("|") for line in stdout.splitlines())}
    read, as_int, get_int = rows[name]
    assert float(read) == number, "the number did not reach the accessor"
    return {"json_as_int": as_int, "json_get_int": get_int}


def test_repro_a_fraction_is_not_an_int(run: Runner) -> None:
    """The reported reading: `{"score": 82.5}` was `82`."""
    assert _row(run, "native", "parsed", "half", 82.5) == {
        "json_as_int": "None", "json_get_int": "None"}
    assert _row(run, "native", "built", "fraction", 42.7) == {
        "json_as_int": "None", "json_get_int": "None"}
    assert _row(run, "native", "built", "whole", 42.0) == {
        "json_as_int": "42", "json_get_int": "42"}


@pytest.mark.parametrize("host", HOSTS)
@pytest.mark.parametrize("source", SOURCES)
@pytest.mark.parametrize("accessor", ACCESSORS)
@pytest.mark.parametrize("name", NUMBERS)
def test_an_accessor_gives_the_whole_number_or_none(
    name: str, accessor: str, source: str, host: str, run: Runner,
) -> None:
    number = NUMBERS[name]
    assert _row(run, host, source, name, number)[accessor] == expected(number)


@pytest.mark.parametrize("host", HOSTS)
@pytest.mark.parametrize("text", SPELLINGS)
def test_the_value_decides_and_not_its_spelling(
    text: str, host: str, run: Runner,
) -> None:
    """`42`, `42.0` and `4.2e1` are one number."""
    got = _row(run, host, "spellings", text, float(text))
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
    return set(_row(run, "native", "built", name, NUMBERS[name]).values())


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


def test_a_number_that_is_not_finite_is_none() -> None:
    """`json_as_int`'s own text, over a type whose number has no refinement:
    it gives `None` for NaN and each infinity, and does not trap.  `42.0` is
    the control."""
    text = library_source("json")
    start = text.index("private fn json_as_int(")
    end = text.index("private fn ", start + 1)
    source = """\
private data Loose {
  JNull,
  JBool(Bool),
  JNumber(Float64),
  JString(String),
  JArray(Array<Loose>),
  JObject(Map<String, Loose>)
}

""" + text[start:end].replace("Json", "Loose").replace("json_as", "loose_as")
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
    got = _row(run, "native", "spellings", "9007199254740993", 9007199254740992.0)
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
