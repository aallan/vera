"""#2021: a float literal too large for `Float64` is a compile error.

The rule (spec §1.6 "Float Literals" and §4.2): a float literal whose
nearest `Float64` is not finite is refused (E041) where it is read, so
every command that reads the program refuses it, at the literal.  That is
a decimal from `2^1024 - 2^970` up, the bound `parse_float64` states
(§9.6.15): the decimal halfway between the largest finite `Float64` and
`2^1024` rounds to the even one, which is the infinity.  A non-zero literal
too small for `Float64` is accepted and is the zero it rounds to, as
`parse_float64` reads it.

Before this the transformer read the literal with Python's `float()`,
which returns infinity for such a decimal, and no later stage looked: the
program checked, verified and ran, computing with `inf` where its text had
a finite number.

The instrument is a matrix over the positions a float literal can stand in
(a function body, a `let`, a call's argument, an array element, a `match`
arm, a `where` helper, a `State` handler's initial state, under a unary
minus, inside a string interpolation, a `requires`, an `ensures`, a
refinement predicate and an `assert`) crossed with the magnitudes either
side of both ends: the largest finite `Float64` written out in full, the
decimal just below the boundary, the boundary itself, one above it and a
400-digit literal; the smallest subnormal, a non-zero decimal below half of
it, and `0.0`.  Every decimal is built from Python integers, never by
hand.  A refused cell is held to E041 at the literal's line and column by
every command that reads a program (`ast`, `check`, `verify`, `compile`,
`run`, `test`, `fmt` and `fmt --check`) and by the language server.  An
accepted cell runs: a cell whose literal is a value returns
`float(text)` (negated under the minus), and a cell whose literal is in a
predicate holds exactly at `float(text)`, the run with that argument
passing and the run with the next `Float64` up trapping.
"""

from __future__ import annotations

import json
import math
import sys
from decimal import Decimal
from pathlib import Path

import pytest

from tests import pipeline

# A generated class instrument (tests/matrix_sample.py): a pull request runs
# a sample of its cells, and all of them when it changes this file or the
# module that decides its class, the transformer, which reads a literal.
pytestmark = pytest.mark.matrix(decides=["vera/transform.py"])


# =====================================================================
# The magnitudes
# =====================================================================

#: The decimal from which a literal rounds to infinity (spec §9.6.15).
_BOUNDARY = 2**1024 - 2**970

#: Each magnitude's literal text, and whether it is accepted.
MAGNITUDES: dict[str, tuple[str, bool]] = {
    # The largest finite `Float64`, every digit of its integer value.
    "max_finite": (f"{int(sys.float_info.max)}.0", True),
    # Below the boundary by less than one: rounds to the largest finite.
    "just_below": (f"{_BOUNDARY - 1}.9999999999", True),
    "boundary": (f"{_BOUNDARY}.0", False),
    "just_above": (f"{_BOUNDARY + 1}.0", False),
    "digits_400": (f"{10**400 - 1}.0", False),
    # The smallest subnormal, `2^-1074`, in its shortest positional form.
    "min_subnormal": (format(Decimal(repr(5e-324)), "f"), True),
    # A non-zero decimal below half the smallest subnormal: it is `0.0`.
    "below_half_subnormal": ("0." + "0" * 400 + "1", True),
    "zero": ("0.0", True),
}


def test_the_magnitudes_are_the_ones_named() -> None:
    """The decimals sit where their names say, by Python's correctly rounded
    `float()`: the oracle every accepted cell compares against."""
    assert float(MAGNITUDES["max_finite"][0]) == sys.float_info.max
    assert float(MAGNITUDES["just_below"][0]) == sys.float_info.max
    assert math.isinf(float(MAGNITUDES["boundary"][0]))
    assert math.isinf(float(MAGNITUDES["just_above"][0]))
    assert float(MAGNITUDES["min_subnormal"][0]) == 5e-324
    assert 0 < Decimal(MAGNITUDES["below_half_subnormal"][0]) < Decimal(2) ** -1075
    assert float(MAGNITUDES["below_half_subnormal"][0]) == 0.0
    assert len(MAGNITUDES["digits_400"][0].split(".")[0]) == 400


# =====================================================================
# The positions
# =====================================================================

_CONTRACT = "  requires(true)\n  ensures(true)\n  effects(pure)\n"


def _unit_fn(body: str, after: str = "", result: str = "Float64") -> str:
    return (f"public fn f(@Unit -> @{result})\n{_CONTRACT}"
            f"{{\n  {body}\n}}\n{after}")


#: A position whose literal is the value `f(())` returns: its template,
#: with `{L}` where the literal stands, and the sign the value takes.
VALUE_POSITIONS: dict[str, tuple[str, int]] = {
    "body": (_unit_fn("{L}"), 1),
    "let": (_unit_fn("let @Float64 = {L};\n  @Float64.0"), 1),
    "argument": (
        "private fn idf(@Float64 -> @Float64)\n" + _CONTRACT
        + "{\n  @Float64.0\n}\n\n" + _unit_fn("idf({L})"), 1),
    "array_element": (
        _unit_fn("let @Array<Float64> = [{L}];\n  @Array<Float64>.0[0]"), 1),
    "match_arm": (
        _unit_fn("match Some(1) {\n    Some(@Int) -> {L},\n"
                 "    None -> 1.5\n  }"), 1),
    "where_helper": (
        _unit_fn("g(())", "where {\n  fn g(@Unit -> @Float64)\n"
                 "    requires(true)\n    ensures(true)\n"
                 "    effects(pure)\n  {\n    {L}\n  }\n}\n"), 1),
    "handler_state": (
        _unit_fn("handle[State<Float64>](@Float64 = {L}) {\n"
                 "    get(@Unit) -> { resume(@Float64.0) },\n"
                 "    put(@Float64) -> { resume(()) }\n"
                 "  } in {\n    get(())\n  }"), 1),
    "unary_minus": (_unit_fn("-{L}"), -1),
}

#: A position whose literal stands in a predicate over `f`'s argument,
#: which holds exactly when the argument is the literal's value.
_ARG_CONTRACT = "  ensures(true)\n  effects(pure)\n"
PREDICATE_POSITIONS: dict[str, str] = {
    "requires": ("public fn f(@Float64 -> @Float64)\n"
                 "  requires(@Float64.0 == {L})\n" + _ARG_CONTRACT
                 + "{\n  @Float64.0\n}\n"),
    "ensures": ("public fn f(@Float64 -> @Float64)\n  requires(true)\n"
                "  ensures(@Float64.result == {L})\n  effects(pure)\n"
                "{\n  @Float64.0\n}\n"),
    "refinement": ("type Pinned = { @Float64 | @Float64.0 == {L} };\n\n"
                   "public fn f(@Pinned -> @Float64)\n  requires(true)\n"
                   + _ARG_CONTRACT + "{\n  @Pinned.0\n}\n"),
    "assert": ("public fn f(@Float64 -> @Float64)\n  requires(true)\n"
               + _ARG_CONTRACT
               + "{\n  assert(@Float64.0 == {L});\n  @Float64.0\n}\n"),
}

#: The interpolation position: `f` returns the literal as a string.
_INTERPOLATION = _unit_fn('"\\({L})"', result="String")

POSITIONS = sorted([*VALUE_POSITIONS, *PREDICATE_POSITIONS, "interpolation"])


def _template(position: str) -> str:
    if position in VALUE_POSITIONS:
        return VALUE_POSITIONS[position][0]
    if position in PREDICATE_POSITIONS:
        return PREDICATE_POSITIONS[position]
    return _INTERPOLATION


def _source(position: str, literal: str) -> str:
    return _template(position).replace("{L}", literal)


def _where(source: str, literal: str) -> tuple[int, int]:
    """The 1-based line and column of *literal* in *source*: it stands
    there once, and nothing else holds its digits."""
    assert source.count(literal) == 1, "the literal stands once"
    before = source[:source.index(literal)]
    return before.count("\n") + 1, len(before) - before.rfind("\n")


CELLS = [(p, m) for p in POSITIONS for m in MAGNITUDES]


# =====================================================================
# Refused cells: every command, at the literal
# =====================================================================

#: The commands that read a program, and whether they speak `--json`.
_COMMANDS: list[tuple[tuple[str, ...], bool]] = [
    (("ast", "--json"), True),
    (("check", "--json"), True),
    (("verify", "--json"), True),
    (("test", "--json"), True),
    (("compile",), False),
    (("run", "--fn", "f"), False),
    (("fmt",), False),
    (("fmt", "--check"), False),
]


def _refused_everywhere(path: Path, line: int, column: int) -> None:
    for args, as_json in _COMMANDS:
        result = pipeline.cli(*args, path)
        assert result.returncode != 0, (args, result.stdout, result.stderr)
        if as_json:
            envelope = result.json()
            assert envelope["ok"] is False, args
            codes = [(d["error_code"], d["location"]["line"],
                      d["location"]["column"])
                     for d in envelope["diagnostics"]]
            assert codes == [("E041", line, column)], (args, codes)
        else:
            text = result.stdout + result.stderr
            assert text.count("[E041]") == 1, (args, text)
            assert f"{path}:{line}:{column}" in text or (
                f"line {line}, column {column}" in text), (args, text)


def _refused_by_the_language_server(path: Path, source: str, line: int,
                                    column: int) -> None:
    from vera.lsp.features import analyze
    from vera.obligations.session import VerificationSession

    analysis = analyze(VerificationSession(), path.as_uri(), source)
    found = [(d.error_code, d.location.line, d.location.column)
             for d in analysis.diagnostics if d.severity == "error"]
    assert found == [("E041", line, column)], found


# =====================================================================
# Accepted cells: the value is `float(text)`
# =====================================================================


def _next_up(value: float) -> float:
    return math.nextafter(value, math.inf)


def _accepted(position: str, literal: str, source: str) -> None:
    expected = float(literal)
    verified = pipeline.verify(source)
    errors = [d.error_code for d in verified.diagnostics
              if d.severity == "error"]
    # The `ensures` cell's postcondition does not hold for every argument,
    # and the verifier says so (E500); every other cell verifies.
    assert errors == (["E500"] if position == "ensures" else []), (
        verified.diagnostics)
    if position in VALUE_POSITIONS:
        sign = VALUE_POSITIONS[position][1]
        ran = pipeline.run(source, fn="f", args=[])
        assert ran.ok, ran.diagnostics
        assert ran.value == sign * expected, (ran.value, sign * expected)
        assert math.copysign(1.0, float(ran.value)) == math.copysign(  # type: ignore[arg-type]
            1.0, sign * expected)
        return
    if position == "interpolation":
        ran = pipeline.run(source, fn="f", args=[])
        shown = pipeline.run(
            _unit_fn("float_to_string({L})", result="String").replace(
                "{L}", literal), fn="f", args=[])
        assert ran.ok and shown.ok
        assert ran.value == shown.value
        assert float(str(ran.value)) == expected, ran.value
        return
    # A predicate position: the literal's value passes, the next one up
    # does not (the refinement and the `requires` are checked where the
    # function is entered, the `ensures` where it returns).
    passing = pipeline.run(source, fn="f", args=[expected])
    assert passing.ok, passing.diagnostics
    failing = pipeline.run(source, fn="f", args=[_next_up(expected)])
    assert not failing.ok and failing.trap is not None, position


@pytest.mark.parametrize(("position", "magnitude"), CELLS,
                         ids=[f"{p}-{m}" for p, m in CELLS])
def test_a_float_literal_is_refused_exactly_when_it_is_not_finite(
    position: str, magnitude: str, tmp_path: Path,
) -> None:
    literal, accepted = MAGNITUDES[magnitude]
    source = _source(position, literal)
    if accepted:
        _accepted(position, literal, source)
        return
    path = tmp_path / "main.vera"
    path.write_text(source, encoding="utf-8")
    line, column = _where(source, literal)
    _refused_everywhere(path, line, column)
    _refused_by_the_language_server(path, source, line, column)


# =====================================================================
# The issue's program, and the literal in an imported module
# =====================================================================

_REPRO = ("public fn f(@Unit -> @Float64)\n  requires(true)\n"
          "  ensures(true)\n  effects(pure)\n{\n  " + "9" * 310 + ".0\n}\n")


def test_repro_the_issues_literal_is_refused_at_check() -> None:
    """#2021: `9` written 310 times and then `.0` checked, and ran as
    `inf`, at 1c5e23df."""
    checked = pipeline.check(_REPRO)
    assert [(d.error_code, d.location.line, d.location.column)
            for d in checked.diagnostics] == [("E041", 6, 3)]


def test_repro_the_issues_literal_is_refused_by_vera_ast(
    tmp_path: Path,
) -> None:
    """`vera ast --json` printed the literal's value as the string
    `"inf"`; it now refuses the program as every other command does."""
    path = tmp_path / "main.vera"
    path.write_text(_REPRO, encoding="utf-8")
    result = pipeline.cli("ast", "--json", path)
    assert result.returncode != 0
    envelope = result.json()
    assert [d["error_code"] for d in envelope["diagnostics"]] == ["E041"]
    assert '"inf"' not in result.stdout


def test_repro_the_diagnostic_says_to_write_infinity() -> None:
    """The fix names `infinity()`, the spelling of the value the literal
    would have been."""
    diagnostic = pipeline.check(_REPRO).diagnostics[0]
    assert "infinity()" in diagnostic.fix
    assert diagnostic.spec_ref and diagnostic.rationale


def test_repro_a_literal_in_an_imported_module_is_refused(
    tmp_path: Path,
) -> None:
    """The resolver parses an imported module through the same transform:
    the program is refused (E013, the module that does not parse), the
    message carrying the module's E041 at its literal."""
    entry = pipeline.write_tree(tmp_path, {
        "big.vera": _REPRO,
        "main.vera": ("import big;\n\npublic fn main(@Unit -> @Unit)\n"
                      "  requires(true)\n  ensures(true)\n  effects(pure)\n"
                      "{\n  ()\n}\n"),
    })
    checked = pipeline.check(entry)
    assert [d.error_code for d in checked.diagnostics] == ["E013"]
    description = checked.diagnostics[0].description
    assert "[E041]" in description and "line 6, column 3" in description, (
        description)


def test_repro_json_of_ast_holds_the_largest_finite_literal_as_a_number(
    tmp_path: Path,
) -> None:
    """The largest finite literal is accepted, and `vera ast --json` holds
    it as the JSON number it is."""
    literal = MAGNITUDES["max_finite"][0]
    path = tmp_path / "main.vera"
    path.write_text(_source("body", literal), encoding="utf-8")
    result = pipeline.cli("ast", "--json", path)
    assert result.returncode == 0, result.stderr
    assert '"inf"' not in result.stdout
    assert sys.float_info.max in _numbers(json.loads(result.stdout))


def _numbers(node: object) -> list[float]:
    """Every float a JSON document holds, at any depth."""
    if isinstance(node, float):
        return [node]
    if isinstance(node, dict):
        return [x for v in node.values() for x in _numbers(v)]
    if isinstance(node, list):
        return [x for v in node for x in _numbers(v)]
    return []


_ACCEPTED = [m for m, (_, ok) in MAGNITUDES.items() if ok]


@pytest.mark.parametrize("magnitude", _ACCEPTED)
def test_fmt_keeps_an_accepted_literals_value(
    magnitude: str, tmp_path: Path,
) -> None:
    """`vera fmt` writes a literal in its canonical form, the shortest
    decimal that reads back as its value, positionally: the text may change
    (the decimal just below the boundary becomes the largest finite
    `Float64`'s), the value does not, and the output is accepted."""
    literal = MAGNITUDES[magnitude][0]
    path = tmp_path / "main.vera"
    path.write_text(_source("body", literal), encoding="utf-8")
    result = pipeline.cli("fmt", path)
    assert result.returncode == 0, result.stderr
    written = result.stdout.split("{\n  ", 1)[1].split("\n", 1)[0]
    assert float(written) == float(literal), written
    assert pipeline.parse(result.stdout).ok
