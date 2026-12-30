"""A function has one termination measure, read from one place (#2156).

Six readers chose a function's `decreases` clause by four rules: the runtime
guard read the first clause, the verifier obligated each, the obligation table
kept a row for each and the last one's operations, and the call graph asked for
any.  So `decreases(@Int.0)` then `decreases(0)` was an obligation left to run
time that no compiled check answered.  A function now has at most one
`decreases` clause (spec §5.6.1): a later one is refused (E194), and
`FnDecl.decreases` is the one selection every phase reads.

* **The matrix** crosses the number of clauses (0 to 3), where they stand among
  `requires` and `ensures`, the recursion that holds them (a self call, either
  member of a cycle through a `where` block, either member of a cycle of
  top-level functions) and the measure (proved; left to run time and
  decreasing; left to run time and stuck).  Two or three clauses are refused at
  each surplus clause.  One is accepted: its obligation has the expected
  status, the reconciliation join finds a check for every claim, and the run
  returns or traps as the measure says.  None is the missing measure, E137.
* **The readers** are held to the accessor over the two reported programs, with
  the checker's refusal set aside: one record, one row, and a guard built from
  the first clause.
* **The scan** fails on any use of `ast.Decreases` in `vera/` outside a named
  list of places, none of which chooses a function's measure.
"""

from __future__ import annotations

import ast as pyast
import itertools
from collections import Counter
from pathlib import Path
from typing import Any

import pytest

from tests import pipeline
from vera import ast
from vera.checker.core import TypeChecker
from vera.codegen import compile as codegen_compile
from vera.codegen import execute
from vera.runtime.traps import WasmTrapError
from vera.typed import build
from vera.verifier import verify

# A generated class instrument (tests/matrix_sample.py): a pull request runs a
# sample of its parametrised cells, and all of them when it changes this file
# or a module that decides its class: the accessor, the refusal and the
# readers.
pytestmark = pytest.mark.matrix(
    decides=[
        "vera/ast.py",
        "vera/callgraph.py",
        "vera/checker/core.py",
        "vera/codegen/contracts.py",
        "vera/codegen/core.py",
        "vera/obligations/table.py",
        "vera/tester.py",
        "vera/verifier.py",
    ],
)

ROOT = Path(__file__).resolve().parent.parent

SHAPES = ("self", "where_parent", "where_helper", "top_first", "top_second")
MEASURES = ("proved", "guarded", "stuck")
POSITIONS = ("after", "before", "between", "split")

#: The clause each measure writes, and the recursive call's argument.  Under
#: "guarded" the argument is a call whose contract says nothing of its result,
#: so the measure decreases and no proof can say so.
_CLAUSE = {"proved": "@Int.0", "guarded": "@Int.0", "stuck": "0"}
_ARGUMENT = {
    "proved": "@Int.0 - 1", "guarded": "step(@Int.0)", "stuck": "@Int.0 - 1",
}
_SURPLUS = "@Int.0 + 1"

_STEP = """private fn step(@Int -> @Int)
  requires(@Int.0 > 0)
  ensures(true)
  effects(pure)
{
  @Int.0 - 1
}

"""


def _contracts(clauses: list[str], position: str) -> list[str]:
    """`requires` and `ensures` with *clauses* placed among them."""
    if position == "after":
        return ["requires(true)", "ensures(true)", *clauses]
    if position == "before":
        return [*clauses, "requires(true)", "ensures(true)"]
    if position == "between":
        return ["requires(true)", *clauses, "ensures(true)"]
    assert position == "split"
    return [clauses[0], "requires(true)", *clauses[1:2], "ensures(true)",
            *clauses[2:]]


def _fn(head: str, contracts: list[str], callee: str, argument: str) -> str:
    lines = "".join(f"  {c}\n" for c in contracts)
    return (f"{head}(@Int -> @Int)\n{lines}  effects(pure)\n{{\n"
            f"  if @Int.0 <= 0 then {{ 0 }} else {{ {callee}({argument}) }}\n"
            "}\n")


def _program(shape: str, clauses: list[str], position: str,
             argument: str) -> str:
    """The recursion *shape*, whose named member carries *clauses* and whose
    other member, where it has one, carries the one clause `@Int.0`."""
    held = _contracts([f"decreases({c})" for c in clauses], position)
    plain = _contracts(["decreases(@Int.0)"], "after")
    if shape == "self":
        return _STEP + _fn("public fn f", held, "f", argument)
    first, second = ((held, plain) if shape in ("where_parent", "top_first")
                     else (plain, held))
    if shape.startswith("top"):
        return (_STEP + _fn("public fn f", first, "g", argument) + "\n"
                + _fn("private fn g", second, "f", argument))
    helper = "".join(f"  {line}\n" for line in
                     _fn("fn g", second, "f", argument).splitlines())
    return (_STEP + _fn("public fn f", first, "g", argument)
            + "where {\n" + helper + "}\n")


def _surplus_sites(source: str, count: int) -> list[tuple[int, int]]:
    """Where the clauses after the first stand, in the function that has
    *count* of them."""
    runs: list[list[tuple[int, int]]] = [[]]
    for number, line in enumerate(source.splitlines(), 1):
        if line.lstrip().startswith("effects("):
            runs.append([])
        elif "decreases(" in line:
            runs[-1].append((number, line.index("decreases(") + 1))
    (sites,) = [run for run in runs if len(run) == count]
    return sites[1:]


# =====================================================================
# The matrix
# =====================================================================

#: Two or three clauses.  *lead* says whether the named measure is the first
#: clause or the last; where the named measure is the proved one, the surplus
#: clauses differ from it only in text, so one order is enough.
REFUSED = [
    (count, position, shape, measure, lead)
    for count, position, shape, measure, lead in itertools.product(
        (2, 3), POSITIONS, SHAPES, MEASURES, ("first", "last"))
    if measure != "proved" or lead == "first"
]

#: One clause.  A single clause cannot be split.
ACCEPTED = [
    (position, shape, measure)
    for position, shape, measure in itertools.product(
        POSITIONS, SHAPES, MEASURES)
    if position != "split"
]


@pytest.mark.parametrize(
    ("count", "position", "shape", "measure", "lead"), REFUSED)
def test_a_second_clause_is_refused_where_it_stands(
    count: int, position: str, shape: str, measure: str, lead: str,
) -> None:
    clauses = [_SURPLUS] * (count - 1)
    clauses.insert(0 if lead == "first" else count - 1, _CLAUSE[measure])
    source = _program(shape, clauses, position, _ARGUMENT[measure])
    found = [(d.error_code, d.location.line, d.location.column)
             for d in pipeline.check(source).errors]
    assert found == [("E194", line, column)
                     for line, column in _surplus_sites(source, count)]


@pytest.mark.parametrize(("position", "shape", "measure"), ACCEPTED)
def test_one_clause_has_its_check_and_runs_as_it_says(
    position: str, shape: str, measure: str,
) -> None:
    source = _program(
        shape, [_CLAUSE[measure]], position, _ARGUMENT[measure])
    verified = pipeline.verify(source, reconcile=True)
    assert verified.ok, verified.errors
    assert not {"E541", "W004"} & {
        d.error_code for d in verified.diagnostics}
    records = [o for o in verified.obligations if o.kind == "decreases"]
    assert len(records) == (1 if shape == "self" else 2)
    expected = "verified" if measure == "proved" else "tier3"
    named = [o for o in records if o.expr_text == _CLAUSE[measure]]
    assert named and {o.status for o in named} == {expected}

    ran = pipeline.run(source, fn="f", args=[5])
    if measure == "stuck":
        assert isinstance(ran.trap, WasmTrapError), ran
        assert "failed to decrease" in str(ran.trap)
    else:
        assert ran.value == 0


@pytest.mark.parametrize("shape", SHAPES)
def test_no_clause_is_the_missing_measure(shape: str) -> None:
    source = _program(shape, [], "after", "@Int.0 - 1")
    assert [d.error_code for d in pipeline.check(source).errors] == ["E137"]


# =====================================================================
# The reported programs, and what the refusal says
# =====================================================================

def _down(*clauses: str) -> str:
    written = "".join(f"  decreases({c})\n" for c in clauses)
    return (f"public fn down(@Int -> @Int)\n  requires(@Int.0 >= 0)\n"
            f"  ensures(true)\n{written}  effects(pure)\n{{\n"
            "  if @Int.0 == 0 then { 0 } else { down(@Int.0 - 1) }\n}\n")


@pytest.mark.parametrize("clauses", [("@Int.0", "0"), ("0", "@Int.0")])
def test_repro_2156_both_orders_are_refused(clauses: tuple[str, str]) -> None:
    (error,) = pipeline.check(_down(*clauses)).errors
    assert (error.error_code, error.location.line, error.location.column) == (
        "E194", 5, 3)
    assert error.source_line.strip() == f"decreases({clauses[1]})"


def test_the_refusal_is_the_whole_text() -> None:
    (error,) = pipeline.check(_down("@Int.0", "0")).errors
    assert error.description == (
        "Function 'down' has more than one decreases() clause.")
    assert error.rationale == (
        "A recursive call compares the callee's one termination measure with "
        "the caller's. A second measure adds no proof of termination, and one "
        "clause already holds several components.")
    assert error.fix == (
        "Write one decreases() clause. For several components, write them in "
        "that clause as a lexicographic tuple: `decreases(a, b)`.")
    assert error.spec_ref == 'Chapter 5, Section 5.6.1 "Decreases Clauses"'


def test_the_fix_applied_clears_the_refusal() -> None:
    """One clause that holds both components, in either order."""
    for clause in ("@Int.0, 0", "0, @Int.0"):
        verified = pipeline.verify(_down(clause), reconcile=True)
        assert verified.ok, verified.errors
        assert pipeline.run(_down(clause), fn="down", args=[3]).value == 0


def test_a_function_that_does_not_recurse_or_may_diverge_has_one_too() -> None:
    """The rule is the declaration's, not the recursion's."""
    flat = _down("@Int.0", "0").replace("down(@Int.0 - 1)", "1")
    diverging = _down("@Int.0", "0").replace(
        "effects(pure)", "effects(<Diverge>)")
    for source in (flat, diverging):
        assert [d.error_code for d in pipeline.check(source).errors] == [
            "E194"]


def test_a_second_clause_in_an_imported_module_is_refused(
    tmp_path: Path,
) -> None:
    """The importer's check reports it, in the module's own file."""
    pipeline.write_tree(tmp_path, {
        "m.vera": "module m;\n\n" + _down("@Int.0", "0"),
        "main.vera": (
            "import m(down);\n\npublic fn main(@Unit -> @Int)\n"
            "  requires(true)\n  ensures(true)\n  effects(pure)\n{\n"
            "  down(3)\n}\n"),
    })
    (error,) = pipeline.check(tmp_path / "main.vera").errors
    assert (error.error_code, error.location.line) == ("E194", 7)
    assert Path(error.location.file or "").name == "m.vera"


def test_every_clause_is_still_checked_as_a_measure() -> None:
    """The refusal of a surplus clause hides nothing wrong inside it."""
    codes = [d.error_code for d in pipeline.check(
        _down("@Int.0", "true")).errors]
    assert codes == ["E194", "E127"]


def test_requires_and_ensures_still_repeat() -> None:
    source = _down("@Int.0").replace(
        "  ensures(true)\n",
        "  requires(@Int.0 < 100)\n  ensures(true)\n"
        "  ensures(@Int.result == 0)\n")
    assert pipeline.verify(source, reconcile=True).ok


# =====================================================================
# One accessor, and every reader through it
# =====================================================================

def _parsed_down(*clauses: str) -> ast.FnDecl:
    decl = pipeline.parse(_down(*clauses)).program.declarations[0].decl
    assert isinstance(decl, ast.FnDecl)
    return decl


def test_the_accessor_is_the_first_clause_or_none() -> None:
    assert _parsed_down().decreases is None
    one = _parsed_down("@Int.0")
    assert one.decreases is one.contracts[2]
    two = _parsed_down("@Int.0", "0")
    assert two.decreases is two.contracts[2]


@pytest.mark.parametrize(("clauses", "status", "value"), [
    (("@Int.0", "0"), "verified", 0),
    (("0", "@Int.0"), "tier3", None),
])
def test_every_phase_reads_the_accessors_clause(
    monkeypatch: pytest.MonkeyPatch,
    clauses: tuple[str, str], status: str, value: int | None,
) -> None:
    """With the refusal set aside, a program of two clauses is the one
    program that can tell a reader of another clause from a reader of the
    accessor's: the record, the row and the guard are each the first's."""
    refuse = TypeChecker._error

    def all_but_the_refusal(self: TypeChecker, *args: Any, **kw: Any) -> None:
        if kw.get("error_code") != "E194":
            refuse(self, *args, **kw)

    monkeypatch.setattr(TypeChecker, "_error", all_but_the_refusal)
    source = _down(*clauses)
    checked = pipeline.check(source)
    typed = build(checked.program, checked.resolved or [], checked.artifacts)
    result = verify(typed, source)
    records = [o for o in result.obligations if o.kind == "decreases"]
    assert [(o.expr_text, o.status, o.line) for o in records] == [
        (clauses[0], status, 4)]
    compiled = codegen_compile(typed, source=source)
    assert compiled.ok, compiled.diagnostics
    if value is None:
        with pytest.raises(WasmTrapError, match="failed to decrease"):
            execute(compiled, fn_name="down", args=[3])
    else:
        assert execute(compiled, fn_name="down", args=[3]).value == value


def test_a_call_across_a_cycle_compares_the_callees_own_measure() -> None:
    """`g` calls `f` with its own argument, so only their two measures show
    that hop decreasing: `f`'s is below `g`'s, and `g`'s is not below
    itself."""
    def member(head: str, measure: str, body: str) -> str:
        return (f"{head}(@Int -> @Int)\n  requires(@Int.0 >= 0)\n"
                f"  requires(@Int.0 < 1000)\n  ensures(true)\n"
                f"  decreases({measure})\n  effects(pure)\n{{\n"
                f"  {body}\n}}\n")

    source = (
        member("public fn f", "2 * @Int.0",
               "if @Int.0 == 0 then { 0 } else { g(@Int.0 - 1) }")
        + "\n" + member("private fn g", "2 * @Int.0 + 1", "f(@Int.0)"))
    assert [(o.fn_name, o.status) for o in pipeline.verify(source).obligations
            if o.kind == "decreases"] == [
        ("f", "verified"), ("g", "verified")]


def test_the_tester_names_a_proved_measure_no_check_stands_for() -> None:
    """A function that declares `Exn` has no termination guard, so `vera test
    --distrust` says that no trial tests its proved measure."""
    source = _down("@Int.0").replace("== 0", "<= 0").replace(
        "requires(@Int.0 >= 0)", "requires(true)").replace(
        "ensures(true)", "ensures(@Int.result == 0)").replace(
        "effects(pure)", "effects(<Exn<Int>>)")
    result = pipeline.contract_test(source, distrust=True, trials=2).result
    assert result is not None
    (down,) = result.functions
    assert (down.category, down.unchecked) == (
        "tested", ["decreases(@Int.0)"])


#: Every place in `vera/` that uses `ast.Decreases` outside an annotation or an
#: import: how many times, and why it chooses no function's measure.
ALLOWED = {
    ("vera/ast.py", "FnDecl.decreases"): (1, "the accessor"),
    ("vera/transform.py", "VeraTransformer.decreases_clause"): (
        1, "builds the clause from its parse"),
    ("vera/checker/core.py", "TypeChecker._check_contract"): (
        1, "checks each clause, and refuses one that is not the accessor's"),
    ("vera/codegen/core.py", "CodeGenerator._rewrite_ops_in_contracts"): (
        1, "rewrites each clause it is given, in its place"),
    ("vera/formatter.py", "Formatter._emit_contract"): (
        1, "prints each clause it is given, before any check"),
    ("vera/obligations/core.py", "expr_text_for"): (
        1, "renders the one clause it is given"),
}


def _uses(tree: pyast.Module) -> list[str]:
    """The enclosing definition of each use of the name `Decreases`."""
    found: list[str] = []

    def visit(node: pyast.AST, where: tuple[str, ...]) -> None:
        if isinstance(node, (pyast.ClassDef, pyast.FunctionDef,
                             pyast.AsyncFunctionDef)):
            where = (*where, node.name)
        name = (node.id if isinstance(node, pyast.Name)
                else node.attr if isinstance(node, pyast.Attribute) else None)
        if name == "Decreases":
            found.append(".".join(where))
        for field, value in pyast.iter_fields(node):
            if field in ("annotation", "returns"):
                continue
            for child in value if isinstance(value, list) else [value]:
                if isinstance(child, pyast.AST):
                    visit(child, where)

    visit(tree, ())
    return found


def test_no_other_code_selects_a_decreases_clause() -> None:
    found = Counter(
        (path.relative_to(ROOT).as_posix(), where)
        for path in (ROOT / "vera").rglob("*.py")
        for where in _uses(pyast.parse(path.read_text(encoding="utf-8")))
    )
    assert found == {place: uses for place, (uses, _) in ALLOWED.items()}
