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
  top-level functions), the measure (proved; left to run time and decreasing;
  left to run time and stuck) and the declaration (plain; generic and
  instantiated by a call; generic and never instantiated).  Two or three
  clauses are refused at each surplus clause, whatever the declaration.  One is
  accepted: its obligation has the expected status, the reconciliation join
  finds a check for every claim, and the run returns or traps as the measure
  says.  None is the missing measure, E137.
* **The readers** are held to the accessor over the two reported programs,
  plain and generic, with the checker's refusal set aside: one record, one row,
  and a guard built from the first clause.
* **Two scans** read `vera/` itself.  One fails on any use of `ast.Decreases`
  outside a named list of places, none of which chooses a function's measure.
  The other fails on code that acts on a clause because it is no other kind
  (an `else` after `Requires` and `Ensures`), which reads a measure and never
  names it.
"""

from __future__ import annotations

import ast as pyast
import itertools
import textwrap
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
from vera.typed import TypedProgram, build
from vera.verifier import ContractVerifier, verify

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

#: How the members of the recursion are declared.  An "instance" is a generic
#: that `go` calls at `Bool`, and a "template" one that nothing calls.
DECLARED = ("plain", "instance", "template")

#: Each shape under each declaration.  Every member of a generic shape is a
#: `forall<T>` of its own but the helper of "where_inner", which is written
#: over its parent's `@T`; a plain helper has no such second form.
DECLARED_SHAPES = [
    (declared, shape)
    for declared in DECLARED
    for shape in (*SHAPES, "where_inner")
    if declared != "plain" or shape != "where_inner"
]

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


#: What instantiates a generic `f`: the one caller outside its recursion.
_GO = """
public fn go(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  f(@Int.0, true)
}
"""


def _fn(head: str, contracts: list[str], callee: str, argument: str,
        generic: bool) -> str:
    lines = "".join(f"  {c}\n" for c in contracts)
    params, passed = ("@Int, @T", ", @T.0") if generic else ("@Int", "")
    return (f"{head}({params} -> @Int)\n{lines}  effects(pure)\n{{\n"
            f"  if @Int.0 <= 0 then {{ 0 }} "
            f"else {{ {callee}({argument}{passed}) }}\n"
            "}\n")


def _held_first(shape: str) -> bool:
    """Whether `f`, and not `g`, is the member that carries the clauses."""
    return shape in ("self", "where_parent", "top_first")


def _program(shape: str, clauses: list[str], position: str,
             argument: str, declared: str = "plain") -> str:
    """The recursion *shape*, whose named member carries *clauses* and whose
    other member, where it has one, carries the one clause `@Int.0`."""
    held = _contracts([f"decreases({c})" for c in clauses], position)
    plain = _contracts(["decreases(@Int.0)"], "after")
    generic = declared != "plain"
    forall = "forall<T> " if generic else ""
    parent = f"private {forall}fn f" if generic else "public fn f"
    end = _GO if declared == "instance" else ""

    def fn(head: str, contracts: list[str], callee: str) -> str:
        return _fn(head, contracts, callee, argument, generic)

    if shape == "self":
        return _STEP + fn(parent, held, "f") + end
    first, second = (held, plain) if _held_first(shape) else (plain, held)
    if shape.startswith("top"):
        return (_STEP + fn(parent, first, "g") + "\n"
                + fn(f"private {forall}fn g", second, "f") + end)
    inner = "fn g" if shape == "where_inner" else f"{forall}fn g"
    helper = "".join(f"  {line}\n" for line in
                     fn(inner, second, "f").splitlines())
    return (_STEP + fn(parent, first, "g")
            + "where {\n" + helper + "}\n" + end)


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
    (count, position, declared, shape, measure, lead)
    for count, position, (declared, shape), measure, lead in itertools.product(
        (2, 3), POSITIONS, DECLARED_SHAPES, MEASURES, ("first", "last"))
    if measure != "proved" or lead == "first"
]

#: One clause.  A single clause cannot be split.
ACCEPTED = [
    (position, declared, shape, measure)
    for position, (declared, shape), measure in itertools.product(
        POSITIONS, DECLARED_SHAPES, MEASURES)
    if position != "split"
]


@pytest.mark.parametrize(
    ("count", "position", "declared", "shape", "measure", "lead"), REFUSED)
def test_a_second_clause_is_refused_where_it_stands(
    count: int, position: str, declared: str, shape: str, measure: str,
    lead: str,
) -> None:
    clauses = [_SURPLUS] * (count - 1)
    clauses.insert(0 if lead == "first" else count - 1, _CLAUSE[measure])
    source = _program(shape, clauses, position, _ARGUMENT[measure], declared)
    assert _errors_of(source) == [
        ("E194", line, column)
        for line, column in _surplus_sites(source, count)]


def _errors_of(source: str) -> list[tuple[str, int, int]]:
    return [(d.error_code, d.location.line, d.location.column)
            for d in pipeline.check(source).errors]


def _proof_reads_the_cycle(declared: str, shape: str, first: bool) -> bool:
    """Whether the verifier compares every call on the cycle of `f` (*first*)
    or of `g`, which a proof of its measure needs (spec §5.6.2).

    A plain function's cycle is the call graph's.  A generic is proved an
    instance at a time, over a copy of its declaration with its `where`
    block, so the copy has to hold the whole cycle
    (`ContractVerifier._decreases_group`).  One through another top-level
    generic leaves the copy, and so does the cycle of a helper that is a
    generic of its own, whose copy has no parent.  Each is left to run time."""
    if declared == "plain" or shape in ("self", "where_inner"):
        return True
    return first and shape.startswith("where")


def _expected_records(
    declared: str, shape: str, measure: str, clause_lines: list[int],
) -> dict[int, tuple[str, str]]:
    """The status and code the one clause of each member has, by its line.

    A generic that nothing instantiates has no concrete type to be verified
    at: its own clause is Tier 3 (E520, spec §6.8), and its helpers, verified
    with an instance of it, have no record."""
    members = [True] if shape == "self" else [True, False]
    left = ("tier3", "E520" if declared == "template" else "E525")
    expected: dict[int, tuple[str, str]] = {}
    for first, line in zip(members, clause_lines, strict=True):
        if declared == "template":
            if first or shape.startswith("top"):
                expected[line] = left
        elif measure == "proved" and _proof_reads_the_cycle(
                declared, shape, first):
            expected[line] = ("verified", "")
        elif (measure == "stuck" and first is not _held_first(shape)
                and _proof_reads_the_cycle(declared, shape, first)):
            # Its own measure is `@Int.0`, positive where it calls, and the
            # callee's is the constant 0, so this member's calls do decrease.
            expected[line] = ("verified", "")
        else:
            expected[line] = left
    return expected


@pytest.mark.parametrize(
    ("position", "declared", "shape", "measure"), ACCEPTED)
def test_one_clause_has_its_check_and_runs_as_it_says(
    position: str, declared: str, shape: str, measure: str,
) -> None:
    source = _program(
        shape, [_CLAUSE[measure]], position, _ARGUMENT[measure], declared)
    verified = pipeline.verify(source, reconcile=True)
    assert verified.ok, verified.errors
    assert not {"E541", "W004"} & {
        d.error_code for d in verified.diagnostics}
    lines = [number for number, line in enumerate(source.splitlines(), 1)
             if "decreases(" in line]
    records = [o for o in verified.obligations if o.kind == "decreases"]
    assert len(records) == len({o.line for o in records})
    assert {o.line: (o.status, o.error_code) for o in records} == (
        _expected_records(declared, shape, measure, lines))

    if declared == "template":
        return  # nothing instantiates it, so the module holds no code to run
    ran = pipeline.run(
        source, fn="f" if declared == "plain" else "go", args=[5])
    if measure == "stuck":
        assert isinstance(ran.trap, WasmTrapError), ran
        assert "failed to decrease" in str(ran.trap)
    else:
        assert ran.value == 0


def test_no_clause_is_the_missing_measure() -> None:
    """Every shape under every declaration: the member with no clause, and
    that member alone."""
    found = {
        (declared, shape): [code for code, _, _ in _errors_of(_program(
            shape, [], "after", "@Int.0 - 1", declared))]
        for declared, shape in DECLARED_SHAPES
    }
    assert found == dict.fromkeys(DECLARED_SHAPES, ["E137"])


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


def test_repro_2156_a_generic_has_one_clause_too() -> None:
    """The refusal is the declaration's: a `forall<T>` is held to it whether
    a call instantiates it or nothing does, and so is a generic helper."""
    for declared, shape in DECLARED_SHAPES:
        for clauses in (["@Int.0", "0"], ["0", "@Int.0"]):
            source = _program(shape, clauses, "after", "@Int.0 - 1", declared)
            ((line, column),) = _surplus_sites(source, 2)
            assert _errors_of(source) == [("E194", line, column)], (
                declared, shape, clauses)


def test_repro_2156_two_identical_clauses_are_two_clauses() -> None:
    """The surplus clause is the one that is not the accessor's node: the two
    are equal, and only their places tell them apart."""
    assert _errors_of(_down("@Int.0", "@Int.0")) == [("E194", 5, 3)]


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


def _set_the_refusal_aside(monkeypatch: pytest.MonkeyPatch) -> None:
    """A program of two clauses is the one program that can tell a reader of
    another clause from a reader of the accessor's, and the checker refuses
    it, so here the check reports every error but E194."""
    refuse = TypeChecker._error

    def all_but_the_refusal(self: TypeChecker, *args: Any, **kw: Any) -> None:
        if kw.get("error_code") != "E194":
            refuse(self, *args, **kw)

    monkeypatch.setattr(TypeChecker, "_error", all_but_the_refusal)


def _typed(source: str) -> TypedProgram:
    checked = pipeline.check(source)
    return build(checked.program, checked.resolved or [], checked.artifacts)


def test_repro_2156_every_phase_reads_the_accessors_clause(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The record, the row and the guard are each the first clause's, of a
    plain function and of a generic's instance."""
    _set_the_refusal_aside(monkeypatch)
    for source, fn, line in (
        (_down("@Int.0", "0"), "down", 4),
        (_program("self", ["@Int.0", "0"], "after", "@Int.0 - 1", "instance"),
         "go", 12),
    ):
        swapped = source.replace(
            "decreases(@Int.0)\n  decreases(0)",
            "decreases(0)\n  decreases(@Int.0)")
        assert swapped != source
        for text, clause, status in ((source, "@Int.0", "verified"),
                                     (swapped, "0", "tier3")):
            typed = _typed(text)
            records = [o for o in verify(typed, text).obligations
                       if o.kind == "decreases"]
            assert [(o.expr_text, o.status, o.line) for o in records] == [
                (clause, status, line)]
            compiled = codegen_compile(typed, source=text)
            assert compiled.ok, compiled.diagnostics
            if status == "tier3":
                with pytest.raises(WasmTrapError, match="failed to decrease"):
                    execute(compiled, fn_name=fn, args=[3])
            else:
                assert execute(compiled, fn_name=fn, args=[3]).value == 0


def test_repro_2156_the_measures_operations_are_the_accessors_clauses(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The verifier proves the operations of the clause the guard evaluates,
    from the precondition, and none of a surplus one's.  The guard evaluates
    it at entry, and a tail call at its own site too, so a call that is not a
    tail call shows the entry's reading alone."""
    _set_the_refusal_aside(monkeypatch)
    operation = "100 / (@Int.0 + 1)"
    for clauses, expected in (((operation, "@Int.0"), [(4, "verified")]),
                              (("@Int.0", operation), [])):
        for call in ("down(@Int.0 - 1)", "0 + down(@Int.0 - 1)"):
            source = _down(*clauses).replace("down(@Int.0 - 1)", call)
            assert [(o.line, o.status)
                    for o in verify(_typed(source), source).obligations
                    if o.kind == "div_zero"] == expected, call


def test_repro_2156_a_template_reads_the_accessors_clause(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A generic that nothing instantiates is not verified, and its clauses
    are recorded by a step of their own, which took each `decreases`: one
    record and one E520, in the order the contract is written."""
    _set_the_refusal_aside(monkeypatch)
    source = _program(
        "self", ["@Int.0", "0"], "between", "@Int.0 - 1", "template")
    result = verify(_typed(source), source)
    assert [(o.kind, o.expr_text, o.status, o.line)
            for o in result.obligations
            if o.fn_name == "f" and o.kind != "int_overflow"] == [
        ("requires", "true", "verified", 10),
        ("decreases", "@Int.0", "tier3", 11),
        ("ensures", "true", "verified", 13)]
    assert [(d.error_code, d.location.line) for d in result.diagnostics] == [
        ("E520", 11)]


def test_a_contract_of_an_unknown_kind_has_no_obligation_kind() -> None:
    """Each clause a function can carry is named, and a kind the AST grew and
    this reading did not is an error, not a termination measure."""
    clause = _parsed_down("@Int.0").contracts
    assert [ContractVerifier._contract_kind(c) for c in clause] == [
        "requires", "ensures", "decreases"]
    with pytest.raises(TypeError, match="Invariant"):
        ContractVerifier._contract_kind(
            ast.Invariant(expr=ast.BoolLit(value=True)))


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
    ("vera/verifier.py", "ContractVerifier._contract_kind"): (
        1, "names the kind of the one clause it is given"),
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


def _sources() -> list[tuple[str, pyast.Module]]:
    return [(path.relative_to(ROOT).as_posix(),
             pyast.parse(path.read_text(encoding="utf-8")))
            for path in sorted((ROOT / "vera").rglob("*.py"))]


def test_no_other_code_selects_a_decreases_clause() -> None:
    found = Counter(
        (path, where) for path, tree in _sources() for where in _uses(tree))
    assert found == {place: uses for place, (uses, _) in ALLOWED.items()}


# =====================================================================
# A measure reached by ruling the other kinds out
# =====================================================================

#: Every kind of clause the AST has.
KINDS = frozenset(ast.Contract.__subclasses__())

#: A function's definition, and a loop over an iterable, in both spellings.
_DEFINITIONS = (pyast.FunctionDef, pyast.AsyncFunctionDef)
_FOR = (pyast.For, pyast.AsyncFor)

#: Python 3.11 has no `type` statement.
_TYPE_ALIAS = getattr(pyast, "TypeAlias", pyast.Pass)

#: By the text of the expression tested, the kinds a test has ruled out.  A
#: clause known to be the accessor's has them all: no test for another kind
#: chose it, and where a path that ruled some out joins, those are left.
Ruled = dict[str, frozenset[type]]


class _IfSuppressed(Ruled):
    """What is ruled out on a path that goes on only if a `with` suppressed
    what the path raised.  It says nothing where a surer path joins it."""


def _kinds_of(node: pyast.expr) -> frozenset[type] | None:
    """The kinds an `isinstance` test's class, or an annotation, covers; None
    where it names a class that is not the AST's."""
    if isinstance(node, pyast.Tuple):
        parts = node.elts
    elif isinstance(node, pyast.BinOp):
        parts = [node.left, node.right]
    else:
        name = (node.id if isinstance(node, pyast.Name)
                else node.attr if isinstance(node, pyast.Attribute) else "")
        cls = getattr(ast, name, None)
        return (frozenset(k for k in KINDS if issubclass(k, cls))
                if isinstance(cls, type) else None)
    covered = [_kinds_of(part) for part in parts]
    return (None if None in covered
            else frozenset().union(*(c for c in covered if c is not None)))


def _tells_kinds_apart(pattern: pyast.AST) -> bool:
    """Whether a class or a value pattern names some kinds of clause and not
    the others.  A base of them all (`ast.Node`) tells none apart, and nor
    does a class that is no kind of clause."""
    named = (pattern.cls if isinstance(pattern, pyast.MatchClass)
             else pattern.value if isinstance(pattern, pyast.MatchValue)
             else None)
    return named is not None and _kinds_of(named) not in (
        None, frozenset(), KINDS)


def _always_matches(pattern: pyast.pattern) -> bool:
    if isinstance(pattern, pyast.MatchAs):
        return pattern.pattern is None or _always_matches(pattern.pattern)
    return (isinstance(pattern, pyast.MatchOr)
            and any(map(_always_matches, pattern.patterns)))


def _bound(pattern: pyast.pattern) -> set[str | None]:
    """The names *pattern* gives a value."""
    return {part.rest if isinstance(part, pyast.MatchMapping) else part.name
            for part in pyast.walk(pattern)
            if isinstance(part, (pyast.MatchAs, pyast.MatchStar,
                                 pyast.MatchMapping))}


def _measures(definition: pyast.FunctionDef | pyast.AsyncFunctionDef,
              ) -> set[str]:
    """The names that hold the accessor's clause wherever *definition* reads
    them: it binds each from the accessor, and nothing else in it binds one.
    A name with any other binding is none of them, whatever the order, and
    whichever scope inside the definition the binding is in."""
    chosen: set[str] = set()
    declared: set[pyast.AST] = set()

    def visit(node: pyast.AST, own: bool) -> None:
        if isinstance(node, (pyast.Assign, pyast.AnnAssign, pyast.NamedExpr)):
            targets = (node.targets if isinstance(node, pyast.Assign)
                       else [node.target])
            names = [t for t in targets if isinstance(t, pyast.Name)]
            if node.value is None:
                declared.update(names)  # `measure: T` binds nothing
            elif own and _is_accessor(node.value):
                declared.update(names)
                chosen.update(name.id for name in names)
        own = own and not isinstance(node, (*_DEFINITIONS, pyast.ClassDef))
        for child in pyast.iter_child_nodes(node):
            visit(child, own)

    for part in definition.body:
        visit(part, True)
    others: set[str | None] = set()
    for part in (definition.args, *definition.body):
        for node in pyast.walk(part):
            if isinstance(node, pyast.Name):
                if (not isinstance(node.ctx, pyast.Load)
                        and node not in declared):
                    others.add(node.id)
            elif isinstance(node, pyast.arg):
                others.add(node.arg)
            elif isinstance(node, pyast.alias):
                others.add((node.asname or node.name).split(".")[0])
            elif isinstance(node, (pyast.Global, pyast.Nonlocal)):
                others.update(node.names)
            elif isinstance(node, (*_DEFINITIONS, pyast.ClassDef,
                                   pyast.ExceptHandler)):
                others.add(node.name)
            elif isinstance(node, pyast.pattern):
                others |= _bound(node)
    return chosen - others


def _is_accessor(node: pyast.expr) -> bool:
    return isinstance(node, pyast.Attribute) and node.attr == "decreases"


def _either(paths: list[Ruled | None]) -> Ruled | None:
    """What is ruled out where any of *paths* may have been taken."""
    taken = [p for p in paths if p is not None]
    if not taken:
        return None
    surer = [p for p in taken if not isinstance(p, _IfSuppressed)]
    if not surer:
        return _IfSuppressed(_shared(taken))
    return _shared(surer)


def _shared(taken: list[Ruled]) -> Ruled:
    """What every one of *taken* rules out."""
    shared = {name: frozenset.intersection(*(p[name] for p in taken))
              for name in taken[0] if all(name in p for p in taken)}
    return {name: kinds for name, kinds in shared.items() if kinds}


class _Eliminations:
    """The lines of one definition that act on a clause which can be a
    `decreases` only because a test has ruled another kind out.

    A test that names `Decreases` is :func:`_uses`'s to find, and a clause
    known to be the accessor's by identity (`c is fn.decreases`) is chosen by
    the accessor.  A path that only leaves (`continue`, `raise`, a `return` of
    nothing, `None` or `False`) says nothing of the clause it was given."""

    def __init__(
        self, definition: pyast.FunctionDef | pyast.AsyncFunctionDef,
    ) -> None:
        self.lines: list[int] = []
        self._measures = _measures(definition)
        #: The statement each path so far left by, and what was ruled out
        #: there: a `finally` around it still runs.
        self._exits: list[tuple[pyast.stmt, Ruled]] = []
        start: Ruled = {}
        spec = definition.args
        for arg in (*spec.posonlyargs, *spec.args, *spec.kwonlyargs):
            covered = _kinds_of(arg.annotation) if arg.annotation else None
            if covered and ast.Decreases not in covered:
                start[arg.arg] = KINDS - covered
        self._block(definition.body, start)

    def _acts(self, node: pyast.AST, ruled: Ruled) -> None:
        if any(ast.Decreases not in kinds for kinds in ruled.values()):
            self.lines.append(node.lineno)

    # -- tests ----------------------------------------------------------

    def _test(self, node: pyast.expr, ruled: Ruled) -> tuple[Ruled, Ruled]:
        """What is ruled out where *node* holds, and where it does not."""
        if isinstance(node, pyast.UnaryOp) and isinstance(node.op, pyast.Not):
            holds, fails = self._test(node.operand, ruled)
            return fails, holds
        if isinstance(node, pyast.BoolOp):
            conjoined = isinstance(node.op, pyast.And)
            left: list[Ruled | None] = []
            for operand in node.values:
                holds, fails = self._test(operand, ruled)
                ruled, stops = (holds, fails) if conjoined else (fails, holds)
                left.append(stops)
            out = _either(left) or {}
            return (ruled, out) if conjoined else (out, ruled)
        self._value(node, ruled)
        if (isinstance(node, pyast.Call) and len(node.args) == 2
                and pyast.unparse(node.func) == "isinstance"):
            covered = _kinds_of(node.args[1])
            if covered is None:
                return ruled, ruled
            name = pyast.unparse(node.args[0])
            was = ruled.get(name, frozenset())
            holds = dict(ruled)
            if covered != KINDS:
                holds.pop(name, None)
                if ast.Decreases not in covered:
                    holds[name] = KINDS - covered
            fails = {**ruled, name: was | covered} if covered else ruled
            return holds, fails
        if (isinstance(node, pyast.Compare) and len(node.ops) == 1
                and isinstance(node.ops[0], (pyast.Is, pyast.IsNot))
                and (_is_accessor(node.comparators[0])
                     or pyast.unparse(node.comparators[0]) in self._measures)):
            chosen = {**ruled, pyast.unparse(node.left): KINDS}
            return ((chosen, ruled) if isinstance(node.ops[0], pyast.Is)
                    else (ruled, chosen))
        return ruled, ruled

    # -- expressions ----------------------------------------------------

    def _arm(self, node: pyast.expr, ruled: Ruled) -> None:
        if not (isinstance(node, pyast.Constant)
                and (node.value is None or node.value is False)):
            self._acts(node, ruled)
        self._value(node, ruled)

    def _value(self, node: pyast.AST, ruled: Ruled) -> None:
        """The conditional expressions and the filtered comprehensions of
        *node*, each of which acts on what its test lets through."""
        if isinstance(node, pyast.IfExp):
            holds, fails = self._test(node.test, ruled)
            self._arm(node.body, {} if holds == ruled else holds)
            self._arm(node.orelse, {} if fails == ruled else fails)
            return
        if isinstance(node, (pyast.ListComp, pyast.SetComp, pyast.DictComp,
                             pyast.GeneratorExp)):
            inside = ruled
            for loop in node.generators:
                self._value(loop.iter, inside)
                inside = self._without(inside, loop.target)
                for test in loop.ifs:
                    inside, _ = self._test(test, inside)
            if inside != ruled:
                self._acts(node, inside)
            return
        for child in pyast.iter_child_nodes(node):
            self._value(child, ruled)

    @staticmethod
    def _forget(ruled: Ruled, names: set[str | None]) -> Ruled:
        """*ruled* once each of *names* holds another value."""
        return {name: kinds for name, kinds in ruled.items()
                if name.split(".")[0] not in names}

    def _without(self, ruled: Ruled, *targets: pyast.expr) -> Ruled:
        """*ruled* once each of *targets* holds another value."""
        return self._forget(ruled, {
            n.id for target in targets for n in pyast.walk(target)
            if isinstance(n, pyast.Name)})

    # -- statements -----------------------------------------------------

    def _block(self, body: list[pyast.stmt], ruled: Ruled | None,
               ) -> Ruled | None:
        """What is ruled out after *body*, or None where it always leaves."""
        unsure = False
        for node in body:
            if ruled is None:
                return None
            unsure = unsure or isinstance(ruled, _IfSuppressed)
            ruled = self._statement(node, ruled)
        return (_IfSuppressed(ruled) if unsure and ruled is not None
                else ruled)

    def _statement(self, node: pyast.stmt, ruled: Ruled) -> Ruled | None:
        if isinstance(node, pyast.If):
            holds, fails = self._test(node.test, ruled)
            return _either([self._block(node.body, holds),
                            self._block(node.orelse, fails)])
        if isinstance(node, (*_FOR, pyast.While)):
            if isinstance(node, _FOR):
                self._value(node.iter, ruled)
                inside = self._without(ruled, node.target)
            else:
                inside, _ = self._test(node.test, ruled)
            before = len(self._exits)
            after = self._block(node.body, inside)
            self._exits[before:] = [  # a jump goes no further than its loop
                (leaves, at) for leaves, at in self._exits[before:]
                if not isinstance(leaves, (pyast.Continue, pyast.Break))]
            return self._block(node.orelse, _either([ruled, after]))
        if isinstance(node, (pyast.With, pyast.AsyncWith)):
            for item in node.items:
                self._value(item.context_expr, ruled)
            before = len(self._exits)
            after = self._block(node.body, ruled)
            if after is not None:
                return after
            # Any `with` may suppress what its body raises.  One that says so
            # may be given an exception by any statement of its body.
            raised: list[Ruled | None] = [
                at for leaves, at in self._exits[before:]
                if isinstance(leaves, pyast.Raise)]
            if any(isinstance(item.context_expr, pyast.Call)
                   and pyast.unparse(item.context_expr.func).split(".")[-1]
                   == "suppress" for item in node.items):
                raised.append(ruled)
            shared = _either(raised)
            return None if shared is None else _IfSuppressed(shared)
        if isinstance(node, pyast.Match):
            self._value(node.subject, ruled)
            bodies: list[Ruled | None] = []
            for case in node.cases:
                assert not any(
                    map(_tells_kinds_apart, pyast.walk(case.pattern))), (
                    "a `match` over clause kinds needs a reading: add one to "
                    "_Eliminations._statement")
                holds = self._forget(ruled, _bound(case.pattern))
                fails = None
                if case.guard is not None:
                    holds, fails = self._test(case.guard, holds)
                bodies.append(self._block(case.body, holds))
                if not _always_matches(case.pattern):
                    fails = _either([fails, ruled])
                if fails is None:
                    return _either(bodies)  # Python allows no case after it
                ruled = fails
            return _either([*bodies, ruled])
        if isinstance(node, (pyast.Try, pyast.TryStar)):
            before = len(self._exits)
            tried = self._block([*node.body, *node.orelse], ruled)
            ends = [tried, *(self._block(h.body, ruled)
                             for h in node.handlers)]
            after = _either(ends)
            if after is not None:
                return self._block(node.finalbody, after)
            # Every path has left, and each runs the `finally` on its way.
            self._block(node.finalbody,
                        _either([at for _, at in self._exits[before:]]))
            return None
        if isinstance(node, pyast.Assert):
            holds, _ = self._test(node.test, ruled)
            return holds
        if isinstance(node, (*_DEFINITIONS, pyast.ClassDef)):
            return ruled  # a scope of its own, read as one
        if isinstance(node, (pyast.Raise, pyast.Continue, pyast.Break)):
            self._exits.append((node, ruled))
            return None
        if isinstance(node, (pyast.Pass, pyast.Import, pyast.ImportFrom,
                             pyast.Global, pyast.Nonlocal, _TYPE_ALIAS)):
            return ruled
        if isinstance(node, pyast.Return):
            if node.value is not None:
                self._arm(node.value, ruled)
            self._exits.append((node, ruled))
            return None
        assert isinstance(node, (pyast.Expr, pyast.Assign, pyast.AnnAssign,
                                 pyast.AugAssign, pyast.Delete)), (
            f"the scan has no reading of a {type(node).__name__} statement: "
            "add one to _Eliminations._statement")
        if not (isinstance(node, pyast.Expr)
                and isinstance(node.value, pyast.Constant)):
            self._acts(node, ruled)
        self._value(node, ruled)
        targets = (node.targets if isinstance(node, pyast.Assign)
                   else [node.target] if isinstance(node, pyast.AnnAssign)
                   else [])
        return self._without(ruled, *targets)


def _eliminations(tree: pyast.Module) -> list[tuple[str, int]]:
    """Each definition in *tree* that acts on a measure it never names, with
    the first line that does."""
    return [(node.name, lines[0]) for node in pyast.walk(tree)
            if isinstance(node, _DEFINITIONS)
            and (lines := _Eliminations(node).lines)]


def test_no_code_reaches_a_measure_by_ruling_the_other_kinds_out() -> None:
    """`ContractVerifier._contract_kind` called what was neither a `requires`
    nor an `ensures` a `decreases`, so the step that recorded an
    uninstantiated generic's clauses read each measure and no scan for the
    name `Decreases` could see it."""
    assert [(path, *found) for path, tree in _sources()
            for found in _eliminations(tree)] == []


#: Code that acts on what is left once the other kinds are ruled out.
_REACHES = {
    "the fall-through the verifier had": """
        def kind(contract: ast.Contract) -> str:
            if isinstance(contract, ast.Requires):
                return "requires"
            if isinstance(contract, ast.Ensures):
                return "ensures"
            return "decreases"
        """,
    "an else": """
        def read(decl):
            for c in decl.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    predicates.append(c)
                else:
                    measures.append(c)
        """,
    "a name given to the rest": """
        def message(c):
            if isinstance(c, ast.Requires):
                clause = "requires"
            elif isinstance(c, ast.Ensures):
                clause = "ensures"
            else:
                clause = "decreases"
            return f"{clause} failed"
        """,
    "a negated test": """
        def read(decl):
            for c in decl.contracts:
                if not isinstance(c, ast.Requires | ast.Ensures):
                    return c
        """,
    "what follows a skip": """
        def read(decl):
            for c in decl.contracts:
                if isinstance(c, ast.Requires) or isinstance(c, ast.Ensures):
                    continue
                record(c)
        """,
    "a filtered comprehension": """
        def read(decl):
            return [c for c in decl.contracts
                    if not isinstance(c, (Requires, Ensures))]
        """,
    "a conditional expression": """
        def kind(c):
            return "clause" if isinstance(c, ast.Requires) else "measure"
        """,
    "a match in an else": """
        def read(decl):
            for c in decl.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    predicates.append(c)
                else:
                    match c.expr:
                        case ast.BoolLit():
                            measures.append(c)
        """,
    "a guard": """
        def read(decl):
            for c in decl.contracts:
                match c.expr:
                    case ast.BoolLit() if not isinstance(
                            c, (ast.Requires, ast.Ensures)):
                        measures.append(c)
        """,
    "the case after a guard": """
        def read(decl):
            for c in decl.contracts:
                match c:
                    case _ if isinstance(c, (ast.Requires, ast.Ensures)):
                        predicates.append(c)
                    case _:
                        measures.append(c)
        """,
    "what a match that always leaves lets past": """
        def read(decl):
            for c in decl.contracts:
                if isinstance(c, ast.Requires):
                    match c.expr:
                        case ast.BoolLit():
                            continue
                        case (None | _) as other:
                            continue
                record(c)
        """,
    "a name given another clause": """
        def read(d):
            measure = d.decreases
            measure = d.contracts[-1]
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                if c is measure:
                    record(c)
        """,
    "a name another clause may be left in": """
        def read(d):
            measure = d.decreases
            if d.contracts:
                measure = d.contracts[-1]
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                if c is measure:
                    record(c)
        """,
    "a name given another clause in the loop": """
        def read(d):
            measure = d.decreases
            for c in d.contracts:
                measure = c
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                if c is measure:
                    record(c)
        """,
    "a name a loop rebinds": """
        def read(d):
            measure = d.decreases
            for measure in d.contracts:
                pass
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                if c is measure:
                    record(c)
        """,
    "a name a with rebinds": """
        def read(d):
            measure = d.decreases
            with last(d) as measure:
                pass
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                if c is measure:
                    record(c)
        """,
    "a name a walrus rebinds": """
        def read(d):
            measure = d.decreases
            use(measure := d.contracts[-1])
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                if c is measure:
                    record(c)
        """,
    "a name added to": """
        def read(d):
            measure = d.decreases
            measure += d.contracts[-1]
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                if c is measure:
                    record(c)
        """,
    "a name deleted": """
        def read(d):
            measure = d.decreases
            del measure
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                if c is measure:
                    record(c)
        """,
    "a name a match captures": """
        def read(d):
            measure = d.decreases
            match d.contracts:
                case [*_, measure]:
                    pass
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                if c is measure:
                    record(c)
        """,
    "a name a handler rebinds": """
        def read(d):
            measure = d.decreases
            try:
                pass
            except E as measure:
                pass
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                if c is measure:
                    record(c)
        """,
    "a name an import rebinds": """
        def read(d):
            measure = d.decreases
            import measure.last
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                if c is measure:
                    record(c)
        """,
    "a name a definition rebinds": """
        def read(d):
            measure = d.decreases
            def measure(): pass
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                if c is measure:
                    record(c)
        """,
    "a name a nested function rebinds": """
        def read(d):
            measure = d.decreases
            def last():
                nonlocal measure
                measure = d.contracts[-1]
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                if c is measure:
                    record(c)
        """,
    "a name another function may rebind": """
        def read(d):
            global measure
            measure = d.decreases
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                if c is measure:
                    record(c)
        """,
    "a parameter the accessor may not reach": """
        def read(d, measure):
            if d.recursive:
                measure = d.decreases
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                if c is measure:
                    record(c)
        """,
    "a name only a nested function gives the accessor": """
        def read(d):
            def inner():
                measure = d.decreases
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                if c is measure:
                    record(c)
        """,
    "an attribute given the accessor": """
        def read(d):
            self.measure = d.decreases
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                if c is self.measure:
                    record(c)
        """,
    "a finally after a return": """
        def read(d):
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                try:
                    return None
                finally:
                    record(c)
        """,
    "a finally after a continue": """
        def read(d):
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                try:
                    continue
                finally:
                    record(c)
        """,
    "a finally after a break": """
        def read(d):
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                try:
                    break
                finally:
                    record(c)
        """,
    "a finally after a raise": """
        def read(d):
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                try:
                    raise E
                finally:
                    record(c)
        """,
    "a finally after an else and a handler that leave": """
        def read(d):
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                try:
                    pass
                except E:
                    raise
                else:
                    return None
                finally:
                    record(c)
        """,
    "a finally around another": """
        def read(d):
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                try:
                    try:
                        return None
                    finally:
                        pass
                finally:
                    record(c)
        """,
    "a finally after a loop's own break": """
        def read(d):
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                try:
                    while d.name:
                        match d:
                            case c:
                                break
                    return None
                finally:
                    record(c)
        """,
    "what follows a suppressed return": """
        def read(d):
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                with contextlib.suppress(E):
                    return None
                record(c)
        """,
    "what follows an identity test": """
        def read(d):
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                if c is d.decreases:
                    pass
                record(c)
        """,
    "what follows an identity test in an elif": """
        def read(d):
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                if d.name:
                    pass
                elif c is d.decreases:
                    pass
                record(c)
        """,
    "what follows an identity test in a loop": """
        def read(d):
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                while d.name:
                    if c is d.decreases:
                        pass
                    record(c)
        """,
    "what an identity test or another lets through": """
        def read(d):
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                if c is d.decreases or d.name:
                    record(c)
        """,
    "what follows a raise a with may suppress": """
        def read(d):
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                with quiet():
                    raise E
                record(c)
        """,
    "what follows some raise a with may suppress": """
        def read(d):
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                with quiet():
                    if d.name:
                        return None
                    raise E
                record(c)
        """,
    "what follows a branch that ends in such a with": """
        def read(d):
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                else:
                    with quiet():
                        raise E
                record(c)
        """,
    "the rest, beside a with that raises for a kind": """
        def kind(c):
            if isinstance(c, ast.Requires):
                with quiet():
                    raise E
            return "ensures"
        """,
    "the rest, beside a with that raises and goes on": """
        def kind(c):
            if isinstance(c, ast.Requires):
                with quiet():
                    raise E
                done()
                done()
            return "ensures"
        """,
    "the rest, beside two such withs": """
        def kind(c):
            if isinstance(c, ast.Requires):
                if c.expr:
                    with quiet():
                        raise E
                else:
                    with quiet():
                        raise F
            return "ensures"
        """,
    "what follows such a with, after a raise outside it": """
        def read(d):
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    raise E
                with quiet():
                    raise F
                record(c)
        """,
    "a filtered comprehension in a with": """
        def read(d):
            with held([c for c in d.contracts
                       if not isinstance(c, (ast.Requires, ast.Ensures))]):
                pass
        """,
}

#: Code beside those that is right.
_STANDS = {
    "each kind named, and any other refused": """
        def kind(contract: ast.Contract) -> str:
            if isinstance(contract, ast.Requires):
                return "requires"
            if isinstance(contract, ast.Ensures):
                return "ensures"
            if isinstance(contract, ast.Decreases):
                return "decreases"
            raise TypeError(type(contract).__name__)
        """,
    "the kinds it does not read refused": """
        def text(contract: ast.Contract) -> str:
            if isinstance(contract, ast.Requires):
                return "requires"
            raise TypeError(type(contract).__name__)
        """,
    "a question answered False": """
        def trivial(contract: ast.Contract) -> bool:
            if isinstance(contract, ast.Requires):
                return is_true(contract.expr)
            if isinstance(contract, ast.Ensures):
                return is_true(contract.expr)
            return False
        """,
    "a parameter that cannot be a measure": """
        def text(contract: ast.Requires | ast.Ensures) -> str:
            if isinstance(contract, ast.Requires):
                return "requires"
            else:
                return "ensures"
        """,
    "the accessor's clause, by identity": """
        def rows(d):
            measure = d.decreases
            for c in d.contracts:
                if isinstance(c, ast.Requires):
                    add("requires", c)
                elif isinstance(c, ast.Ensures):
                    add("ensures", c)
                elif measure is not None and c is measure:
                    add("decreases", measure)
        """,
    "the last kind asserted": """
        def text(contract: ast.Contract) -> str:
            if isinstance(contract, ast.Requires):
                return "requires"
            assert isinstance(contract, ast.Ensures)
            return "ensures"
        """,
    "one kind picked out": """
        def read(decl):
            for c in decl.contracts:
                if not isinstance(c, ast.Ensures):
                    continue
                record(c)
            for c in decl.contracts:
                if isinstance(c, ast.Requires) and c.expr:
                    record(c)
            done()
            return [c for c in decl.contracts if isinstance(c, ast.Requires)]
        """,
    "every clause handled alike": """
        def read(decl):
            for c in decl.contracts:
                if isinstance(c, ast.Requires):
                    count()
                walk(c)
        """,
    "a match with nothing ruled out": """
        def read(decl, level):
            for c in decl.contracts:
                match c:
                    case ast.Contract(expr=ast.BoolLit()) | ast.Node():
                        record(c)
                    case str() | 1 | level.HIGH:
                        record(c)
                    case _:
                        record(c)
        """,
    "a match that may match nothing": """
        def read(decl):
            for c in decl.contracts:
                if isinstance(c, ast.Requires):
                    match c.expr:
                        case ast.BoolLit():
                            continue
                record(c)
        """,
    "a match that gives the name another value": """
        def read(decl):
            for c in decl.contracts:
                if isinstance(c, ast.Requires):
                    continue
                match following(decl):
                    case {"next": 1, **c}:
                        record(c)
                    case [1, *c]:
                        record(c)
                    case c:
                        record(c)
        """,
    "the accessor's clause, bound to it twice": """
        def rows(d):
            measure: ast.Decreases | None
            measure = d.decreases
            if d.instance:
                measure = d.instance.decreases
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                if c is measure:
                    record(c)
        """,
    "the accessor's clause, bound by each form": """
        def rows(d):
            measure: ast.Decreases | None = d.decreases
            if (measure := d.decreases) is None:
                return
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                if c is measure:
                    record(c)
        """,
    "a finally that leaves the clause alone": """
        def read(d):
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                try:
                    return None
                finally:
                    pass
        """,
    "a finally every kind reaches": """
        def read(d):
            for c in d.contracts:
                try:
                    if isinstance(c, (ast.Requires, ast.Ensures)):
                        continue
                    raise E
                finally:
                    record(c)
        """,
    "a finally every kind reaches through another": """
        def read(d):
            for c in d.contracts:
                try:
                    try:
                        if isinstance(c, (ast.Requires, ast.Ensures)):
                            continue
                    finally:
                        pass
                    raise E
                finally:
                    record(c)
        """,
    "a finally every kind reaches from a loop": """
        def read(d):
            for c in d.contracts:
                try:
                    while d.name:
                        if isinstance(c, (ast.Requires, ast.Ensures)):
                            return None
                    assert not isinstance(c, (ast.Requires, ast.Ensures))
                    raise E
                finally:
                    record(c)
        """,
    "what follows a return in another with": """
        def read(d):
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                with open_file(d):
                    return None
                record(c)
        """,
    "every other clause skipped by identity": """
        def read(d):
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                if c is not d.decreases:
                    continue
                record(c)
        """,
    "the accessor's clause on every path": """
        def read(d):
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                if d.name:
                    assert c is d.decreases
                elif c is not d.decreases:
                    continue
                record(c)
        """,
    "a with that raises for every kind": """
        def read(d):
            for c in d.contracts:
                with quiet():
                    if isinstance(c, (ast.Requires, ast.Ensures)):
                        raise E
                    raise E
                record(c)
        """,
}

#: A `match` that tells the kinds of clause apart, which the scan refuses.
_NEEDS_A_READING = {
    "a class pattern": """
        def read(decl):
            for c in decl.contracts:
                match c:
                    case ast.Requires():
                        predicates.append(c)
                    case _:
                        measures.append(c)
        """,
    "a value pattern": """
        def read(decl):
            for c in decl.contracts:
                match type(c):
                    case ast.Requires | ast.Ensures:
                        predicates.append(c)
                    case _:
                        measures.append(c)
        """,
}

#: One statement of each form Python has.
_FORMS = {
    "AnnAssign": "n: int = 1",
    "Assert": "assert n",
    "Assign": "n = 1",
    "AsyncFor": "async for n in m: pass",
    "AsyncFunctionDef": "async def f(): pass",
    "AsyncWith": "async with m: pass",
    "AugAssign": "n += 1",
    "Break": "break",
    "ClassDef": "class C: pass",
    "Continue": "continue",
    "Delete": "del n",
    "Expr": "f(n)",
    "For": "for n in m: pass",
    "FunctionDef": "def f(): pass",
    "Global": "global n",
    "If": "if n: pass",
    "Import": "import m",
    "ImportFrom": "from m import n",
    "Match": "match n:\n case 1: pass",
    "Nonlocal": "nonlocal n",
    "Pass": "pass",
    "Raise": "raise n",
    "Return": "return n",
    "Try": "try: pass\nexcept E: pass",
    "TryStar": "try: pass\nexcept* E: pass",
    "TypeAlias": "type T = int",
    "While": "while n: pass",
    "With": "with m: pass",
}


def test_the_elimination_scan_tells_the_two_apart() -> None:
    def seen(snippets: dict[str, str]) -> dict[str, bool]:
        return {name: bool(_eliminations(pyast.parse(textwrap.dedent(code))))
                for name, code in snippets.items()}

    assert seen(_REACHES) == dict.fromkeys(_REACHES, True)
    assert seen(_STANDS) == dict.fromkeys(_STANDS, False)
    for name, code in _NEEDS_A_READING.items():
        with pytest.raises(AssertionError, match=(
                "a `match` over clause kinds needs a reading.*"
                r"_Eliminations\._statement")):
            seen({name: code})


@pytest.mark.xfail(strict=True, reason=(
    "left: a binding in any scope of the definition ends the exemption, which "
    "can only report too much"))
def test_a_nested_parameter_leaves_the_outer_name_alone() -> None:
    assert _eliminations(pyast.parse(textwrap.dedent("""
        def read(d):
            measure = d.decreases
            def inner(measure):
                return measure
            for c in d.contracts:
                if isinstance(c, (ast.Requires, ast.Ensures)):
                    continue
                if c is measure:
                    record(c)
        """))) == []


def test_the_elimination_scan_reads_every_form_of_statement() -> None:
    """A form of statement this Python has and the scan does not read fails
    here, and not on the first change that writes one in `vera/`."""
    scan = _Eliminations(pyast.parse("def f(): pass").body[0])
    unread: list[str] = []
    for form in pyast.stmt.__subclasses__():
        try:
            (node,) = pyast.parse(_FORMS[form.__name__]).body
            assert type(node) is form
            scan._statement(node, {})
        except (KeyError, AssertionError):
            unread.append(form.__name__)
    assert unread == [], (
        "add a reading of each to _Eliminations._statement, and one of each "
        "to _FORMS")
