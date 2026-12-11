"""A value written in place is decided at every position a construction puts
it (#1943).

The rule (spec §2.6.4): what the verifier decides of a value written where a
type states a refinement or a `Nat` does not depend on how many constructors
enclose it or on which container it goes into.  The solver is asked at every
such position: the value is proved where it holds, refused where the solver
refutes it, and left to a run-time check or disclosed only where the solver
reaches no verdict.

Before the fix the same literal was proved (or refused) one constructor
deep and left Tier 3 or disclosed (`E506`) two constructors deep, inside a
data constructor in an array element, at a `Set` element or a `Map` key, and
where its `Nat` requirement was handed down from a sibling element.  Each
test here is one line of the issue's body or comments, or the refutable twin
of one, and asserts the row's status and code; a refusal also runs the
program at the value and shows the run stops there (or, for `NotRed`, which
no run-time check reads, that the run delivers the value the type forbids).

The class instrument is `tests/test_below_head_matrix_1542.py`; the census
that every step kind the obligation table can yield has a descent branch is
`test_every_step_kind_has_a_descent_branch` below.
"""

from __future__ import annotations

import ast
from pathlib import Path
from typing import Any

from tests import pipeline
from vera import carriers

FILE = "descent_1943.vera"

COLOR = ("private data Color { Red, Green, Blue }\n\n"
         "type NotRed = { @Color | @Color.0 != Red };\n\n")
SMALL = "type Small = { @Int | @Int.0 < 10 };\n\n"
HEAD_TRUE = "type H = { @Tuple<Int, Int> | true };\n\n"
AREV = ("private forall<T> fn arev(@Array<T> -> @Array<T>)\n"
        "  requires(true)\n  ensures(true)\n  effects(pure)\n{\n"
        "  array_reverse(@Array<T>.0)\n}\n\n")


def _program(decls: str, param: str, line: str, ret: str = "7",
             requires: str = "true") -> str:
    return (f"{decls}public fn go({param} -> @Int)\n  requires({requires})\n"
            f"  ensures(true)\n  effects(pure)\n{{\n  {line}\n  {ret}\n}}\n")


def _rows(source: str, line: str) -> tuple[pipeline.Verified, list[Any]]:
    verified = pipeline.verify(source, file=FILE, reconcile=True)
    number = [n for n, text in enumerate(source.splitlines(), 1)
              if text.strip() == line.strip()]
    assert len(number) == 1, number
    rows = [o for o in verified.obligations
            if o.kind in ("refine_bind", "nat_bind") and o.line == number[0]]
    return verified, rows


def _codes(verified: pipeline.Verified) -> set[str]:
    return {d.error_code for d in verified.diagnostics}


def _describe(verified: pipeline.Verified, rows: list[Any]) -> str:
    return (f"rows={[(o.kind, o.status, o.error_code, o.expr_text) for o in rows]}"
            f" codes={sorted(_codes(verified))}")


def _proved(source: str, line: str, text: str,
            args: tuple[int, ...] = (3,)) -> None:
    """The row at the value *text* on *line* is `verified`, it is the only
    record of its value, and the program verifies with no diagnostic."""
    verified, rows = _rows(source, line)
    why = _describe(verified, rows)
    mine = [o for o in rows if o.expr_text == text]
    assert [o.status for o in mine] == ["verified"], why
    assert not verified.errors and not verified.warnings, why
    ran = pipeline.run(source, "go", list(args), file=FILE)
    assert ran.trap is None, str(ran.trap)


def _refused(source: str, line: str, text: str, code: str, *,
             arg: int = 3, trap: str | None) -> pipeline.Ran:
    """The row at the value *text* on *line* is `violated` with *code*, it
    is the only record of its value (no `tier3` beside it), and the run at
    *arg* stops with the trap *trap* (or, with None, completes: a value no
    run-time check reads)."""
    verified, rows = _rows(source, line)
    why = _describe(verified, rows)
    mine = [o for o in rows if o.expr_text == text]
    assert [(o.status, o.error_code) for o in mine] == [("violated", code)], why
    assert code in _codes(verified) and not _codes(verified) & {
        "E541", "W004"}, why
    ran = pipeline.run(source, "go", [arg], file=FILE)
    if trap is None:
        assert ran.trap is None, str(ran.trap)
    else:
        assert ran.trap is not None and ran.trap.kind == trap, str(ran.trap)
    return ran


# =====================================================================
# The issue's body: `NotRed` and `Small`
# =====================================================================

NR_NESTED = "let @Tuple<Option<NotRed>, Int> = Tuple(Some({c}), 0);"
NR_SET = "let @Set<Tuple<NotRed, Int>> = set_add(set_new(), Tuple({c}, 0));"
#: The value the position stored, observed: 99 where it is `Red`.  The
#: reader binds it at `Color`, so no check of the reader's reads it.
NR_NESTED_OBS = ("match @Tuple<Option<NotRed>, Int>.0 { Tuple(Some(@Color), _)"
                 " -> (match @Color.0 { Red -> 99, Green -> 1, Blue -> 2 }),"
                 " Tuple(None, _) -> 0 }")
NR_SET_OBS = ("match set_to_array(@Set<Tuple<NotRed, Int>>.0)[0] {"
              " Tuple(@Color, _) -> (match @Color.0 { Red -> 99, Green -> 1,"
              " Blue -> 2 }) }")


def test_repro_notred_two_constructors_deep_is_proved() -> None:
    line = NR_NESTED.format(c="Green")
    _proved(_program(COLOR, "@Int", line, NR_NESTED_OBS), line, "Green")


def test_repro_notred_two_constructors_deep_red_is_refused() -> None:
    line = NR_NESTED.format(c="Red")
    ran = _refused(_program(COLOR, "@Int", line, NR_NESTED_OBS), line, "Red",
                   "E505", trap=None)
    # No run-time check reads a `NotRed`: the run delivers the `Red`.
    assert ran.value == 99


def test_repro_notred_in_a_set_element_is_proved() -> None:
    line = NR_SET.format(c="Green")
    _proved(_program(COLOR, "@Int", line, NR_SET_OBS), line, "Green")


def test_repro_notred_in_a_set_element_red_is_refused() -> None:
    line = NR_SET.format(c="Red")
    ran = _refused(_program(COLOR, "@Int", line, NR_SET_OBS), line, "Red",
                   "E505", trap=None)
    assert ran.value == 99


SM_NESTED = "let @Tuple<Option<Small>, Int> = Tuple(Some({v}), 0);"


def test_repro_small_two_constructors_deep_is_proved() -> None:
    line = SM_NESTED.format(v="3")
    _proved(_program(SMALL, "@Int", line), line, "3")


def test_repro_small_two_constructors_deep_breaking_is_refused() -> None:
    line = SM_NESTED.format(v="10")
    _refused(_program(SMALL, "@Int", line), line, "10", "E505",
             trap="contract_violation")


# =====================================================================
# The first comment: a head whose predicate is `true`, and `Nat` stores
# =====================================================================


def test_repro_head_true_at_a_set_element_is_proved() -> None:
    line = "let @Set<H> = set_add(set_new(), Tuple(@Int.0, 0));"
    _proved(_program(HEAD_TRUE, "@Int", line), line, "Tuple(@Int.0, 0)")


def test_repro_head_true_at_a_map_key_is_proved() -> None:
    line = "let @Map<H, Int> = map_insert(map_new(), Tuple(@Int.0, 0), 1);"
    _proved(_program(HEAD_TRUE, "@Int", line), line, "Tuple(@Int.0, 0)")


def test_repro_head_true_at_a_map_value_stays_proved() -> None:
    line = "let @Map<Int, H> = map_insert(map_new(), 1, Tuple(@Int.0, 0));"
    _proved(_program(HEAD_TRUE, "@Int", line), line, "Tuple(@Int.0, 0)")


def test_repro_int_at_a_nat_map_value_stays_refused() -> None:
    line = 'let @Map<String, Nat> = map_insert(map_new(), "k", @Int.0);'
    _refused(_program("", "@Int", line), line, "@Int.0", "E503", arg=-1,
             trap="nat_guard")


def test_repro_int_at_a_nat_map_key_is_refused() -> None:
    line = 'let @Map<Nat, String> = map_insert(map_new(), @Int.0, "v");'
    _refused(_program("", "@Int", line), line, "@Int.0", "E503", arg=-1,
             trap="nat_guard")


def test_repro_int_at_a_nat_set_element_is_refused() -> None:
    line = "let @Set<Nat> = set_add(set_new(), @Int.0);"
    _refused(_program("", "@Int", line), line, "@Int.0", "E503", arg=-1,
             trap="nat_guard")


def test_repro_nat_map_key_under_its_precondition_is_proved() -> None:
    line = 'let @Map<Nat, String> = map_insert(map_new(), @Int.0, "v");'
    _proved(_program("", "@Int", line, requires="@Int.0 >= 0"), line,
            "@Int.0")


def test_repro_nat_set_element_under_its_precondition_is_proved() -> None:
    line = "let @Set<Nat> = set_add(set_new(), @Int.0);"
    _proved(_program("", "@Int", line, requires="@Int.0 >= 0"), line,
            "@Int.0")


# =====================================================================
# The second comment: a payload in an array element, a handed-down row
# =====================================================================


def test_repro_payload_in_an_array_element_is_refused() -> None:
    line = "let @Array<Option<Nat>> = [Some(@Nat.0), Some(-1)];"
    _refused(_program("", "@Nat", line), line, "-1", "E503", trap="nat_guard")


def test_repro_payload_in_an_array_element_is_proved() -> None:
    line = "let @Array<Option<Nat>> = [Some(@Nat.0), Some(@Int.0)];"
    _proved(_program("", "@Nat, @Int", line, requires="@Int.0 >= 0"), line,
            "@Int.0", args=(3, 3))


def test_repro_handed_down_row_is_refused() -> None:
    # With no array type declared, the element a literal types takes its
    # type from its sibling (spec §4.12.1, #1949): `[@Nat.0, -1]` is an
    # `Array<Nat>`, and the `Nat` requirement is the literal's.
    line = "let @Int = arev([@Nat.0, -1])[0];"
    _refused(_program(AREV, "@Nat", line), line, "-1", "E503",
             trap="nat_guard")


def test_repro_handed_down_row_is_proved() -> None:
    line = "let @Int = arev([@Nat.0, 6 - 5])[0];"
    _proved(_program(AREV, "@Nat", line), line, "6 - 5")


def test_repro_a_declared_int_element_type_hands_down_nothing() -> None:
    """Where the context declares the element type, every element is
    checked against it (spec §4.12.1, #1948): at `Array<Int>` the `-1`
    beside a `Nat` has no `Nat` requirement, and the run keeps it."""
    line = "let @Array<Int> = [@Nat.0, -1];"
    source = _program("", "@Nat", line, ret="@Array<Int>.0[1]")
    verified, rows = _rows(source, line)
    assert rows == [] and not _codes(verified), _describe(verified, rows)
    ran = pipeline.run(source, "go", [3], file=FILE)
    assert ran.trap is None and ran.value == -1, str(ran.trap)


AREV_LINE = ("let @Tuple<Nat, Option<Nat>> = arev([Tuple(1, Some(@Nat.0)), "
             "Tuple(1, Some({v}))])[1];")
DECLARED_LINE = ("let @Array<Tuple<Nat, Option<Nat>>> = [Tuple(1, Some(@Nat.0)), "
                 "Tuple(1, Some({v}))];")


def test_repro_arev_two_constructors_deep_handed_down_is_refused() -> None:
    line = AREV_LINE.format(v="-1")
    _refused(_program(AREV, "@Nat", line), line, "-1", "E503",
             trap="nat_guard")


def test_repro_two_constructors_deep_handed_down_is_proved() -> None:
    line = DECLARED_LINE.format(v="@Int.0")
    _proved(_program("", "@Nat, @Int", line, requires="@Int.0 >= 0"), line,
            "@Int.0", args=(3, 3))


def test_repro_two_constructors_deep_is_not_proved_by_its_sibling() -> None:
    """The soundness twin: a handed-down row is asked of its own value, so
    an `@Int` beside a `@Nat`, with no precondition, is refused, and the run
    at a negative argument stops at its check."""
    line = DECLARED_LINE.format(v="@Int.0")
    source = _program("", "@Nat, @Int", line)
    verified, rows = _rows(source, line)
    why = _describe(verified, rows)
    mine = [o for o in rows if o.expr_text == "@Int.0"]
    assert [(o.status, o.error_code) for o in mine] == [
        ("violated", "E503")], why
    ran = pipeline.run(source, "go", [3, -1], file=FILE)
    assert ran.trap is not None and ran.trap.kind == "nat_guard", str(ran.trap)


def test_repro_two_non_literal_elements_join_in_either_order() -> None:
    """With no array type declared and no literal among the components, the
    element type is the elements' join, in either order (spec §4.12.1,
    #1949): `Option<Nat>` and `Option<Int>` join at `Option<Int>`, so no
    element's `@Int.0` takes a `Nat` requirement.  The `let`'s own row
    holds the value read out, which here is the `@Nat.0` one, so the run at
    a negative `@Int.0` returns."""
    for first, second in (("@Nat.0", "@Int.0"), ("@Int.0", "@Nat.0")):
        line = ("let @Tuple<Nat, Option<Nat>> = arev([Tuple(1, Some("
                f"{first})), Tuple(1, Some({second}))])"
                f"[{1 if first == '@Nat.0' else 0}];")
        source = _program(AREV, "@Nat, @Int", line)
        verified, rows = _rows(source, line)
        why = _describe(verified, rows)
        assert not _codes(verified) - {"E520", "E521", "E522", "E523",
                                       "E524", "E525"}, why
        assert [o for o in rows if o.expr_text == "@Int.0"] == [], why
        assert [o.status for o in rows] == ["tier3"], why
        ran = pipeline.run(source, "go", [3, -1], file=FILE)
        assert ran.trap is None and ran.value == 7, str(ran.trap)


#: The generator's retired #1695 repro as the night's seeds wrote it, with
#: no precondition: an unconstrained `@Int` payload at `Option<Nat>`, a later
#: element of an array literal, two constructors deep.
LATER_ELEMENT = """\
public fn later(@Nat, @Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Array<Option<Nat>> = [Some(@Nat.0), Some(@Int.0)];
  0
}
"""


def test_repro_an_unconstrained_payload_two_constructors_deep_is_refused(
) -> None:
    """Refused (`E503`) at the payload, where it was Tier 3 before #1943:
    the run at `-1` stops at the check the refusal stands beside, and a
    non-negative payload runs through."""
    verified = pipeline.verify(LATER_ELEMENT, file="generated.vera",
                               reconcile=True)
    assert [(d.error_code, d.location.line, d.location.column)
            for d in verified.errors] == [("E503", 6, 49)]
    assert [(o.status, o.error_code) for o in verified.obligations
            if o.kind == "nat_bind"] == [("violated", "E503")]
    ran = pipeline.run(LATER_ELEMENT, "later", [7, -1], file="generated.vera")
    assert ran.trap is not None and ran.trap.kind == "nat_guard", str(ran.trap)
    assert pipeline.run(LATER_ELEMENT, "later", [7, 3],
                        file="generated.vera").value == 0


# A refinement whose predicate calls a function, at a data constructor's
# field: the descent reads the field's type with its predicate as the linked
# program's node (`_linked_type`), so the call is known as the predicate's
# and is obligated once, at the declaration (`_repeats_predicate_call`),
# not again at each construction.
PRED_CALL = """\
type R = { @Int | if @Int.0 >= 1 then { need_pos(@Int.0) >= 0 || true } \
else { true } };

private fn need_pos(@Int -> @Int)
  requires(@Int.0 > 0)
  ensures(true)
  effects(pure)
{
  @Int.0
}

private data Box { MkBox(R) }

private data Pair<T> { MkPair(R, T) }

private data Holder { MkHolder(Option<R>) }

"""


def test_repro_a_predicate_call_is_recorded_once_at_a_constructor_field(
) -> None:
    """Each construction's field is decided where it is written (`-3`
    satisfies `R`), and the call `need_pos` the predicate makes has one
    record, the declaration's, whichever data constructor writes it."""
    for line, ty in (("MkBox(-3)", "Box"), ("MkPair(-3, 0)", "Pair<Int>"),
                     ("MkHolder(Some(-3))", "Holder")):
        source = PRED_CALL + (
            f"private fn mk(@Int -> @{ty})\n  requires(true)\n"
            f"  ensures(true)\n  effects(pure)\n{{\n  {line}\n}}\n\n"
            "public fn go(@Int -> @Int)\n  requires(true)\n  ensures(true)\n"
            "  effects(pure)\n{\n  let @" + ty + " = mk(@Int.0);\n  7\n}\n")
        verified, rows = _rows(source, line)
        why = _describe(verified, rows)
        assert [o.status for o in rows if o.kind == "refine_bind"] == [
            "verified"], why
        calls = [(o.line, o.status) for o in verified.obligations
                 if o.kind == "call_pre"]
        assert calls == [(1, "verified")], (line, calls)
        assert pipeline.run(source, "go", [3], file=FILE).value == 7


#: A measure that writes a `Nat` field in place, evaluated twice: on entry,
#: under the `requires`, and at the self-recursive tail call, over the
#: call's arguments.  The two evaluations bind different values.
TAIL_MEASURE = ("private data Box {{ B(Nat) }}\n\n"
                "public fn go(@Int -> @Int)\n  requires(@Int.0 >= 0)\n"
                "  ensures(true)\n  decreases(B(@Int.0))\n  effects(pure)\n"
                "{{\n  if @Int.0 == 0 then {{ 0 }} else {{ go({arg}) }}\n}}\n")


def test_repro_each_evaluation_of_a_measure_decides_its_own_field() -> None:
    """The tail call's evaluation of `B(@Int.0)` is decided over the call's
    argument, not settled by the entry's record of the same field: at
    `go(0 - 1)` the field is refused (`E503`) as it was before #1943."""
    source = TAIL_MEASURE.format(arg="0 - 1")
    verified = pipeline.verify(source, file=FILE, reconcile=True)
    rows = [(o.status, o.error_code) for o in verified.obligations
            if o.kind == "nat_bind"]
    assert ("violated", "E503") in rows, rows
    assert "E503" in _codes(verified), sorted(_codes(verified))
    ran = pipeline.run(source, "go", [1], file=FILE)
    assert ran.trap is not None, "the run at 1 completed"


def test_each_evaluation_of_a_measure_proves_its_own_field() -> None:
    """The control: at `go(@Int.0 - 1)` under the `else` both evaluations
    hold, and the field has one `verified` record."""
    source = TAIL_MEASURE.format(arg="@Int.0 - 1")
    verified = pipeline.verify(source, file=FILE, reconcile=True)
    rows = [o.status for o in verified.obligations if o.kind == "nat_bind"]
    assert rows == ["verified"], rows
    assert not verified.errors, [d.error_code for d in verified.errors]
    assert pipeline.run(source, "go", [3], file=FILE).value == 0


# =====================================================================
# The census: every step kind of the table's paths has a descent branch
# =====================================================================

ROOT = Path(__file__).resolve().parent.parent

#: The step a path of `_refined_paths` (`vera/obligations/table.py`) takes,
#: as written there, to the descent's step kind(s) for it.
TABLE_STEPS = {
    '(f"Tuple.{i}",)': ("tuple component",),
    "(carrier.kind,)": tuple(
        kind for spec in carriers.CARRIER_POSITIONS.values()
        for kind, _index, _projection in spec),
    '(f"{ctor}.{i}",)': ("constructor field",),
}


def _function_source(path: Path, cls: str, name: str) -> ast.FunctionDef:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.ClassDef) and node.name == cls:
            for item in node.body:
                if isinstance(item, ast.FunctionDef) and item.name == name:
                    return item
    raise AssertionError(f"{cls}.{name} not found in {path}")


def test_every_step_kind_has_a_descent_branch() -> None:
    """Every step a path of the obligation table takes has a branch of the
    construction descent (`_descend_construction_container`) that obligates it, and a
    step of the class instrument's in-place matrix: a step kind added to the
    table, or a carrier added to `vera.carriers`, fails here until the
    descent decides a value written there and the matrix holds its cells."""
    table = ROOT / "vera" / "obligations" / "table.py"
    paths = _function_source(table, "_Builder", "_refined_paths")
    steps = {ast.unparse(node.value) for node in ast.walk(paths)
             if isinstance(node, ast.Assign)
             and [ast.unparse(t) for t in node.targets] == ["step"]}
    assert steps == {ast.unparse(ast.parse(s, mode="eval").body)
                     for s in TABLE_STEPS}, steps
    kinds = {kind for ks in TABLE_STEPS.values() for kind in ks}
    descent = _function_source(ROOT / "vera" / "verifier.py",
                               "ContractVerifier",
                               "_descend_construction_container")
    yielded = {node.value for node in ast.walk(descent)
               if isinstance(node, ast.Constant) and isinstance(node.value, str)
               and node.value in kinds}
    assert yielded == kinds, kinds - yielded
    from tests.test_below_head_matrix_1542 import INPLACE_STEPS
    assert {kind for _t, _b, kind in INPLACE_STEPS.values()} == kinds
