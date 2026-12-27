"""A refinement below a composite's head is never delivered in silence: the
class instrument for #1542's below-head positions.

THE CLASS.  A value whose own type is unrefined below its head (a
`Tuple<Int, Int>`, an `Option<Int>`, a `Wrap<Int>`, a `Tuple<Option<Int>,
Int>`) is given a type that writes a refinement below the head (`Tuple<Small,
Int>` with `type Small = { @Int | @Int.0 < 10 }`) at a position.  At a
destructuring `let` binder, a `match` binder, a sub-pattern binder, an
array-literal element, a `map_insert` value or key and a `set_add` element
the obligation table listed no row and the verifier recorded none: `vera verify`
was clean and the run delivered 50 at `Small`.  The table lists a row at
each such position and the verifier records every such row, so each position
ends refused (`E505`, the row `violated`), checked (a run-time check stops the
run) or disclosed (`E506`, the row `tier3_unguarded`).

THE MATRIX.  A generated program per cell (`_program`), crossing:

* the position (9): a plain `let` and a call argument (controls: positions
  the verifier already named), a destructuring `let` binder, a `match`
  binder, a sub-pattern binder, an array-literal element, a `map_insert`
  value and key, a `set_add` element (the handler-clause positions are
  `tests/test_handler_value_guards_1542.py`'s);
* the source (5): an opaque call's result, a parameter, a slot bound by `let`
  to a construction at the unrefined type, a construction written in place
  (a control: the hand-down lists it), and a join of two constructions (an
  `if` with one in each arm: the hand-down reaches a join's arms at every
  position but a binder's component, where the binder's own row stands);
* the shape (4): `Tuple<C, Int>`, `Option<C>`, a user data type's field
  (`Wrap<C>`), nested two deep (`Tuple<Option<C>, Int>`);
* the component `C` (4): `Small` (the solver decides it), `Nat`, `Short`
  (outside the solver's fragment; taken from
  `tests/test_below_head_refinements_1542.py`) and `NotRed`, whose predicate
  names a constructor (`@Color.0 != Red`; taken from
  `tests/test_type_invariant_1814.py`, since neither the repros nor
  `tests/test_handler_value_guards_1542.py` has one);
* the head (2): the composite itself, unrefined, and a refined alias over
  it whose own predicate is `true` (`type Held = { @Tuple<Small, Int> |
  true };`).  The alias's head row stands at the position beside the
  component's; its query decides `true` and nothing below it, so its
  record never names the component's row (#1542 review round 1: keyed
  where it was made, it did, and the component read `verified` beside the
  run that delivered it).  An alias cell has its plain cell's expected
  outcome, with the head's own records left out of the component's
  (`_head_texts`); the cells that fail for another mechanism are strict
  expected failures by rule, each citing the issue that names its
  mechanism (`_alias_fault`, and `_hand_down_discloses`'s alias branch);
* the argument: one that violates `C` at the component, and one that
  satisfies it.

The position stands on one line of its own, the component's rows are the
`refine_bind` and `nat_bind` records on that line, and every program returns
the component it delivered (`obs`), so a run that returns the violating
component is a delivery.  A cell the language refuses is not skipped: `FRONT`
names the front-end code, and that cell asserts `vera check` fails with
exactly it.

THE ORACLE, four properties, asserted per cell:

* P1, no silent delivery: at the violating argument a run that returns the
  violating component stands beside a refusal (a `violated` row at the
  component) or a disclosure (a `tier3_unguarded` row at the component); every
  cell is refused, checked or disclosed.
* P2, no false Tier 1: no `refine_bind` or `nat_bind` row at the component is
  `verified` beside a run that delivers the violating component.
* P3, the accounts agree: the reconciled `vera verify` reports no `E541` and
  no `W004`.
* P4, the fix refuses nothing it can prove: with the component a literal that
  satisfies `C`, or under a path condition that implies it, verification
  reports no error and no warning, no row at the component is refused or
  disclosed, and (for a `let`-bound construction, whose rows are the
  verifier's own) there is a row and every one is `verified`.  P4 applies
  only where the solver decides `C` (`Small`, `NotRed`, and `Nat`'s half
  without the `verified` rows: a `Nat` row below the head is the `Nat`
  walk's, checked at run time) and only where the component is visible to it
  (the `let`-bound, in-place and join sources: an opaque call's result and a
  parameter are refuted at `C`, rightly); the path condition only for the
  `Int` ones.  A construction written in place or in a join's arm is decided
  by the construction descent at every depth and in every store (#1943); its
  rows are held to the first half here, and to `verified` by
  `test_a_value_written_in_place_is_decided` below.  Below an alias head the
  head's own row stops the descent and the hand-down discloses a `NotRed`
  literal (#1945), which `HAND_DOWN_DISCLOSES` names as strict expected
  failures.

The readers (`rd`, `obs`) take the unrefined type, so no boundary of theirs
checks the delivered value; the call-argument control calls `take`, whose
refined parameter is the position.

Two generator checks stand beside them, so a cell written wrongly fails
rather than vanishes: the program type-checks (unless `FRONT` names it), and
the run at the satisfying argument returns the satisfying component, while
the run at the violating argument either returns the violating one or traps
with the trap the target narrowing raises (`_target_traps`) beside a row of
the component that checks or refuses it: another trap is no evidence for
the cell.  An expected failure fails by its tracked outcome alone
(`TrackedOutcome`): any other failure at such a cell is a failure.
"""

from __future__ import annotations

import functools
import itertools
from dataclasses import dataclass
from typing import Any

import pytest

from tests import pipeline

pytestmark = pytest.mark.matrix(
    decides=["vera/carriers.py", "vera/verifier.py",
             "vera/obligations/table.py"])

FILE = "below_head_matrix_1542.vera"


@dataclass(frozen=True)
class Component:
    name: str
    base: str
    decls: tuple[str, ...]
    #: The component's expression over `inner`'s `@Int.0`.
    leaf: str
    violating: int
    satisfying: int
    #: What `obs` returns at the violating and at the satisfying argument.
    seen_violating: int
    seen_satisfying: int
    #: The body of `obs(@C -> @Int)`.
    obs: str
    #: A literal that satisfies the refinement (P4), or None.
    literal: str | None
    #: A path condition over `@Int.0` that implies it (P4), or None.
    path: str | None
    #: A literal the refinement admits: a join's other arm.
    admitted: str


COMPONENTS = {
    "small": Component(
        "Small", "Int", ("type Small = { @Int | @Int.0 < 10 };",), "@Int.0",
        50, 3, 50, 3, "@Int.0", "3", "@Int.0 < 5", "3"),
    "nat": Component(
        "Nat", "Int", (), "@Int.0", -5, 3, -5, 3, "@Int.0", "3",
        "@Int.0 >= 0", "3"),
    "short": Component(
        "Short", "Int",
        ("type Short = { @Int | string_length(int_to_string(@Int.0)) < 3 };",),
        "@Int.0", 5000, 5, 5000, 5, "@Int.0", None, None, "5"),
    "notred": Component(
        "NotRed", "Color",
        ("private data Color { Red, Green, Blue }",
         "type NotRed = { @Color | @Color.0 != Red };"),
        "col(@Int.0)", -5, 3, 99, 1,
        "match @Color.0 { Red -> 99, Green -> 1, Blue -> 2 }", "Green",
        None, "Green"),
}


@dataclass(frozen=True)
class Shape:
    #: The type, over the component type.
    form: str
    #: The construction, over the component expression.
    build: str
    #: The arms of `rd`'s match, over the component type.
    arms: str


SHAPES = {
    "tuple": Shape("Tuple<{C}, Int>", "Tuple({e}, 0)",
                   "Tuple(@{C}, _) -> obs(@{C}.0)"),
    "option": Shape("Option<{C}>", "Some({e})",
                    "Some(@{C}) -> obs(@{C}.0), None -> 0"),
    "data": Shape("Wrap<{C}>", "W({e})", "W(@{C}) -> obs(@{C}.0)"),
    "nested": Shape("Tuple<Option<{C}>, Int>", "Tuple(Some({e}), 0)",
                    "Tuple(Some(@{C}), _) -> obs(@{C}.0), "
                    "Tuple(None, _) -> 0"),
    "future": Shape("Future<{C}>", "async({e})",
                    "@Future<{C}> -> obs(await(@Future<{C}>.0))"),
    "tuple_future": Shape(
        "Tuple<Future<{C}>, Int>", "Tuple(async({e}), 0)",
        "Tuple(@Future<{C}>, _) -> obs(await(@Future<{C}>.0))"),
    "option_future": Shape(
        "Option<Future<{C}>>", "Some(async({e}))",
        "Some(@Future<{C}>) -> obs(await(@Future<{C}>.0)), None -> 0"),
    "future_option": Shape(
        "Future<Option<{C}>>", "async(Some({e}))",
        "@Future<Option<{C}>> -> match await(@Future<Option<{C}>>.0) {{ "
        "Some(@{C}) -> obs(@{C}.0), None -> 0 }}"),
    "future_future": Shape(
        "Future<Future<{C}>>", "async(async({e}))",
        "@Future<Future<{C}>> -> "
        "obs(await(await(@Future<Future<{C}>>.0)))"),
}

#: The shapes a `Future` is part of.  The solver has no term for a call of
#: `async`, so a component read back from one (through a slot, a pattern or a
#: refined head's own predicate) is disclosed or checked and not proved: P4
#: asks only that nothing is refused there.  A component `async` is given
#: where the position states its type is decided, and
#: `test_a_value_written_in_place_is_decided` holds that.
FUTURE_SHAPES = frozenset(
    name for name, shape in SHAPES.items() if "async(" in shape.build)
#: Those whose construction is itself a call of `async`, not a constructor's
#: application around one.
ASYNC_HEADS = frozenset(
    name for name in FUTURE_SHAPES if SHAPES[name].build.startswith("async("))

POSITIONS = ("let", "call", "destructure", "mbind", "subpattern", "array",
             "map_insert", "map_key", "set_add")
SOURCES = ("call", "param", "letbound", "inplace", "join")
#: The head: the composite itself (unrefined), or a refined alias over it
#: whose own predicate is `true` (`HELD`).
HEADS = ("plain", "alias")
HELD = "Held"
#: The sources whose component the solver sees (P4).
VISIBLE = ("letbound", "inplace", "join")
#: A join's condition, false at every argument a cell runs, so the run
#: takes the arm that builds the component from the argument.
JOIN_CONDITION = "@Int.0 == 7777"

#: (position, shape) -> the front-end code the language refuses it with.
#: A `Map`'s key and a `Set`'s element are a primitive or a refinement of
#: one (E135, spec §9.4.2, #1732), so neither has anything below its head and
#: every shape is refused there; every other position takes each shape.  A
#: cell the checker comes to refuse fails `_checked_front_end` until it is
#: named here with its code.
FRONT: dict[tuple[str, str], str] = {
    (position, shape): "E135"
    for position in ("map_key", "set_add") for shape in SHAPES}


@dataclass(frozen=True)
class Cell:
    position: str
    source: str
    shape: str
    component: str
    head: str = "plain"

    @property
    def id(self) -> str:
        # A plain cell keeps the id it had before the head axis, so the
        # sample's pins and `HAND_DOWN_DISCLOSES` name the same cells.
        return "-".join((self.position, self.source, self.shape,
                         self.component)
                        + ((self.head,) if self.head != "plain" else ()))


def _fn(name: str, param: str, ret: str, body: str,
        public: bool = False) -> str:
    vis = "public" if public else "private"
    return (f"{vis} fn {name}({param} -> {ret})\n  requires(true)\n"
            f"  ensures(true)\n  effects(pure)\n{{\n  {body}\n}}")


def _value(cell: Cell, variant: str) -> tuple[str, str, list[str], str]:
    """`inner`'s parameter, `go`'s argument, the statements before the
    position, and the value the position is given."""
    comp = COMPONENTS[cell.component]
    shape = SHAPES[cell.shape]
    base = shape.form.format(C=comp.base)
    leaf = comp.literal if variant == "literal" else comp.leaf
    assert leaf is not None
    built = shape.build.format(e=leaf)
    if cell.source == "call":
        return "@Int", "@Int.0", [], "mk(@Int.0)"
    if cell.source == "param":
        return f"@{base}", "mk(@Int.0)", [], f"@{base}.0"
    if cell.source == "letbound":
        return "@Int", "@Int.0", [f"let @{base} = {built};"], f"@{base}.0"
    if cell.source == "join":
        other = shape.build.format(e=comp.admitted)
        return "@Int", "@Int.0", [], (
            f"(if {JOIN_CONDITION} then {{ {other} }} else {{ {built} }})")
    return "@Int", "@Int.0", [], built


def _head_texts(cell: Cell, variant: str = "open") -> frozenset[str]:
    """The texts of the head's own records at an alias cell's position: the
    binder's (`@Held`) and the value's as written.  The head's predicate is
    `true`, so its record is no record of the component; a plain cell has
    no head row."""
    if cell.head == "plain":
        return frozenset()
    value = _value(cell, variant)[3]
    if value.startswith("(") and value.endswith(")"):
        value = value[1:-1]
    return frozenset({f"@{HELD}", value})


def _program(cell: Cell, variant: str = "open") -> tuple[str, str]:
    """The cell's program and its position's line.  *variant* is `open`
    (the component is the leaf, decided by the argument), `literal` (the
    component is a literal satisfying `C`) or `path` (the position stands
    under a path condition implying `C`)."""
    comp = COMPONENTS[cell.component]
    shape = SHAPES[cell.shape]
    C = comp.name
    refined = shape.form.format(C=C)
    heads = []
    if cell.head == "alias":
        # The composite under a refined head whose own predicate is
        # trivially true: the component's refinement stands below it.
        heads, refined = [f"type {HELD} = {{ @{refined} | true }};"], HELD
    base = shape.form.format(C=comp.base)
    inner_param, go_arg, pre, value = _value(cell, variant)

    R = f"@{refined}"
    reads_array = (f"if array_length(@Array<{refined}>.0) > 0 then "
                   f"{{ rd(@Array<{refined}>.0[0]) }} else {{ 0 }}")
    body = {
        "let": [f"let {R} = {value};", f"rd({R}.0)"],
        "call": [f"take({value})"],
        "destructure": [f"let Tuple<{R}, @Int> = Tuple({value}, 1);",
                        f"rd({R}.0)"],
        "mbind": [f"match {value} {{ {R} -> rd({R}.0) }}"],
        "subpattern": [f"match Some({value}) {{ Some({R}) -> rd({R}.0), "
                       "None -> 0 }"],
        "array": [f"let @Array<{refined}> = [{value}];", reads_array],
        "map_insert": [
            f"let @Map<Int, {refined}> = map_insert(map_new(), 1, {value});",
            f"match map_get(@Map<Int, {refined}>.0, 1) {{ Some({R}) -> "
            f"rd({R}.0), None -> 0 }}"],
        "map_key": [
            f"let @Map<{refined}, Int> = map_insert(map_new(), {value}, 1);",
            f"let @Array<{refined}> = map_keys(@Map<{refined}, Int>.0);",
            reads_array],
        "set_add": [
            f"let @Set<{refined}> = set_add(set_new(), {value});",
            f"let @Array<{refined}> = set_to_array(@Set<{refined}>.0);",
            reads_array],
    }[cell.position]
    position_line = body[0]
    body = pre + body
    if variant == "path":
        assert comp.path is not None
        body = [f"if {comp.path} then {{", *body, "} else { 0 }"]

    parts = [*comp.decls, "public data Wrap<T> { W(T) }", *heads]
    if comp.base == "Color":
        parts.append(_fn("col", "@Int", "@Color",
                         "if @Int.0 > 0 then { Green } else { Red }"))
    parts += [
        _fn("mk", "@Int", f"@{base}", shape.build.format(e=comp.leaf)),
        # The readers take the unrefined type, so no boundary of theirs
        # checks what the position delivers; `take` is the call control's.
        _fn("obs", f"@{comp.base}", "@Int", comp.obs),
        _fn("rd", f"@{base}", "@Int",
            f"match @{base}.0 {{ {shape.arms.format(C=comp.base)} }}"),
        _fn("take", R, "@Int", f"rd({R}.0)"),
        _fn("inner", inner_param, "@Int", "\n  ".join(body)),
        _fn("go", "@Int", "@Int", f"inner({go_arg})", public=True),
    ]
    return _performing("\n\n".join(parts) + "\n"), position_line


def _performing(source: str) -> str:
    """*source* with the effect `async` and `await` have, where it calls
    them."""
    return (source.replace("effects(pure)", "effects(<Async>)")
            if "async(" in source else source)


CELLS = [Cell(*c) for c in itertools.product(
    POSITIONS, SOURCES, SHAPES, COMPONENTS, HEADS)]
P4_CELLS = [
    (cell, variant) for cell in CELLS for variant in ("literal", "path")
    if cell.source in VISIBLE
    and getattr(COMPONENTS[cell.component], variant) is not None]


def _front(cell: Cell) -> str | None:
    return FRONT.get((cell.position, cell.shape))


def _hand_down_discloses(cell: Cell) -> bool:
    """Whether the hand-down discloses the literal `Green` at *cell*'s
    `NotRed` component below an alias head (#1945).  Below the plain head
    the construction descent decides the literal at every position, two
    constructors deep and in every store (#1943).  Below the alias, the
    refined head row of the construction (at an array element and a `Map`
    value, at any shape) or of the position (at
    a `let`, a call argument and a binder, where a tuple's component and
    the nested shape's inner `Some(Green)`, a construction of its own, are
    proved and an `Option` payload or a `Wrap` field takes no refined
    target) stops the descent.  A join's component at a destructuring or a
    sub-pattern binder is not the hand-down's: the binder's own row decides
    it."""
    if (cell.component != "notred" or cell.source not in ("inplace", "join")
            or cell.head != "alias" or _front(cell) is not None):
        return False
    if cell.source == "join" and cell.position in ("destructure",
                                                   "subpattern"):
        return False
    if cell.position == "array" and cell.shape in ("tuple", "nested"):
        # An array literal's element is checked against the element type
        # its binding expects (spec §4.12.1, #1948), so a tuple's literal
        # component, and the nested shape's inner `Some(Green)`, is a
        # construction at the unrefined component type the descent decides.
        return False
    if cell.position in ("array", "map_insert"):
        return True
    # At a `let`, an argument or a binder the nested shape's `Some(Green)`
    # is a construction of its own at the unrefined `Option<NotRed>`, which
    # the constructor's entry to the descent decides (#1943).
    return cell.shape not in ("tuple", "nested")


#: The P4 cells the hand-down leaves disclosed, as strict expected failures:
#: a cell that comes to pass fails until it leaves this set.
HAND_DOWN_DISCLOSES = frozenset(
    cell.id for cell, variant in P4_CELLS
    if variant == "literal" and _hand_down_discloses(cell))


def _hand_down_reason(cell: Cell) -> str:
    """The issue a cell of `HAND_DOWN_DISCLOSES` waits on: #1945, the
    refined head stops the component's requirement reaching the literal.
    Such a cell at a `match` binder also meets `_alias_fault`'s first rule,
    and its reason names both."""
    reason = ("#1945: below a refined alias head a component's requirement "
              "is not handed down to the literal, which is disclosed (E506) "
              "where it is provable")
    also = _alias_fault(cell, "literal")
    return f"{reason}; and {also}" if also else reason


def _alias_fault(cell: Cell, variant: str = "open") -> str | None:
    """Why an alias cell fails for a mechanism other than the one this
    axis was added for (a head query's record claiming a component's row,
    #1542 review round 1), each measured over the whole axis and cited by
    the issue that names it: the cell is a strict expected failure, so one
    that comes to pass fails until its rule changes.  None for every plain
    cell."""
    if _reconciles_apart(cell):
        return ("#1946: a `match` over a join of constructions at a refined "
                "alias head: the reconciliation reports a claim no check "
                "answers (E541)")
    if _nat_unrecorded(cell, variant):
        return ("#1945: a `Nat` component below a refined alias head has "
                "no row at a binder or a store: the run delivers the "
                "violating component and nothing is recorded")
    return None


def _reconciles_apart(cell: Cell) -> bool:
    """`_alias_fault`'s #1946 rule: a `match` over a join of constructions
    at an alias head, whose reconciliation reports `E541` (each leaf's row
    recorded `tier3`, and no leaf checked).  A construction written in place
    (at a `match` binder or a sub-pattern binder) reported `W004`, the
    binder's checked row with no record, until the settle gave a row no step
    decided its record (#1542): that row is `tier3` now, and those cells
    hold.  A join of `async` calls is not one: a call has no leaf row."""
    return (cell.head == "alias" and cell.position == "mbind"
            and cell.source == "join" and cell.shape not in ASYNC_HEADS)


def _nat_unrecorded(cell: Cell, variant: str = "open") -> bool:
    """`_alias_fault`'s #1945 rule: a `Nat` component below an alias head
    with no row at a binder or a store, delivered at the violating
    argument.  A construction written in place at a `match` or sub-pattern
    binder is not one: its component's row is recorded and checked where it
    is built (the binder's own row was #1946's `W004` until #1542's settle
    gave it its record).  A call of `async` is one there: it is no
    construction whose component the alias head hands anything.  Joined at a
    destructuring it has its row, as a component beside it does."""
    if (cell.head != "alias" or cell.component != "nat" or variant != "open"
            or _front(cell) is not None):
        return False
    if cell.position == "map_insert":
        # A join's leaf and a `Tuple`'s component are held to the type the
        # insert hands them; a value that arrives whole, and a construction
        # that is the inserted value itself, are not.
        return cell.source in ("call", "param", "letbound") or (
            cell.source == "inplace"
            and not SHAPES[cell.shape].build.startswith("Tuple("))
    if (cell.position == "destructure" and cell.source == "join"
            and cell.shape in ASYNC_HEADS | {"tuple_future"}):
        return False
    # An array literal's element is checked against the element type its
    # binding expects (spec §4.12.1, #1948): its `Nat` component has its row.
    return (cell.position in ("mbind", "subpattern", "destructure")
            and (cell.source != "inplace" or cell.shape in ASYNC_HEADS))


class TrackedOutcome(AssertionError):
    """The outcome an expected-failure cell's reason names, and no other.

    Every expected-failure mark in this file is `raises=TrackedOutcome`,
    and only the assertion of the tracked outcome raises it: a front-end
    refusal, a generator check, a setup error or any other property failing
    at such a cell is a failure, not an expected one (W207, T2)."""


def _expect_failure(reason: str) -> Any:
    return pytest.mark.xfail(strict=True, raises=TrackedOutcome,
                             reason=reason)


def _tracked(failed: bool, why: str) -> None:
    """Raise `TrackedOutcome` when the tracked outcome *failed*."""
    if failed:
        raise TrackedOutcome(why)


def _violating_tracked(cell: Cell) -> str | None:
    """The property an expected failure of `test_at_the_violating_argument`
    fails by: `P3` for #1946 (the reconciliation reports `E541`), `P1`
    for #1945 (the violating component delivered with no row
    at all), in `_alias_fault`'s order; None for every other cell."""
    if _reconciles_apart(cell):
        return "P3"
    if _nat_unrecorded(cell):
        return "P1"
    return None


def _p4_tracked(cell: Cell, variant: str) -> frozenset[str]:
    """The diagnostics an expected failure of
    `test_a_provable_component_is_proved` reports: `E506` where the
    hand-down is disclosed, `E541` where #1946's reconciliation fault
    stands.  A cell under both may report either's.  Empty for every cell
    that is no expected failure."""
    codes: set[str] = set()
    if variant == "literal" and cell.id in HAND_DOWN_DISCLOSES:
        codes.add("E506")
    if _reconciles_apart(cell):
        codes.add("E541")
    return frozenset(codes)


# =====================================================================
# Helpers
# =====================================================================


@functools.lru_cache(maxsize=None)
def _verify(source: str) -> pipeline.Verified:
    return pipeline.verify(source, file=FILE, reconcile=True)


def _run(source: str, arg: int) -> pipeline.Ran:
    ran = pipeline.run(source, "go", [arg], file=FILE)
    assert ran.compiled is not None and ran.compiled.ok, (
        [(d.error_code, d.description[:80]) for d in ran.compiled.errors]
        if ran.compiled is not None else "no compile")
    return ran


def _line(source: str, text: str) -> int:
    lines = [n for n, ln in enumerate(source.splitlines(), 1)
             if ln.strip() == text.strip()]
    assert len(lines) == 1, (text, lines)
    return lines[0]


def _rows(verified: pipeline.Verified, line: int,
          heads: frozenset[str] = frozenset()) -> list[Any]:
    """The component's records: every `refine_bind` and `nat_bind` record
    on the position's line, bar an alias head's own (*heads*: a record of
    the head's `true` is none of the component's)."""
    return [o for o in verified.obligations
            if o.kind in ("refine_bind", "nat_bind") and o.line == line
            and o.expr_text not in heads]


def _describe(verified: pipeline.Verified, rows: list[Any]) -> str:
    return (f"rows={[(o.kind, o.status, o.error_code, o.expr_text) for o in rows]} "
            f"codes={sorted({d.error_code for d in verified.diagnostics})}")


def _checked_front_end(cell: Cell, source: str) -> bool:
    """Assert the front end's verdict on *cell*: it refuses exactly with
    `FRONT`'s code where `FRONT` names one, and accepts the program
    otherwise.  True when the cell is a front-end cell."""
    checked = pipeline.check(source, file=FILE)
    code = _front(cell)
    if code is not None:
        assert not checked.ok
        assert sorted({d.error_code for d in checked.errors}) == [code], [
            (d.error_code, d.description[:80]) for d in checked.errors]
        return True
    assert checked.ok, [(d.error_code, d.description[:80])
                        for d in checked.errors]
    return False


# =====================================================================
# The matrix
# =====================================================================


def _alias_xfail(cell: Cell, variant: str = "open") -> list[Any]:
    reason = _alias_fault(cell, variant)
    return [_expect_failure(reason)] if reason is not None else []


#: The trap a target narrowing raises: a `Nat` component's guard, and a
#: refinement's check at the construction written at the position (the
#: hand-down's) or at `take`'s refined parameter (the call control's).
NAT_GUARD = ("nat_guard", "Negative value bound into a @Nat slot")
STORE = {shape: f"{ctor}(…) construction" for shape, ctor in {
    "tuple": "Tuple", "option": "Some", "data": "W", "nested": "Some",
    "future_option": "Some"}.items()}


def _target_traps(cell: Cell) -> frozenset[tuple[str, str]]:
    """The (kind, first message line) of each trap the target narrowing at
    *cell*'s position raises at the violating argument."""
    comp = COMPONENTS[cell.component]
    where = STORE.get(cell.shape, "async value")
    refined = (HELD if cell.head == "alias"
               else SHAPES[cell.shape].form.format(C=comp.name))
    traps = set()
    if cell.position == "call":
        traps.add(("contract_violation",
                   f"Refinement violation in take(@{refined} -> @Int)"))
    if cell.component == "nat":
        traps.add(NAT_GUARD)
    elif cell.source in ("inplace", "join"):
        traps.add(("contract_violation",
                   f"Refinement violation in {where}"))
    return frozenset(traps)


def _violating_param(cell: Cell) -> Any:
    reason = _alias_fault(cell)
    assert (reason is None) == (_violating_tracked(cell) is None), cell.id
    return pytest.param(cell, id=cell.id, marks=_alias_xfail(cell))


@pytest.mark.parametrize("cell", [_violating_param(c) for c in CELLS])
def test_at_the_violating_argument(cell: Cell) -> None:
    """P1, P2 and P3 at an argument that violates `C` at the component."""
    source, position = _program(cell)
    if _checked_front_end(cell, source):
        return
    comp = COMPONENTS[cell.component]
    verified = _verify(source)
    rows = _rows(verified, _line(source, position), _head_texts(cell))
    ran = _run(source, comp.violating)
    # The generator check: a run that does not stop returns the component.
    assert ran.trap is not None or ran.value == comp.seen_violating, ran.value
    delivered = ran.trap is None
    statuses = {o.status for o in rows}
    why = _describe(verified, rows)
    tracked = _violating_tracked(cell)
    if not delivered:
        # A stopped run counts for the cell only as the target's: the trap
        # is the one the target narrowing raises, and the component has a
        # row that checks or refuses it.  Any other trap stops the run
        # before the position is tested at all.
        assert ran.trap is not None
        trap = (ran.trap.kind, str(ran.trap).splitlines()[0])
        assert trap in _target_traps(cell), (trap, why)
        assert statuses & {"tier3", "timeout", "violated"}, (trap, why)
    # P3 where it is not the tracked outcome, before any tracked outcome is
    # raised: at a P1-tracked cell an `E541` or a `W004` is a failure, not
    # hidden behind the expected one.
    codes = {d.error_code for d in verified.diagnostics}
    apart = bool(codes & {"E541", "W004"})
    if tracked != "P3":
        assert not apart, why
    # P1: a delivery stands beside a refusal or a disclosure at the component.
    _tracked(tracked == "P1" and delivered and not rows, why)
    assert not delivered or statuses & {"violated", "tier3_unguarded"}, why
    # P2: no row at the delivered component is proved beside a delivery.  A
    # join's other arm holds a literal `C` admits; its own row is proved,
    # rightly, and is not the delivered component's.
    proved = [o for o in rows if o.status == "verified" and not (
        cell.source == "join" and o.expr_text == comp.admitted)]
    assert not delivered or not proved, why
    # P3: every claim has its check and every check its claim.  The tracked
    # outcome is the join's `E541` alone: a `W004` is a failure at every
    # cell, the tracked ones included, so one cannot return behind the
    # expected failure.
    assert "W004" not in codes, why
    _tracked(tracked == "P3" and "E541" in codes, why)
    assert not apart, why


@pytest.mark.parametrize("cell", CELLS, ids=[c.id for c in CELLS])
def test_at_the_satisfying_argument(cell: Cell) -> None:
    """The generator check at an argument that satisfies `C`: the run
    returns the component, so no check stops a value `C` admits."""
    source, _position = _program(cell)
    if _checked_front_end(cell, source):
        return
    comp = COMPONENTS[cell.component]
    ran = _run(source, comp.satisfying)
    assert ran.trap is None, str(ran.trap).splitlines()[0]
    assert ran.value == comp.seen_satisfying


def _p4_param(cell: Cell, variant: str) -> Any:
    if cell.shape in FUTURE_SHAPES:
        return pytest.param(
            cell, variant, id=f"{cell.id}-{variant}",
            marks=_alias_xfail(cell) if _reconciles_apart(cell) else [])
    marks = ([_expect_failure(_hand_down_reason(cell))]
             if variant == "literal" and cell.id in HAND_DOWN_DISCLOSES
             else _alias_xfail(cell, variant))
    assert bool(marks) == bool(_p4_tracked(cell, variant)), (cell.id, variant)
    return pytest.param(cell, variant, id=f"{cell.id}-{variant}", marks=marks)


@pytest.mark.parametrize(("cell", "variant"),
                         [_p4_param(c, v) for c, v in P4_CELLS])
def test_a_provable_component_is_proved(cell: Cell, variant: str) -> None:
    """P4: a component the solver can prove satisfies `C` is proved at
    every row, and the program verifies with no error and no warning."""
    source, position = _program(cell, variant)
    if _checked_front_end(cell, source):
        return
    verified = _verify(source)
    rows = _rows(verified, _line(source, position),
                 _head_texts(cell, variant))
    why = _describe(verified, rows)
    reported = {d.error_code for d in (*verified.errors, *verified.warnings)}
    if cell.shape in FUTURE_SHAPES:
        # Nothing is refused, and what is not proved is disclosed or checked.
        statuses = {o.status for o in verified.obligations
                    if o.line == _line(source, position)}
        assert not {d.error_code for d in verified.errors} - {"E541"}, why
        assert "violated" not in statuses, why
        # The tracked outcome is E541 alone, or beside the disclosure: any
        # other code fails the cell and is not read as the expected one.
        _tracked(_reconciles_apart(cell) and "E541" in reported
                 and reported <= {"E541", "E506"}, why)
        assert reported <= {"E506"}, why
        assert not reported or statuses & {"tier3", "tier3_unguarded"}, why
        return
    tracked = _p4_tracked(cell, variant)
    _tracked(bool(tracked) and bool(reported) and reported <= tracked, why)
    assert not verified.errors, why
    assert not verified.warnings, why
    statuses = {o.status for o in rows}
    assert not statuses & {"violated", "tier3_unguarded", "timeout"}, why
    if cell.component == "nat" or cell.source != "letbound":
        # Only the half above holds here: a `Nat` row below the head is the
        # `Nat` walk's, checked at run time and never decided by the
        # solver; and a construction written in place or in a join's arm is
        # the construction descent's, held to `verified` at every position
        # by `test_a_value_written_in_place_is_decided` (#1943).
        return
    assert rows, why
    assert statuses == {"verified"}, why


# =====================================================================
# The arm's condition (#1542 review round 3)
# =====================================================================
#
# A `match` arm's binder rows below the head are decided inside the arm,
# under the arm's condition and the negation of every exact earlier arm,
# as the head narrowing of the same binder is.  A separate block, because
# the generator above builds one value at one position: here the scrutinee
# pairs the shape (over `Int`) with a sibling `Int`, and the component is
# `Small` only where the sibling is (or is not) `3`, which only the arm
# knows: by (i) a sibling literal in the pattern (a sub-pattern binder) or
# (ii) an earlier arm's negation (a sub-pattern and a `match` binder).
# Each proved cell (P4) has a twin whose `requires` gives the component
# only on the other side of the arm's fact, refused at a value the arm
# takes (P1, P2, P3).  The source is a slot bound to a construction or a
# parameter (whose `requires` reads the component by a `match`).

#: (position, the arm's fact) the arm's condition takes.
ARM_FACTS = (("subpattern", "sibling"), ("subpattern", "earlier"),
             ("mbind", "earlier"))
#: The pattern that binds the component of each shape over `Int`.
COMPONENT_PATTERN = {"tuple": "Tuple(@Int, _)", "option": "Some(@Int)",
                     "data": "W(@Int)", "nested": "Tuple(Some(@Int), _)"}
ARM_CELLS = [
    (position, fact, source, shape, twin)
    for (position, fact), source, shape, twin in itertools.product(
        ARM_FACTS, ("param", "letbound"),
        [shape for shape in SHAPES if shape not in FUTURE_SHAPES],
        (False, True))]


def _arm_program(position: str, fact: str, source: str, shape: str,
                 twin: bool) -> tuple[str, str]:
    """The arm cell's program and its arm's line.  The `requires` gives
    `Small` where the sibling is `3` (`eq`) or where it is not (`ne`): the
    arm's fact is the sibling being `3` (a sibling literal) or not (past
    an earlier arm on `3`), and a twin takes the other."""
    sh = SHAPES[shape]
    S, R = sh.form.format(C="Int"), sh.form.format(C="Small")
    T, TR = f"Tuple<{S}, Int>", f"Tuple<{R}, Int>"
    eq = (fact == "sibling") != twin
    if source == "letbound":
        param, req = "@Int, @Int", (
            f"@Int.0 {'!=' if eq else '=='} 3 || @Int.1 < 10")
        pre = f"let @{T} = Tuple({sh.build.format(e='@Int.1')}, @Int.0);\n  "
        call = "inner(@Int.1, @Int.0)"
    else:
        pat = COMPONENT_PATTERN[shape]
        given = (f"Tuple({pat}, 3) -> @Int.0 < 10, _ -> true" if eq else
                 f"Tuple({pat}, 3) -> true, Tuple({pat}, _) -> @Int.0 < 10, "
                 "_ -> true")
        param, req, pre = f"@{T}", f"match @{T}.0 {{ {given} }}", ""
        call = f"inner(Tuple({sh.build.format(e='@Int.1')}, @Int.0))"
    first = f"Tuple(@{S}, 3) -> 0,"
    arm, rest = {
        ("subpattern", "sibling"): (
            f"Tuple(@{R}, 3) -> rd(@{R}.0),", "_ -> 0"),
        ("subpattern", "earlier"): (
            f"Tuple(@{R}, @Int) -> rd(@{R}.0)", ""),
        ("mbind", "earlier"): (
            f"@{TR} -> match @{TR}.0 {{ Tuple(@{S}, @Int) -> rd(@{S}.0) }}",
            ""),
    }[(position, fact)]
    arms = [arm, rest] if fact == "sibling" else [first, arm]
    body = (f"{pre}match @{T}.0 {{\n    "
            + "\n    ".join(a for a in arms if a) + "\n  }")
    go_req = f"@Int.0 {'!=' if eq else '=='} 3 || @Int.1 < 10"
    parts = [*COMPONENTS["small"].decls, "public data Wrap<T> { W(T) }",
             _fn("obs", "@Int", "@Int", "@Int.0"),
             _fn("rd", f"@{S}", "@Int",
                 f"match @{S}.0 {{ {sh.arms.format(C='Int')} }}"),
             _fn("inner", param, "@Int", body).replace(
                 "requires(true)", f"requires({req})"),
             _fn("go", "@Int, @Int", "@Int", call, public=True).replace(
                 "requires(true)", f"requires({go_req})")]
    return "\n\n".join(parts) + "\n", arm


@pytest.mark.parametrize(
    ("position", "fact", "source", "shape", "twin"), ARM_CELLS,
    ids=["-".join(("arm", p, f, s, sh, "twin" if t else "proved"))
         for p, f, s, sh, t in ARM_CELLS])
def test_a_component_given_by_the_arms_fact(
        position: str, fact: str, source: str, shape: str,
        twin: bool) -> None:
    """P4 where the arm's fact gives the component `Small`; its twin, where
    the fact gives nothing, refused at a value the arm takes (P1, P2, P3)."""
    source_text, arm = _arm_program(position, fact, source, shape, twin)
    assert pipeline.check(source_text, file=FILE).ok
    verified = _verify(source_text)
    rows = _rows(verified, _line(source_text, arm))
    why = _describe(verified, rows)
    statuses = {o.status for o in rows}
    codes = {d.error_code for d in verified.diagnostics}
    assert not codes & {"E541", "W004"}, why
    # A value the arm takes: the sibling `3` (a sibling literal) or not.
    sibling = 3 if fact == "sibling" else 5
    ran = pipeline.run(source_text, "go", [50 if twin else 3, sibling],
                       file=FILE)
    assert ran.trap is None, str(ran.trap).splitlines()[0]
    if not twin:
        assert ran.value == 3
        assert not verified.errors and not verified.warnings, why
        assert rows and statuses == {"verified"}, why
        return
    assert ran.value == 50
    assert not verified.ok and "E505" in codes, why
    assert "violated" in statuses and "verified" not in statuses, why


# =====================================================================
# A value written in place, at every position a construction puts it
# (#1943)
# =====================================================================
#
# The rule (spec §2.6.4): what the verifier decides of a value written in
# place does not depend on how many constructors enclose it or on which
# container it goes into.  A value is written at the end of a PATH of step
# kinds, each a position a construction puts a value at (the step kinds of
# the obligation table's paths, `_refined_paths`): a `Tuple`'s component, a
# data constructor's field (`Option`'s `Some` and a user `Wrap`'s `W`), an
# array element, a `Map` key, a `Map` value and a `Set` element.  Every path
# of one and two steps is crossed, and fourteen of three (each step kind
# innermost below `Tuple`-of-`Map`-value and `Map`-value-of-`Option`).  The path's
# construction stands at a `let`, a call argument and a function's return,
# and the value at its end is:
#
# * a literal the component type admits (`3` at `Small`, `3` at `Nat`,
#   `Green` at `NotRed`): proved, the program verifies with no error and no
#   warning at the value, and the run completes;
# * a literal it refutes (`10`, `-1`, `Red`): refused (`E505`, `E503`), no
#   record of it `verified`, and the run stops at the value's check (a
#   `NotRed` has no run-time check at a store, so its run may complete);
# * `@Int.0` under a precondition that implies the component type (the
#   function is called only where it holds): proved, as the literal;
# * `@Int.0` under the precondition negated (the soundness twin): refused,
#   never proved, and the run at a value the precondition admits stops.
#
# The value's records are the `refine_bind` and `nat_bind` records on its
# line.  A `Nat` literal is a `Nat` already, so its cell has no row.  An
# array cannot be a `Map`'s value, and a `Map`'s key and a `Set`'s element are
# a primitive or a refinement of one, so no composite and no `NotRed`
# (`E135`): those cells assert the checker's refusal (`_inplace_front`).

#: Step kind -> (the type over the inner type, the construction over the
#: inner value, the obligation table's step kind it is).
INPLACE_STEPS: dict[str, tuple[str, str, str]] = {
    "tuple": ("Tuple<{T}, Int>", "Tuple({e}, 0)", "tuple component"),
    "option": ("Option<{T}>", "Some({e})", "constructor field"),
    "data": ("Wrap<{T}>", "W({e})", "constructor field"),
    "array": ("Array<{T}>", "[{e}]", "array element"),
    "map_key": ("Map<{T}, Int>", "map_insert(map_new(), {e}, 1)", "map key"),
    "map_value": ("Map<Int, {T}>", "map_insert(map_new(), 1, {e})",
                  "map value"),
    "set": ("Set<{T}>", "set_add(set_new(), {e})", "set element"),
    "future": ("Future<{T}>", "async({e})", "future value"),
}


@dataclass(frozen=True)
class InPlaceComponent:
    name: str
    decls: str
    #: A literal the type admits, and one it refutes.
    admitted: str
    refuted: str
    #: A precondition over `@Int.0` implying the type, its negation, and an
    #: argument the negation admits; None where no `@Int` reaches the type.
    condition: str | None
    negated: str | None
    breaking: int
    #: The record's refusal code.
    code: str


INPLACE_COMPONENTS = {
    "small": InPlaceComponent(
        "Small", "type Small = { @Int | @Int.0 < 10 };\n\n", "3", "10",
        "@Int.0 < 5", "@Int.0 >= 5", 50, "E505"),
    "nat": InPlaceComponent("Nat", "", "3", "-1", "@Int.0 >= 0",
                            "@Int.0 < 0", -5, "E503"),
    "notred": InPlaceComponent(
        "NotRed", "private data Color { Red, Green, Blue }\n\n"
        "type NotRed = { @Color | @Color.0 != Red };\n\n",
        "Green", "Red", None, None, 0, "E505"),
}
INPLACE_POSITIONS = ("let", "call", "return")
INPLACE_VALUES = ("literal", "refuted", "path", "negated")
INPLACE_PATHS: list[tuple[str, ...]] = [
    *((step,) for step in INPLACE_STEPS),
    *itertools.product(INPLACE_STEPS, INPLACE_STEPS),
    *((outer, middle, step) for step in INPLACE_STEPS
      for outer, middle in (("tuple", "map_value"), ("map_value", "option"))),
]
INPLACE_CELLS = [
    (path, comp, value, position)
    for path in INPLACE_PATHS for comp in INPLACE_COMPONENTS
    for value in INPLACE_VALUES for position in INPLACE_POSITIONS
    if INPLACE_COMPONENTS[comp].condition is not None
    or value in ("literal", "refuted")]


def _inplace_front(path: tuple[str, ...], comp: str) -> str | None:
    """`E135` where an array is a `Map`'s value, or a `Map`'s key or a
    `Set`'s element is no primitive nor a refinement of one; None
    otherwise."""
    for outer, inner in itertools.pairwise((*path, comp)):
        if outer in ("map_key", "set") and inner not in ("small", "nat"):
            return "E135"
        if outer == "map_value" and inner == "array":
            return "E135"
    return None


def _inplace_program(path: tuple[str, ...], comp: str, value: str,
                     position: str) -> tuple[str, str]:
    """The cell's program and the line its value is written on."""
    c = INPLACE_COMPONENTS[comp]
    ty = c.name
    val = {"literal": c.admitted, "refuted": c.refuted}.get(value, "@Int.0")
    for step in reversed(path):
        form, build, _kind = INPLACE_STEPS[step]
        ty, val = form.format(T=ty), build.format(e=val)
    req = {"path": c.condition, "negated": c.negated}.get(value) or "true"
    parts = [c.decls + "public data Wrap<T> { W(T) }",
             _fn("take", f"@{ty}", "@Int", "0")]
    if position == "let":
        line, body = f"let @{ty} = {val};", f"let @{ty} = {val};\n  1"
    elif position == "call":
        line = body = f"take({val})"
    else:
        line, body = val, "take(mk(@Int.0))"
        parts.append(_fn("mk", "@Int", f"@{ty}", val).replace(
            "requires(true)", f"requires({req})"))
    parts.append(_fn("f", "@Int", "@Int", body).replace(
        "requires(true)", f"requires({req})"))
    parts.append(_fn("go", "@Int", "@Int",
                     f"if {req} then {{ f(@Int.0) }} else {{ 0 }}",
                     public=True))
    return _performing("\n\n".join(parts) + "\n"), line


@pytest.mark.parametrize(
    ("path", "comp", "value", "position"), INPLACE_CELLS,
    ids=["-".join(("inplace", "/".join(p), c, v, pos))
         for p, c, v, pos in INPLACE_CELLS])
def test_a_value_written_in_place_is_decided(
        path: tuple[str, ...], comp: str, value: str, position: str) -> None:
    """A provable value is proved and a refutable one refused, at every path
    and position; a value proved under a precondition is refused under its
    negation, and the run at a value that breaks the type stops."""
    source, line = _inplace_program(path, comp, value, position)
    front = _inplace_front(path, comp)
    checked = pipeline.check(source, file=FILE)
    if front is not None:
        assert sorted({d.error_code for d in checked.errors}) == [front]
        return
    assert checked.ok, [(d.error_code, d.description[:80])
                        for d in checked.errors]
    c = INPLACE_COMPONENTS[comp]
    verified = _verify(source)
    at = _line(source, line)
    rows = _rows(verified, at)
    why = _describe(verified, rows)
    statuses = {o.status for o in rows}
    codes = {d.error_code for d in verified.diagnostics}
    assert not codes & {"E541", "W004"}, why
    if value in ("literal", "path"):
        assert not verified.errors, why
        assert not [w for w in verified.warnings if w.location.line == at], why
        # A `Nat` literal is a `Nat`: nothing narrows, so it has no row.
        if not (comp == "nat" and value == "literal"):
            assert rows and statuses == {"verified"}, why
        ran = _run(source, 3)
        assert ran.trap is None, str(ran.trap).splitlines()[0]
        return
    assert "violated" in statuses and "verified" not in statuses, why
    assert c.code in codes, why
    ran = _run(source, 3 if value == "refuted" else c.breaking)
    if ran.trap is None:
        # A data type's refinement is read by no check at a store.
        assert comp == "notred", why
    else:
        assert ran.trap.kind in ("contract_violation", "nat_guard"), (
            str(ran.trap), why)
