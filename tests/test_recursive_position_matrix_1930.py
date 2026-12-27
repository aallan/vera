"""A narrowing into a recursive data type is never all Tier 1 in silence
below its first level: the class instrument for #1930's obligation half.

THE CLASS.  A value whose own type does not state a refinement (a
`Chain<Int>`) is given a recursive data type that does (`Chain<Small>`,
with `type Small = { @Int | @Int.0 < 10 }`).  The obligation table walked the
target type below the head and cut the walk at a type it had already seen,
so a recursive position (the tail) had no row whatever the source's type
there: a value whose second link broke `Small` was proved at Tier 1 and
delivered to a reader whose postcondition read it.  Every such position is
now a row, holding the component to the data type whole (spec §2.6.4).

THE MATRIX.  A generated program per cell (`_program`), crossing:

* the site (8): a `let`, a `match` binder, a destructuring `let`, a call
  argument, a return, a constructor field, an array element and a `State`
  store;
* the shape (7): a non-generic declaration (`direct`, which is its own type,
  so only a construction narrows into it), a generic `Chain<T>`, recursion
  through a `Tuple` field, through an `Option` field, through an `Array`
  field, mutual recursion through a second type, and a tree with two
  recursive fields (read down the right spine);
* what the target states at the element (3): a refined `Int` (`Small`), a
  `Nat`, a refinement over a data type (`NotRed`);
* the depth of the offending element (3): the first level, the second (the
  first below the recursive position), and the third;
* the source (5): a construction written in place, a slot of the unrefined
  type, a call's result of the unrefined type, and the two forwarding
  controls, a parameter and a call's result already of the target type,
  which hold no offending element and so cross no depth.

The value has three elements, the offending one (the argument) at the cell's
depth and a satisfying literal at the others; the reader `rd`, typed at the
target, reads the element at that depth and states the element's refinement
as its postcondition, so its run-time check stops a run that delivers the
offending element to it.

THE ORACLE, asserted per cell:

* P1, no silent delivery: where `vera verify` (reconciled) reports every
  `refine_bind` and `nat_bind` row on the narrowing's line `verified` and no
  diagnostic there, the run at the offending argument does not stop on
  `rd`'s postcondition.
* P2, the accounts agree: no `E541` and no `W004`.
* P3, the forwarding controls are proved and clean: every row on the
  narrowing's line is `verified`, no diagnostic stands in the function that
  narrows, and the table lists no row held to a data type (the recursive
  position's row) anywhere in the program.
* The generator's own check: the program type-checks and compiles, and the
  run at the satisfying argument returns the satisfying observation, so a
  cell written wrongly fails rather than passing vacuously.

A cell that names no narrowing is not generated and is listed with its
reason (`NOT_A_CELL`): the `direct` shape has no unrefined type, so its
slot and call sources are a value of the target type already (the
forwarding controls cover them).

THE DEFINITION'S TWO AXES (slice B of #1930, spec §2.6.4: a value meets a
recursive data type exactly when its own level meets what the type states
there and each recursive component meets the type).

* Earning (`test_a_construction_earns_its_type_where_each_level_does`):
  the sites, shapes and elements above, crossed with a construction of
  literals in place or bound by a `let`, every element satisfying or the
  one at depth 1, 2 or 3 offending.  A valid one is never refused and,
  bound by a `let` at a shape whose levels are whole, is proved; an
  offending one is never all Tier 1 in silence and its run stops.
* Reading (`test_a_binder_reads_the_level_its_type_states`): a function
  typed at the target takes one, two or three constructors off its
  parameter, by `match` arms or destructuring `let`s, and uses the node it
  reaches (passed to a reader, matched again, passed to its own recursion,
  read in a closure, read after the `match`, returned); its postcondition
  is the refinement of that node's head.  It is proved, save the cells
  `_read_known` names (strict expected failures, with why), and in a twin
  whose element type is the source's no reader of an element is proved.
"""

from __future__ import annotations

import itertools
from dataclasses import dataclass

import pytest

from vera.obligations import table as obligation_table
from vera.types import AdtType

from tests import pipeline

pytestmark = pytest.mark.matrix(
    decides=["vera/obligations/table.py", "vera/verifier.py", "vera/smt.py"])

FILE = "recursive_position_matrix_1930.vera"
MARK = "-- narrowing"


@dataclass(frozen=True)
class Component:
    #: The element type the target states, and the source's element type.
    target: str
    source: str
    #: A satisfying element, written as a literal.
    good: str
    #: The arguments that make the element offend and satisfy.
    bad_arg: int
    good_arg: int
    #: The reader's observation of an element bound at `source` (a binder
    #: at the field's own type would check the element itself, at the
    #: binder: the reader reads the element as `second` in #1930 does), its
    #: postcondition, and the observation at the satisfying argument.
    observe: str
    post: str
    seen: int


COMPONENTS = {
    "small": Component("Small", "Int", "5", 50, 5, "@Int.0",
                       "@Int.result < 10", 5),
    "nat": Component("Nat", "Int", "5", -5, 5, "@Int.0",
                     "@Int.result >= 0", 5),
    "notred": Component("NotRed", "Color", "Green", 50, 5,
                        "match @Color.0 { Red -> 0, Green -> 1 }",
                        "@Int.result == 1", 1),
}


@dataclass(frozen=True)
class Shape:
    #: The declarations, with `{E}` for the direct shape's element type.
    decls: str
    #: The type over an element type.
    form: str
    generic: bool


SHAPES = {
    "direct": Shape("""\
private data Direct {{
  DLink({E}, Direct),
  DEnd
}}
""", "Direct", False),
    "chain": Shape("""\
private data Chain<T> {
  Link(T, Chain<T>),
  End
}
""", "Chain<{E}>", True),
    "tuple": Shape("""\
private data TChain<T> {
  TLink(Tuple<T, TChain<T>>),
  TEnd
}
""", "TChain<{E}>", True),
    "option": Shape("""\
private data OChain<T> {
  OLink(T, Option<OChain<T>>),
  OEnd
}
""", "OChain<{E}>", True),
    "array": Shape("""\
private data AChain<T> {
  ALink(T, Array<AChain<T>>),
  AEnd
}
""", "AChain<{E}>", True),
    "mutual": Shape("""\
private data MA<T> {
  MCons(T, MB<T>),
  MNil
}

private data MB<T> {
  MWrap(MA<T>)
}
""", "MA<{E}>", True),
    "tree": Shape("""\
private data Tree<T> {
  Node(Tree<T>, T, Tree<T>),
  Leaf
}
""", "Tree<{E}>", True),
}


def _build(shape: str, elems: list[str]) -> str:
    """The shape's value holding *elems* from the head down."""
    out = {"direct": "DEnd", "chain": "End", "tuple": "TEnd", "option": "OEnd",
           "array": "AEnd", "mutual": "MNil", "tree": "Leaf"}[shape]
    for e in reversed(elems):
        out = {
            "direct": f"DLink({e}, {out})",
            "chain": f"Link({e}, {out})",
            "tuple": f"TLink(Tuple({e}, {out}))",
            "option": f"OLink({e}, Some({out}))",
            "array": f"ALink({e}, [{out}])",
            "mutual": f"MCons({e}, MWrap({out}))",
            "tree": f"Node(Leaf, {e}, {out})",
        }[shape]
    return out


def _nil(shape: str) -> str:
    return {"direct": "DEnd", "chain": "End", "tuple": "TEnd", "option": "OEnd",
            "array": "AEnd", "mutual": "MNil", "tree": "Leaf"}[shape]


def _reader(shape: str, ty: str, el: str, observe: str, depth: int) -> str:
    """`rd`'s body: the element at *depth*, read through one `match` per
    level, each binding the level's element and the next node (the most
    recent binding of the node's type, so `@T.0` at every level)."""
    node = f"@{ty}.0"

    def level(k: int) -> str:
        inner = observe if k == depth else level(k + 1)
        if shape in ("direct", "chain"):
            ctor, nil = (("DLink", "DEnd") if shape == "direct"
                         else ("Link", "End"))
            return (f"match {node} {{ {ctor}(@{el}, @{ty}) -> {inner}, "
                    f"{nil} -> 0 }}")
        if shape == "tuple":
            return (f"match {node} {{ TLink(Tuple(@{el}, @{ty})) -> {inner}, "
                    "TEnd -> 0 }")
        if shape == "option":
            if k == depth:
                return (f"match {node} {{ OLink(@{el}, @Option<{ty}>) -> "
                        f"{inner}, OEnd -> 0 }}")
            return (f"match {node} {{ OLink(@{el}, Some(@{ty})) -> {inner}, "
                    f"OLink(@{el}, None) -> 0, OEnd -> 0 }}")
        if shape == "array":
            # An index has its bound checked first.
            arr = f"@Array<{ty}>.0"
            if k == depth:
                return (f"match {node} {{ ALink(@{el}, @Array<{ty}>) -> "
                        f"{inner}, AEnd -> 0 }}")
            nxt = level(k + 1).replace(node, f"{arr}[0]", 1)
            return (f"match {node} {{ ALink(@{el}, @Array<{ty}>) -> "
                    f"if array_length({arr}) > 0 then {{ {nxt} }} "
                    "else { 0 }, AEnd -> 0 }")
        if shape == "mutual":
            other = ty.replace("MA<", "MB<", 1)
            return (f"match {node} {{ MCons(@{el}, @{other}) -> "
                    f"match @{other}.0 {{ MWrap(@{ty}) -> {inner} }}, "
                    "MNil -> 0 }") if k < depth else (
                f"match {node} {{ MCons(@{el}, @{other}) -> {inner}, "
                "MNil -> 0 }")
        assert shape == "tree"
        return (f"match {node} {{ Node(@{ty}, @{el}, @{ty}) -> {inner}, "
                "Leaf -> 0 }")
    return level(1)


SITES = ("let", "match", "destructure", "argument", "return", "field",
         "element", "store")
SOURCES = ("inplace", "slot", "call", "fwd_param", "fwd_call")
CONTROLS = ("fwd_param", "fwd_call")
#: The earning axis's sources (#1930): a construction of literals written
#: in place or bound by a `let`, all satisfying or one offending.
EARN_SOURCES = ("valid", "valid_slot", "badlit", "badlit_slot")
#: An offending element written as a constant, per component.
BAD_LITERALS = {"small": "50", "nat": "0 - 5", "notred": "Red"}


@dataclass(frozen=True)
class Cell:
    site: str
    shape: str
    component: str
    depth: int
    source: str

    @property
    def id(self) -> str:
        return (f"{self.site}-{self.shape}-{self.component}-d{self.depth}"
                f"-{self.source}")


#: The crossings that name no narrowing, with why.
NOT_A_CELL = {
    ("direct", "slot"): (
        "a non-generic declaration is its own type: a slot of it is a value "
        "of the target type already (the forwarding control)"),
    ("direct", "call"): (
        "a non-generic declaration is its own type: a call's result of it "
        "is a value of the target type already (the forwarding control)"),
}


def _fn(name: str, params: str, ret: str, body: str,
        post: str = "true") -> str:
    return (f"private fn {name}({params} -> {ret})\n  requires(true)\n"
            f"  ensures({post})\n  effects(pure)\n{{\n{body}\n}}\n")


def _program(cell: Cell) -> tuple[str, str]:
    """The cell's program, and the name of the function that narrows."""
    comp = COMPONENTS[cell.component]
    shape = SHAPES[cell.shape]
    control = cell.source in CONTROLS
    decls = [
        "type Small = { @Int | @Int.0 < 10 };",
        "private data Color { Red, Green }",
        "type NotRed = { @Color | @Color.0 != Red };",
    ]
    if shape.generic:
        decls.append(shape.decls)
        tgt = shape.form.format(E=comp.target)
        src_ty = shape.form.format(E=comp.source)
    else:
        decls.append(shape.decls.format(E=comp.target))
        tgt = src_ty = "Direct"
    fns = [_fn("pick", "@Int", "@Color",
               "  if @Int.0 == 50 then { Red } else { Green }")]
    bad = "pick(@Int.0)" if cell.component == "notred" else "@Int.0"
    if cell.source in EARN_SOURCES:
        # The earning axis (#1930): a construction of literals, every one
        # satisfying (`valid`) or the one at the cell's depth offending.
        bad = BAD_LITERALS[cell.component]
    elems = [comp.good] * 3
    if not control and not cell.source.startswith("valid"):
        elems[cell.depth - 1] = bad
    built = _build(cell.shape, elems)
    good_built = _build(cell.shape, [comp.good] * 3)
    # The reader, typed at the target; the array shape reads each level
    # through a helper, so an index has its bound in hand.
    depth = 1 if control else cell.depth
    reader = "  " + _reader(cell.shape, tgt, comp.source, comp.observe, depth)
    fns.append(_fn("rd", f"@{tgt}", "@Int", reader, comp.post))

    # The source: the value expression *v* of the source's type, set up by
    # *pre* (statements in the narrowing function) and *extra* functions.
    pre: list[str] = []
    params = "@Int"
    if cell.source in ("inplace", "valid", "badlit"):
        v = built
    elif cell.source in ("slot", "valid_slot", "badlit_slot"):
        pre.append(f"  let @{src_ty} = {built};")
        v = f"@{src_ty}.0"
    elif cell.source == "call":
        fns.append(_fn("src", "@Int", f"@{src_ty}", f"  {built}"))
        v = "src(@Int.0)"
    elif cell.source == "fwd_param":
        params = f"@{tgt}"
        v = f"@{tgt}.0"
    else:
        fns.append(_fn("tgt", "@Int", f"@{tgt}", f"  {good_built}"))
        v = "tgt(@Int.0)"

    # The site, on one line marked `MARK`: the value *v* given the target.
    if cell.site == "let":
        stmts = [f"  let @{tgt} = {v}; {MARK}", f"  rd(@{tgt}.0)"]
    elif cell.site == "match":
        stmts = [f"  match Some({v}) {{ Some(@{tgt}) -> rd(@{tgt}.0), "
                 f"None -> 0 }} {MARK}"]
    elif cell.site == "destructure":
        stmts = [f"  let Tuple<@Int, @{tgt}> = Tuple(0, {v}); {MARK}",
                 f"  rd(@{tgt}.0)"]
    elif cell.site == "argument":
        stmts = [f"  rd({v}) {MARK}"]
    elif cell.site == "field":
        stmts = [f"  let @Option<{tgt}> = Some({v}); {MARK}",
                 f"  match @Option<{tgt}>.0 {{ Some(@{tgt}) -> rd(@{tgt}.0), "
                 "None -> 0 }"]
    elif cell.site == "element":
        stmts = [f"  let @Array<{tgt}> = [{v}]; {MARK}",
                 f"  rd(@Array<{tgt}>.0[0])"]
    elif cell.site == "store":
        stmts = [f"  handle[State<{tgt}>](@{tgt} = {_nil(cell.shape)}) {{",
                 f"    get(@Unit) -> {{ resume(@{tgt}.0) }},",
                 f"    put(@{tgt}) -> {{ resume(()) }}",
                 "  } in {",
                 f"    put({v}); {MARK}",
                 "    rd(get(()))",
                 "  }"]
    else:
        assert cell.site == "return"
        stmts = [f"  {v} {MARK}"]
    body = "\n".join(pre + stmts)
    # The function that narrows: `mk` for a return, `fwd` where the source
    # is a parameter of the target type, else `go` itself.
    if cell.site == "return":
        narrow_fn = "mk"
        fns.append(_fn("mk", params, f"@{tgt}", body))
        go_body = ("  rd(mk(@Int.0))" if params == "@Int"
                   else f"  rd(mk({good_built}))")
    elif params != "@Int":
        narrow_fn = "fwd"
        fns.append(_fn("fwd", params, "@Int", body))
        go_body = f"  fwd({good_built})"
    else:
        narrow_fn = "go"
        go_body = body
    go = ("public fn go(@Int -> @Int)\n  requires(true)\n"
          f"  ensures(true)\n  effects(pure)\n{{\n{go_body}\n}}\n")
    return "\n".join(decls) + "\n" + "\n".join(fns) + "\n" + go, narrow_fn


def _cells() -> list[Cell]:
    cells = []
    for site, shape, comp, source in itertools.product(
            SITES, SHAPES, COMPONENTS, SOURCES):
        if (shape, source) in NOT_A_CELL:
            continue
        for depth in ((1,) if source in CONTROLS else (1, 2, 3)):
            cells.append(Cell(site, shape, comp, depth, source))
    return cells


CELLS = _cells()


def _line(source: str) -> int:
    return next(i for i, ln in enumerate(source.splitlines(), 1)
                if ln.rstrip().endswith(MARK))


def _fn_lines(source: str, name: str) -> range:
    lines = source.splitlines()
    start = next(i for i, ln in enumerate(lines, 1)
                 if ln.startswith(("private fn ", "public fn "))
                 and f" {name}(" in ln)
    end = next(i for i, ln in enumerate(lines[start:], start + 1)
               if ln == "}")
    return range(start, end + 1)


def _delivered(trap: object) -> bool:
    """Whether a run stopped on `rd`'s postcondition: the offending element
    reached the reader at the target type."""
    text = str(trap)
    return "Postcondition" in text and "rd(" in text


@pytest.mark.parametrize("cell", CELLS, ids=[c.id for c in CELLS])
def test_a_recursive_position_is_never_silent(cell: Cell) -> None:
    source, narrow_fn = _program(cell)
    comp = COMPONENTS[cell.component]
    line = _line(source)
    verified = pipeline.verify(source, file=FILE, reconcile=True)
    assert verified.ran, (verified.diagnostics, source)
    compiled = pipeline.compile(source, file=FILE)
    good = pipeline.run(compiled, "go", [comp.good_arg])
    assert good.trap is None and good.value == comp.seen, (good.trap, source)
    codes = {d.error_code for d in verified.diagnostics}
    assert not codes & {"E541", "W004"}, codes
    # A return's value is the body whole: a record that discharges every
    # row of it at once stands at the body, so its lines are the site's.
    lines = (_fn_lines(source, narrow_fn) if cell.site == "return"
             else range(line, line + 1))
    rows = [o for o in verified.obligations
            if o.kind in ("refine_bind", "nat_bind") and o.line in lines]
    at_line = [d for d in verified.diagnostics if d.location.line in lines]
    silent = all(o.status == "verified" for o in rows) and not at_line
    if cell.source in CONTROLS:
        assert rows == [] or silent, ([(o.expr_text, o.status) for o in rows],
                                      at_line)
        span = _fn_lines(source, narrow_fn)
        assert not [d for d in verified.diagnostics
                    if d.location.line in span], verified.diagnostics
        table = obligation_table.build(pipeline.typed(source, file=FILE))
        assert not [r for r in table.rows if isinstance(r.target, AdtType)]
        return
    # The offending element stops the run: on `rd`'s postcondition, or
    # sooner on a check that reads it (a `Nat`'s composite walk).  A run
    # that returns would hide a reader whose own check went missing.
    bad = pipeline.run(compiled, "go", [comp.bad_arg])
    assert bad.trap is not None, (bad.value, source)
    assert not (silent and _delivered(bad.trap)), (
        f"narrowing at line {line} is all Tier 1 and silent, and the run "
        f"delivered the offending element: {bad.trap}\n{source}")


# ---------------------------------------------------------------------------
# The earning axis (#1930): a value built by constructors meets the type
# where each level written meets it.
# ---------------------------------------------------------------------------


def _earn_cells() -> list[Cell]:
    cells = []
    for site, shape, comp, source in itertools.product(
            SITES, SHAPES, COMPONENTS, EARN_SOURCES):
        for depth in ((1,) if source.startswith("valid") else (1, 2, 3)):
            cells.append(Cell(site, shape, comp, depth, source))
    return cells


EARN_CELLS = _earn_cells()

#: The shapes whose every recursive position a level states, so a valid
#: construction bound by a `let` earns its type at the narrowing: not the
#: `array` shape, whose recursive position is an element (a level there is
#: incomplete, and an incomplete level concludes nothing), nor `direct`,
#: which is its own type and has no narrowing.
EARNED_SHAPES = ("chain", "tuple", "option", "mutual", "tree")


@pytest.mark.parametrize("cell", EARN_CELLS, ids=[c.id for c in EARN_CELLS])
def test_a_construction_earns_its_type_where_each_level_does(
        cell: Cell) -> None:
    """THE EARNING AXIS.  A construction of literals given the target
    type, every element satisfying (`valid`, `valid_slot`) or the one at
    the cell's depth offending (`badlit`, `badlit_slot`).

    * E1, what the rule allows: a valid construction is never refused
      (no `violated` row at the site), and one bound by a `let` and given
      the type of a shape whose levels are whole is proved there, silent
      (red at main 4468a627: the tail's row was disclosed, `E506`, or a
      return's whole-value query refused, `E505`), save for a `Nat`
      element, whose row its composite check guards (Tier 3).
    * E2, what it forbids: an offending construction is never all Tier 1
      in silence at the site, and its run stops before a reader receives
      the offending element.
    * The accounts agree (no `E541`, no `W004`), and a valid run returns
      the satisfying observation."""
    source, narrow_fn = _program(cell)
    comp = COMPONENTS[cell.component]
    line = _line(source)
    verified = pipeline.verify(source, file=FILE, reconcile=True)
    assert verified.ran, (verified.diagnostics, source)
    codes = {d.error_code for d in verified.diagnostics}
    assert not codes & {"E541", "W004"}, codes
    lines = (_fn_lines(source, narrow_fn) if cell.site == "return"
             else range(line, line + 1))
    rows = [o for o in verified.obligations
            if o.kind in ("refine_bind", "nat_bind") and o.line in lines]
    at_line = [d for d in verified.diagnostics if d.location.line in lines]
    silent = all(o.status == "verified" for o in rows) and not at_line
    ran = pipeline.run(source, "go", [comp.good_arg], file=FILE)
    if cell.source.startswith("valid"):
        assert ran.trap is None and ran.value == comp.seen, (ran.trap, source)
        assert not [o for o in rows if o.status == "violated"], (
            [(o.expr_text, o.status) for o in rows], source)
        if (cell.source == "valid_slot" and cell.shape in EARNED_SHAPES
                and cell.component != "nat"):
            assert rows and silent, (
                [(o.expr_text, o.status, o.error_code) for o in rows],
                [d.error_code for d in at_line], source)
        return
    assert ran.trap is not None, (ran.value, source)
    # Over the function that builds and narrows it: a `direct` value is
    # its own type, so its offending field is refused where it is built,
    # a slot's `let`, not at the site that hands it on.
    span = _fn_lines(source, narrow_fn)
    built_rows = [o for o in verified.obligations
                  if o.kind in ("refine_bind", "nat_bind") and o.line in span]
    assert not (all(o.status == "verified" for o in built_rows)
                and not [d for d in verified.diagnostics
                         if d.location.line in span]), (
        f"an offending construction in `{narrow_fn}` is all Tier 1 and "
        f"silent\n{source}")


# ---------------------------------------------------------------------------
# The reading axis (#1930): a function reads, of a component of a recursive
# type it has bound out of a value of the type, the level the type states.
# ---------------------------------------------------------------------------

#: Where the tail, bound `level` constructors down, is used: passed to a
#: function that reads its head (`call`), matched again in place (`match`),
#: passed to the function's own recursive call (`recursive`), read inside a
#: closure (`closure`), bound out of the `match` by a `let` and read after
#: it (`after`), and returned at the type to a reader (`returned`).
USES = ("call", "match", "recursive", "closure", "after", "returned")
#: How each level is taken apart: a `match` arm's pattern, or a
#: destructuring `let` of the single-constructor carrier the recursion runs
#: through (the shapes that have one).
BINDS = ("match", "destructure")
DESTRUCTURABLE = ("tuple", "mutual")


@dataclass(frozen=True)
class ReadCell:
    shape: str
    component: str
    level: int
    use: str
    bind: str
    #: The twin whose element type is the source's (`Int`, `Color`), so no
    #: level states the refinement the postcondition asks.
    twin: bool

    @property
    def id(self) -> str:
        return (f"{self.shape}-{self.component}-l{self.level}-{self.use}"
                f"-{self.bind}{'-twin' if self.twin else ''}")


def _descend(shape: str, ty: str, el: str, target: str, levels: int,
             inner: str, other: str, bind: str) -> str:
    """An expression that takes *levels* constructors off `@{ty}.0`, each
    binding the next node as the most recent `{ty}` (so `@{ty}.0` names it
    in *inner*), with *other* on every arm that does not go down."""
    if levels == 0:
        return inner
    nxt = _descend(shape, ty, el, target, levels - 1, inner, other, bind)
    node = f"@{ty}.0"
    if shape in ("direct", "chain"):
        ctor, nil = ("DLink", "DEnd") if shape == "direct" else ("Link", "End")
        return f"match {node} {{ {ctor}(@{el}, @{ty}) -> {nxt}, {nil} -> {other} }}"
    if shape == "tuple":
        if bind == "destructure":
            tup = f"Tuple<{target}, {ty}>"
            return (f"match {node} {{ TLink(@{tup}) -> {{ let Tuple<@{el}, "
                    f"@{ty}> = @{tup}.0; {nxt} }}, TEnd -> {other} }}")
        return (f"match {node} {{ TLink(Tuple(@{el}, @{ty})) -> {nxt}, "
                f"TEnd -> {other} }}")
    if shape == "option":
        return (f"match {node} {{ OLink(@{el}, Some(@{ty})) -> {nxt}, "
                f"OLink(@{el}, None) -> {other}, OEnd -> {other} }}")
    if shape == "array":
        arr = f"@Array<{ty}>.0"
        return (f"match {node} {{ ALink(@{el}, @Array<{ty}>) -> "
                f"if array_length({arr}) > 0 then {{ let @{ty} = {arr}[0]; "
                f"{nxt} }} else {{ {other} }}, AEnd -> {other} }}")
    if shape == "mutual":
        mb = ty.replace("MA<", "MB<", 1)
        if bind == "destructure":
            return (f"match {node} {{ MCons(@{el}, @{mb}) -> {{ let MWrap<"
                    f"@{ty}> = @{mb}.0; {nxt} }}, MNil -> {other} }}")
        return (f"match {node} {{ MCons(@{el}, @{mb}) -> match @{mb}.0 {{ "
                f"MWrap(@{ty}) -> {nxt} }}, MNil -> {other} }}")
    assert shape == "tree"
    return (f"match {node} {{ Node(@{ty}, @{el}, @{ty}) -> {nxt}, "
            f"Leaf -> {other} }}")


def _read_cells() -> list[ReadCell]:
    return [ReadCell(shape, comp, level, use, bind, twin)
            for shape, comp, level, use, bind, twin in itertools.product(
                SHAPES, COMPONENTS, (1, 2, 3), USES, BINDS, (False, True))
            if bind == "match" or shape in DESTRUCTURABLE]


READ_CELLS = _read_cells()


def _read_program(cell: ReadCell) -> str:
    """`f` takes `level` constructors off its parameter and uses the node
    it reaches as the cell says, its postcondition the element refinement
    of that node's head; `go` builds a value whose head element at that
    depth is the argument and hands it to `f`."""
    comp = COMPONENTS[cell.component]
    shape = SHAPES[cell.shape]
    elem = comp.source if cell.twin else comp.target
    decls = [
        "type Small = { @Int | @Int.0 < 10 };",
        "private data Color { Red, Green }",
        "type NotRed = { @Color | @Color.0 != Red };",
    ]
    if shape.generic:
        decls.append(shape.decls)
        ty = shape.form.format(E=elem)
    else:
        decls.append(shape.decls.format(E=elem))
        ty = "Direct"
    el = comp.source
    seen = str(comp.seen)
    rd1 = "  " + _reader(cell.shape, ty, el, comp.observe, 1)
    fns = [_fn("pick", "@Int", "@Color",
               "  if @Int.0 == 50 then { Red } else { Green }"),
           _fn("rd1", f"@{ty}", "@Int", rd1, comp.post)]
    node = f"@{ty}.0"
    if cell.use == "call":
        inner = f"rd1({node})"
    elif cell.use == "match":
        inner = _reader(cell.shape, ty, el, comp.observe, 1).replace(
            f"{_nil(cell.shape)} -> 0", f"{_nil(cell.shape)} -> {seen}")
    elif cell.use == "recursive":
        inner = f"f({node})"
    elif cell.use == "closure":
        inner = (f"apply_fn(fn(@Unit -> @Int) effects(pure) {{ rd1({node}) }}"
                 ", ())")
    else:
        inner = node
    if cell.use in ("after", "returned"):
        nil = _nil(cell.shape)
        down = _descend(cell.shape, ty, el, elem, cell.level, inner, nil,
                        cell.bind)
        if cell.use == "after":
            body = f"  let @{ty} = {down};\n  rd1(@{ty}.0)"
        else:
            fns.append(_fn("tl", f"@{ty}", f"@{ty}", f"  {down}"))
            body = f"  rd1(tl(@{ty}.0))"
    else:
        body = "  " + _descend(cell.shape, ty, el, elem, cell.level, inner,
                               seen, cell.bind)
    head = (f"private fn f(@{ty} -> @Int)\n  requires(true)\n"
            f"  ensures({comp.post})\n")
    if cell.use == "recursive":
        head += f"  decreases(@{ty}.0)\n"
    fns.append(head + f"  effects(pure)\n{{\n{body}\n}}\n")
    bad = "pick(@Int.0)" if cell.component == "notred" else "@Int.0"
    elems = [comp.good] * 4
    elems[cell.level] = bad
    go = (f"public fn go(@Int -> @Int)\n  requires(true)\n  ensures(true)\n"
          f"  effects(pure)\n{{\n  f({_build(cell.shape, elems)})\n}}\n")
    return "\n".join(decls) + "\n" + "\n".join(fns) + "\n" + go


def _read_known(cell: ReadCell) -> str | None:
    """Why a reading cell's `f` is not proved, where the reading does not
    reach it (strict expected failures, so a change that reaches one
    shows); None for a cell the rule proves."""
    if cell.twin:
        return None
    if cell.shape == "array" and cell.use != "returned":
        return ("the node is an array element, read by an index and bound "
                "by a `let`, which no pattern binds: nothing reads its level "
                "(a node returned at the type holds the return type's facts)")
    if cell.use == "closure":
        return ("the closure's result is `apply_fn`'s, which the solver "
                "holds as a stand-in, whatever the closure reads")
    return None


def _read_param(cell: ReadCell) -> object:
    reason = _read_known(cell)
    marks = [pytest.mark.xfail(strict=True, reason=reason)] if reason else []
    return pytest.param(cell, id=cell.id, marks=marks)


@pytest.mark.parametrize("cell", [_read_param(c) for c in READ_CELLS])
def test_a_binder_reads_the_level_its_type_states(cell: ReadCell) -> None:
    """THE READING AXIS.  `f`, typed at the target, takes `level`
    constructors off its parameter by `match` arms or destructuring `let`s
    and uses the node it reaches; its postcondition is the refinement of
    that node's head element, one level below what its own type states of
    its parameter.

    * R1, what the rule allows: `f`'s postcondition is proved (red at main
      4468a627 where the node is passed on or read again: the binder held
      `refines_K` of it and read no level).
    * R2, what it forbids: in the twin, whose element type is the source's,
      no reader's postcondition about an element is proved (`rd1`'s, and
      `f`'s where it reads the element in place).
    * The runs: at the satisfying argument `go` returns the satisfying
      observation, and at the offending one it stops, or returns the
      satisfying observation where `f` reads no element (a recursion that
      reaches its base case)."""
    source = _read_program(cell)
    comp = COMPONENTS[cell.component]
    verified = pipeline.verify(source, file=FILE, reconcile=True)
    assert verified.ran, (verified.diagnostics, source)
    codes = {d.error_code for d in verified.diagnostics}
    assert not codes & {"E541", "W004"}, codes
    ensures = {o.fn_name: o.status for o in verified.obligations
               if o.kind == "ensures"}
    compiled = pipeline.compile(source, file=FILE)
    good = pipeline.run(compiled, "go", [comp.good_arg])
    assert good.trap is None and good.value == comp.seen, (good.trap, source)
    bad = pipeline.run(compiled, "go", [comp.bad_arg])
    assert bad.trap is not None or bad.value == comp.seen, (bad.value, source)
    if cell.twin:
        assert ensures["rd1"] != "verified", (ensures, source)
        if cell.use == "match":
            assert ensures["f"] != "verified", (ensures, source)
        return
    assert ensures["f"] == "verified", (ensures, source)
    if cell.component == "notred" and cell.use in (
            "call", "recursive", "after"):
        # #1731: proved since the walk states one level; a false `ensures`
        # beside it is still not, so nothing contradicts itself there.
        clause = f"  ensures({comp.post})\n"
        head, mark, rest = source.partition("private fn f(")
        assert mark and clause in rest
        false = head + mark + rest.replace(
            clause, clause + "  ensures(false)\n", 1)
        beside = [o.status for o in pipeline.verify(
            false, file=FILE).obligations
            if o.fn_name == "f" and o.kind == "ensures"]
        assert beside[0] == "verified" and beside[1] != "verified", (
            beside, false)
