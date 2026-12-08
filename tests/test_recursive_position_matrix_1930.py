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
  first below the recursive position), and the third (past
  `_RECURSIVE_UNFOLDING`'s one level);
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
"""

from __future__ import annotations

import itertools
from dataclasses import dataclass

import pytest

from vera.obligations import table as obligation_table
from vera.types import AdtType

from tests import pipeline

pytestmark = pytest.mark.matrix(
    decides=["vera/obligations/table.py", "vera/verifier.py"])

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
    elems = [comp.good] * 3
    if not control:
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
    if cell.source == "inplace":
        v = built
    elif cell.source == "slot":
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
