"""A composite value's `Int` component coerced to a `Nat` component traps.

The checker admits a value whose type has an `Int` component at a position
whose type has a `Nat` there (`Option<Int>` at an `Option<Nat>` formal, an
array literal of `Wrap<Int>` under an `Array<Wrap<Nat>>` binding, a pattern
binder declared `Tuple<Int, Nat>` over a `Tuple<Int, Int>` field, ...), and
records the target type on the coerced node alone.  Nothing obligates the
component, so code generation is the one thing between a negative `Int` and
a `@Nat` slot: #1542's shape, #1695's line.  One rule decides every such
site off the typed program (`vera/narrowing.py`'s differing tree, applied by
`vera/wasm/coercion.py`):

* a construction hands each child its component of the target, and a scalar
  child the checker did not type at `Nat` itself is guarded where it is
  stored, with the guard a scalar narrowing has;
* an opaque value (a slot, a call's result, an index, a `match` or `if`
  result) is walked at run time along every path where the target holds a
  `Nat` its type does not: `Some`, the differing side of a `Result`, a
  tuple's or a record's component, every constructor's field on the path,
  every element of an `Array`, every key, value and element of a `Map` or
  `Set`, a `Future`'s payload;
* a pattern binder declared narrower than the field it binds walks the
  bound value at the binder.

The matrix is GENERATED from the positions the checker records a target at
(the site axis), the shapes a component can sit in (the shape axis), how the
coerced value is built (in place, or opaque behind a slot) and three inputs.
The leaf is `float_to_int(@Float64.0)`, opaque to the solver, and every read
back binds the component at `@Int`, a widening no guard reads, so only a
check at the coercion can stop the negative:

* -5 traps with the narrowing guard's own message;
* 5 runs to 5, so a guard cannot pass by over-firing;
* 0 builds the shape's empty value (`None`, `Err`, `[]`, an empty map or
  set) where it has one, which holds no component and runs to 7.

The record agrees with the artifact: `vera verify` reports each new guard as
one W004 naming `component_coercion` (the verifier records nothing at these
sites until #1695's obligation table does), and the compiled module holds
one such check per site.  A leaf the checker types at `Nat` itself keeps
the guard it has and gains none (the negative space).
"""

from __future__ import annotations

import functools
from collections.abc import Iterator
from dataclasses import dataclass, fields
from pathlib import Path

import pytest

from tests import pipeline
from vera import ast
from vera.types import pretty_type

# A generated class instrument (tests/matrix_sample.py): a pull request runs a
# sample of its parametrised cells, and all of them when it changes this file
# or a module that decides its class, here code generation's guard of a
# composite coercion, the differing tree it is decided by, the checker's
# record of an array literal element's target, and an imported module's
# boundary positions.
pytestmark = pytest.mark.matrix(
    decides=[
        "vera/narrowing.py",
        "vera/wasm/coercion.py",
        "vera/wasm/data.py",
        "vera/wasm/calls_containers.py",
        "vera/wasm/calls_handlers.py",
        "vera/wasm/calls.py",
        "vera/wasm/closures.py",
        "vera/codegen/contracts.py",
        "vera/checker/expressions.py",
        "vera/codegen/modules.py",
    ],
)

_NAT_TRAP = "Negative value bound into a @Nat slot"
_BOUNDARY_TRAP = "Refinement violation"
_EMITTER_FILE = "wasm/coercion.py:"


# =====================================================================
# The generator
# =====================================================================


@dataclass(frozen=True)
class Shape:
    """A composite type with one component, and how a cell uses it."""

    name: str
    ty: str             #: over ``{C}``, the component type
    build: str          #: over ``{x}``, a construction holding the component
    empty: str | None   #: a value holding no component, or ``None``
    read: str           #: over ``{v}``, the component read back at `@Int`
    zero: str           #: a value of the coerced type with no bad component
    effect: str = "pure"  #: the effect row every function of the cell has


SHAPES: dict[str, Shape] = {s.name: s for s in (
    Shape("Option", "Option<{C}>", "Some({x})", "None",
          "option_unwrap_or({v}, 7)", "None"),
    Shape("Result.Ok", "Result<{C}, String>", "Ok({x})", 'Err("e")',
          "result_unwrap_or({v}, 7)", 'Err("e")'),
    Shape("Result.Err", "Result<String, {C}>", "Err({x})", 'Ok("o")',
          "match {v} {{ Ok(@String) -> 7, Err(@Int) -> @Int.0 }}",
          'Ok("o")'),
    Shape("Tuple", "Tuple<Int, {C}>", "Tuple(1, {x})", None,
          "match {v} {{ Tuple(@Int, @Int) -> @Int.0 }}", "Tuple(1, 7)"),
    Shape("Box", "Box<{C}>", "MkBox(1, {x})", None,
          "match {v} {{ MkBox(@Int, @Int) -> @Int.0 }}", "MkBox(1, 7)"),
    Shape("Duo", "Duo<{C}>", "Second(1, {x})", "Neither",
          "match {v} {{ First(@Int) -> @Int.0, Second(@Int, @Int) -> "
          "@Int.0, Neither -> 7 }}", "Neither"),
    Shape("P", "P<{C}, Bool>", "MkP(true, {x})", None,
          "match {v} {{ MkP(@Bool, @Int) -> @Int.0 }}", "MkP(true, 7)"),
    Shape("Array", "Array<{C}>", "[{x}]", "[]",
          "if array_length({v}) > 0 then {{ {v}[0] }} else {{ 7 }}", "[]"),
    Shape("Array<Option>", "Array<Option<{C}>>", "[Some({x})]", "[None]",
          "if array_length({v}) > 0 then {{ option_unwrap_or({v}[0], 7) }} "
          "else {{ 7 }}", "[Some(7)]"),
    Shape("Option<Array>", "Option<Array<{C}>>", "Some([{x}])", "None",
          "match {v} {{ Some(@Array<Int>) -> if array_length("
          "@Array<Int>.0) > 0 then {{ @Array<Int>.0[0] }} else {{ 7 }}, "
          "None -> 7 }}", "None"),
    Shape("Map.value", "Map<String, {C}>", 'map_insert(map_new(), "k", {x})',
          "map_new()",
          'match map_get({v}, "k") {{ Some(@Int) -> @Int.0, None -> 7 }}',
          "map_new()"),
    Shape("Map.key", "Map<{C}, Int>", "map_insert(map_new(), {x}, 1)",
          "map_new()",
          "if map_size({v}) > 0 then {{ map_keys({v})[0] }} else {{ 7 }}",
          "map_new()"),
    Shape("Set", "Set<{C}>", "set_add(set_new(), {x})", "set_new()",
          "if set_size({v}) > 0 then {{ set_to_array({v})[0] }} else {{ 7 }}",
          "set_new()"),
    # A `Future` is its payload at run time (`async` evaluates eagerly), so
    # its walk is the payload's.
    Shape("Future", "Future<{C}>", "async({x})", None, "await({v})",
          "async(7)", effect="<Async>"),
)}

_DECLS = (
    "private data Wrap<A> {\n  W(A)\n}\n\n"
    "private data Box<T> {\n  MkBox(Int, T)\n}\n\n"
    "private data Duo<A> {\n  First(A),\n  Second(Int, A),\n  Neither\n}\n\n"
    "private data P<A, B> {\n  MkP(B, A)\n}\n\n"
)
_LEAF = "float_to_int(@Float64.0)"


def _hdr(effect: str) -> str:
    return f"  requires(true)\n  ensures(true)\n  effects({effect})\n"


def _choose(shape: Shape) -> str:
    """The shape's value from the parameter: the empty one at 0.0, if any."""
    built = shape.build.format(x=_LEAF)
    if shape.empty is None:
        return built
    return (f"if @Float64.0 == 0.0 then {{ {shape.empty} }} "
            f"else {{ {built} }}")


def program(site: str, shape: Shape, form: str) -> str:
    """The program of one cell: `f(@Float64 -> @Int)` coerces the shape's
    `Int`-component value into its `Nat`-component type at *site* and
    returns the component read back at `@Int`."""
    nat = shape.ty.format(C="Nat")
    wide = shape.ty.format(C="Int")
    eff = shape.effect
    hdr = _hdr(eff)
    pre = _DECLS
    if form == "opaque":
        lets = f"let @{wide} = {_choose(shape)};\n  "
        v = f"@{wide}.0"
    else:
        lets = ""
        v = _choose(shape)
    read = shape.read.format(v=f"@{nat}.0")
    helpers = ""
    if site == "let":
        body = f"{lets}let @{nat} = {v};\n  {read}"
    elif site == "return":
        helpers = f"private fn g(@Float64 -> @{nat})\n{hdr}{{\n  {lets}{v}\n}}\n\n"
        body = f"let @{nat} = g(@Float64.0);\n  {read}"
    elif site == "closure return":
        pre = f"type Mk = fn(Float64 -> {nat}) effects({eff});\n\n" + pre
        body = (f"let @Mk = fn(@Float64 -> @{nat}) effects({eff}) {{ {lets}{v} }};\n"
                f"  let @{nat} = apply_fn(@Mk.0, @Float64.0);\n  {read}")
    elif site == "call argument":
        helpers = f"private fn g(@{nat} -> @Int)\n{hdr}{{\n  {read}\n}}\n\n"
        body = f"{lets}g({v})"
    elif site == "generic call argument":
        helpers = f"private forall<T> fn keep(@T -> @T)\n{hdr}{{\n  @T.0\n}}\n\n"
        body = f"{lets}let @{nat} = keep({v});\n  {read}"
    elif site == "apply_fn argument":
        pre = f"type Rd = fn({nat} -> Int) effects({eff});\n\n" + pre
        body = (f"{lets}let @Rd = fn(@{nat} -> @Int) effects({eff}) {{ "
                f"{read} }};\n  apply_fn(@Rd.0, {v})")
    elif site == "put argument":
        body = (f"{lets}handle[State<{nat}>](@{nat} = {shape.zero}) {{\n"
                f"    get(@Unit) -> {{ resume(@{nat}.0) }},\n"
                f"    put(@{nat}) -> {{ resume(()) }}\n"
                f"  }} in {{\n    put({v});\n"
                f"    let @{nat} = get(());\n    {read}\n  }}")
    elif site == "throw argument":
        body = (f"{lets}handle[Exn<{nat}>] {{\n"
                f"    throw(@{nat}) -> {read}\n"
                f"  }} in {{\n    throw({v})\n  }}")
    elif site == "declared field":
        pre = pre + f"private data Holder {{\n  MkH({nat})\n}}\n\n"
        body = (f"{lets}match MkH({v}) {{\n"
                f"    MkH(@{nat}) -> {read}\n  }}")
    elif site == "generic field":
        body = (f"{lets}let @Option<{nat}> = Some({v});\n"
                f"  match @Option<{nat}>.0 {{\n"
                f"    Some(@{nat}) -> {read},\n    None -> 7\n  }}")
    elif site == "array element":
        body = (f"{lets}let @Array<{nat}> = [{v}];\n"
                f"  let @{nat} = @Array<{nat}>.0[0];\n  {read}")
    elif site == "later array element":
        # The first element is already at the target type, so the literal's
        # own type is its requirement and the coerced element is the second.
        body = (f"{lets}let @{nat} = {shape.zero};\n"
                f"  let @Array<{nat}> = [@{nat}.0, {v}];\n"
                f"  let @{nat} = @Array<{nat}>.0[1];\n  {read}")
    elif site == "tuple component":
        body = (f"{lets}let @Tuple<{nat}, Int> = Tuple({v}, 1);\n"
                f"  match @Tuple<{nat}, Int>.0 {{\n"
                f"    Tuple(@{nat}, @Int) -> {read}\n  }}")
    elif site == "state init":
        body = (f"{lets}handle[State<{nat}>](@{nat} = {v}) {{\n"
                f"    get(@Unit) -> {{ resume(@{nat}.0) }},\n"
                f"    put(@{nat}) -> {{ resume(()) }}\n"
                f"  }} in {{\n    let @{nat} = get(());\n    {read}\n  }}")
    elif site == "binder, depth 1":
        body = f"{lets}match W({v}) {{\n    W(@{nat}) -> {read}\n  }}"
    elif site == "binder, depth 2":
        body = f"{lets}match W(W({v})) {{\n    W(W(@{nat})) -> {read}\n  }}"
    elif site == "binder, opaque scrutinee":
        body = (f"{lets}let @Wrap<{wide}> = W({v});\n"
                f"  match @Wrap<{wide}>.0 {{\n    W(@{nat}) -> {read}\n  }}")
    elif site == "binder, top level":
        body = f"{lets}match {v} {{\n    @{nat} -> {read}\n  }}"
    elif site == "destructure binder":
        body = f"{lets}let Wrap<@{nat}> = W({v});\n  {read}"
    elif site == "clause binder":
        body = (f"{lets}handle[Exn<{wide}>] {{\n"
                f"    throw(@{nat}) -> {read}\n"
                f"  }} in {{\n    throw({v})\n  }}")
    else:  # pragma: no cover — a site with no template
        raise ValueError(site)
    return f"{pre}{helpers}public fn f(@Float64 -> @Int)\n{hdr}{{\n  {body}\n}}\n"


#: Every position the checker records a target type at, by the node it is
#: recorded on: a declared binding's initialiser, a function's and a
#: closure's result, a formal (a call's, a generic call's, an `apply_fn`
#: closure's, an effect operation's), a constructor's field (a declared and
#: a type-parameter one), a component of a literal (an array element, an
#: array element after the first, which the checker records at the
#: literal's element type, and a tuple component), a handler's state, and
#: the pattern binders: inside a constructor pattern at depth one and two,
#: over a slot scrutinee, at the top level, in a destructuring `let`, and
#: at a handler clause.
SITES = (
    "let", "return", "closure return", "call argument",
    "generic call argument", "apply_fn argument", "put argument",
    "throw argument", "declared field", "generic field", "array element",
    "later array element", "tuple component", "state init",
    "binder, depth 1", "binder, depth 2", "binder, opaque scrutinee",
    "binder, top level", "destructure binder", "clause binder",
)
FORMS = ("opaque", "built")
ARGS = (-5.0, 5.0, 0.0)

#: Programs the checker refuses, which are no cells: a `State` over an
#: `Array` (E340).
_NOT_CELLS: dict[tuple[str, str], str] = {
    (site, shape): "E340"
    for site in ("put argument", "state init")
    for shape in ("Array", "Array<Option>")
}

#: The one exclusion by site kind and shape (ruling 2): a handler clause
#: binder over a payload whose head is a container already has a record,
#: `refine_bind` disclosed `tier3_unguarded` (E506), and gains no guard
#: beside it; #1695's obligation table gives the position its row.
_EXCLUDED = frozenset(
    ("clause binder", shape)
    for shape in ("Array", "Array<Option>", "Map.value", "Map.key", "Set")
)
def _programs() -> Iterator[tuple[str, str, str]]:
    for site in SITES:
        for shape in SHAPES:
            if (site, shape) in _NOT_CELLS:
                continue
            for form in FORMS:
                yield site, shape, form


#: The positions a function boundary already guards (#746): a formal or a
#: declared result whose type is a tuple with a `Nat` component, which the
#: callee's entry or epilogue checks for every caller.  An opaque value
#: coerced there defers to that guard rather than doubling it, so it traps
#: with the boundary's message and gains no check and no W004 (the negative
#: space of the deference).  An `apply_fn` argument is not one: the closure
#: that runs can be wider than the function type, so the argument is
#: checked at the call (#1861), and the closure's entry check is its own.
_BOUNDARY = frozenset(
    (site, "Tuple")
    for site in ("call argument", "return", "closure return")
)

_PROGRAMS = list(_programs())
_PROGRAM_IDS = [f"{s} / {sh} / {f}" for s, sh, f in _PROGRAMS]
_RECORDED = [p for p in _PROGRAMS if (p[0], p[1]) not in _EXCLUDED
             and not ((p[0], p[1]) in _BOUNDARY and p[2] == "opaque")]
_RECORDED_IDS = [f"{s} / {sh} / {f}" for s, sh, f in _RECORDED]


def _run_cells() -> Iterator[object]:
    for site, shape, form in _PROGRAMS:
        for arg in ARGS:
            cell_id = f"{site} / {shape} / {form} / {arg}"
            yield pytest.param(site, shape, form, arg, id=cell_id)


# =====================================================================
# Observation
# =====================================================================


@functools.lru_cache(maxsize=None)
def _compiled(src: str) -> pipeline.Compiled:
    compiled = pipeline.compile(src, file="cell.vera")
    errors = [d for d in compiled.result.diagnostics if d.severity == "error"]
    assert not errors, [(d.error_code, d.description[:120]) for d in errors]
    return compiled


@functools.lru_cache(maxsize=None)
def _verified(src: str) -> pipeline.Verified:
    return pipeline.verify(src, file="cell.vera", reconcile=True)


def _nodes(node: object) -> Iterator[ast.Node]:
    stack = [node]
    while stack:
        item = stack.pop()
        if isinstance(item, ast.Node):
            yield item
            for f in fields(item):
                if f.name == "span" or f.metadata.get("identity"):
                    continue
                stack.append(getattr(item, f.name))
        elif isinstance(item, tuple):
            stack.extend(item)


def _leaf_in_place(src: str) -> bool:
    """Whether the checker typed the program's leaf at `Nat` itself, as an
    in-place construction (`Some(x)` at an `Option<Nat>` target) has it:
    then the leaf keeps its own guard and the rule adds none."""
    checked = pipeline.check(src, file="cell.vera")
    typed = checked.typed
    targets = [
        typed.target_type(node)
        for tld in typed.linked.program.declarations
        for node in _nodes(tld.decl)
        if isinstance(node, ast.FnCall) and node.name == "float_to_int"
    ]
    assert targets, "the cell holds no leaf"
    in_place = {t is not None and pretty_type(t) == "Nat" for t in targets}
    assert len(in_place) == 1, f"leaves typed both ways: {targets}"
    return in_place.pop()


def _coercion_w004(verified: pipeline.Verified) -> list[str]:
    return [w.description for w in verified.warnings
            if w.error_code == "W004"
            and "'component_coercion'" in w.description]


def _coercion_answered(verified: pipeline.Verified) -> list[object]:
    """The coercion checks the join pairs with a record: since #1695 the
    record of the row each check answers (67a's designed W004 classes
    retire here, so a check with no record would be a W004 again)."""
    rec = verified.reconciled
    assert rec is not None and rec.reconciliation is not None
    seen: dict[int, object] = {}
    for _o, c in rec.reconciliation.pairs:
        if c.emitter.startswith(_EMITTER_FILE):
            # One check answers every row of its walk: count it once.
            seen.setdefault(id(c), c)
    return list(seen.values())


def _coercion_checks(compiled: pipeline.Compiled) -> list[object]:
    return [c for c in compiled.result.emitted_checks
            if c.emitter.startswith(_EMITTER_FILE)]


def _ran(src: str, fn: str, arg: float | int) -> pipeline.Ran:
    return pipeline.run(_compiled(src).result, fn, [arg],
                        capture_stderr=False)


def _assert_traps(ran: pipeline.Ran, message: str = _NAT_TRAP) -> None:
    assert ran.trap is not None, (
        f"the negative component flowed into a `@Nat` slot: "
        f"returned {ran.execution.value}")
    assert message in str(ran.trap), str(ran.trap)[:300]


def _assert_returns(ran: pipeline.Ran, value: int) -> None:
    assert ran.trap is None, f"trapped on an allowed value: {str(ran.trap)[:300]}"
    assert ran.execution.value == value


# =====================================================================
# The matrix
# =====================================================================


def test_the_matrix_spans_every_site_and_shape() -> None:
    """The axes are the ones the class spans, and every refused program is
    refused for the reason `_NOT_CELLS` names, so no cell hides there."""
    assert len(SITES) == 20 and len(SHAPES) == 14
    assert len(_PROGRAMS) == len(SITES) * len(SHAPES) * 2 - 2 * len(_NOT_CELLS)
    for (site, shape), code in _NOT_CELLS.items():
        for form in FORMS:
            checked = pipeline.check(
                program(site, SHAPES[shape], form), file="cell.vera")
            assert code in {d.error_code for d in checked.errors}, (
                site, shape, form)


class TestTheRun:
    """What the compiled program does with each input."""

    # A list, never the generator itself: a one-shot iterable has its cells
    # in the first collection of a process alone, and mutmut asks a later
    # session of the same process for them by id (#1822).
    @pytest.mark.parametrize(("site", "shape", "form", "arg"), list(_run_cells()))
    def test_the_value(self, site: str, shape: str, form: str,
                       arg: float) -> None:
        src = program(site, SHAPES[shape], form)
        ran = _ran(src, "f", arg)
        if arg < 0:
            _assert_traps(ran, _BOUNDARY_TRAP
                          if (site, shape) in _BOUNDARY and form == "opaque"
                          else _NAT_TRAP)
        elif arg > 0:
            _assert_returns(ran, 5)
        else:
            _assert_returns(ran, 7 if SHAPES[shape].empty is not None else 0)


class TestTheRecord:
    """`vera verify` and the compiled module agree on every new guard."""

    @pytest.mark.parametrize(("site", "shape", "form"), _RECORDED,
                             ids=_RECORDED_IDS)
    def test_one_guard_per_coercion(self, site: str, shape: str,
                                    form: str) -> None:
        """Each cell coerces once, so its module holds exactly one narrowing
        guard: never none (a lost guard), never two (a double one).  An
        opaque value's is the coercion's walk; a construction's is the
        store guard code generation already placed, where it placed one.
        `vera verify` passes with no warning: since #1695 each such check is
        answered by its row's record (base: one W004 naming
        `component_coercion` per check)."""
        src = program(site, SHAPES[shape], form)
        verified = _verified(src)
        assert verified.ok, [(d.error_code, d.description[:120])
                             for d in verified.errors]
        codes = {w.error_code for w in verified.warnings}
        assert "W004" not in codes, sorted(codes)
        compiled = _compiled(src)
        guards = pipeline.checks(compiled.result, kind="nat_guard")
        assert len(guards) == 1, guards
        coercion = _coercion_checks(compiled)
        if form == "opaque":
            assert len(coercion) == 1, guards
        assert len(_coercion_answered(verified)) == len(coercion)

    @pytest.mark.parametrize(("site", "shape", "form"), _RECORDED,
                             ids=_RECORDED_IDS)
    def test_an_in_place_leaf_keeps_its_own_guard(
        self, site: str, shape: str, form: str,
    ) -> None:
        """The negative space: where the checker typed the leaf at `Nat`, the
        module holds the one narrowing guard it held before and no
        coercion check, and `vera verify` reports no new W004."""
        src = program(site, SHAPES[shape], form)
        if not _leaf_in_place(src):
            return
        compiled = _compiled(src)
        nat_guards = pipeline.checks(compiled.result, kind="nat_guard")
        assert len(nat_guards) == 1, nat_guards
        assert _coercion_checks(compiled) == []
        assert _coercion_w004(_verified(src)) == []

    @pytest.mark.parametrize("site", sorted(s for s, _sh in _BOUNDARY))
    def test_a_boundary_guard_is_deferred_to(self, site: str) -> None:
        """An opaque `Tuple<Int, Int>` at a `Tuple<Int, Nat>` formal or
        result keeps the one guard it had at base, the callee's (#746): one
        refinement check, answered by its row's record since #1695 (base:
        its one W004), and no coercion check beside it."""
        src = program(site, SHAPES["Tuple"], "opaque")
        verified = _verified(src)
        assert verified.ok
        compiled = _compiled(src)
        assert _coercion_checks(compiled) == []
        assert pipeline.checks(compiled.result, kind="nat_guard") == ()
        boundary = pipeline.checks(
            compiled.result,
            emitter="codegen/contracts.py:_emit_refinement_check")
        assert len(boundary) == 1, boundary
        # The value's row is the guarded `tier3` the boundary's check
        # answers (the argument's at the callee's entry, the result's at
        # the return).
        assert "W004" not in {w.error_code for w in verified.warnings}
        assert ("nat_bind", "tier3") in [
            (o.kind, o.status) for o in verified.result.obligations
        ], verified.result.obligations

    @pytest.mark.parametrize(("site", "shape", "form"), sorted(
        (s, sh, f) for s, sh, f in _PROGRAMS if (s, sh) in _EXCLUDED))
    def test_the_excluded_position_is_recorded_and_guarded(
        self, site: str, shape: str, form: str,
    ) -> None:
        """A clause binder over a container payload is one row the table
        lists guarded: code generation walks the payload (67a), and the
        verifier records the row `tier3` with no E506 and no W004 (67b)."""
        src = program(site, SHAPES[shape], form)
        verified = _verified(src)
        assert verified.ok
        assert "E506" not in {w.error_code for w in verified.warnings}
        assert _coercion_w004(verified) == []
        assert len(_coercion_checks(_compiled(src))) == 1


# =====================================================================
# The function types (ruling 1): no walk can check them, so refused
# =====================================================================

_FN_RETURN = """\
type IntToNat = fn(Int -> Nat) effects(pure);
type IntToInt = fn(Int -> Int) effects(pure);

private fn apply_nat(@IntToNat, @Int -> @Nat)
  requires(true)
  ensures(true)
  effects(pure)
{
  apply_fn(@IntToNat.0, @Int.0)
}

public fn f(@Int -> @Nat)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @IntToInt = fn(@Int -> @Int) effects(pure) { @Int.0 };
  apply_nat(@IntToInt.0, @Int.0)
}
"""

_FN_PARAM = """\
type NatToInt = fn(Nat -> Int) effects(pure);
type IntToInt = fn(Int -> Int) effects(pure);

private fn apply_int(@IntToInt, @Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  apply_fn(@IntToInt.0, @Int.0)
}

public fn f(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @NatToInt = fn(@Nat -> @Int) effects(pure) { nat_to_int(@Nat.0) };
  apply_int(@NatToInt.0, @Int.0)
}
"""

def _refused_e190(src: str) -> None:
    """A function type gaining a `Nat` component is refused where the
    function is passed (#1819, #1885: rule 9 compares a function type's
    components under the formal relation, E190); no walk could check it
    there, and the run used to give -5 from a `-> @Nat`."""
    checked = pipeline.check(src)
    assert [d.error_code for d in checked.errors] == ["E190"], [
        d.format() for d in checked.errors]


def test_repro_a_closure_returning_int_at_a_nat_result_is_refused() -> None:
    _refused_e190(_FN_RETURN)


def test_repro_a_closure_taking_nat_at_an_int_formal_is_refused() -> None:
    _refused_e190(_FN_PARAM)


# =====================================================================
# The reported instances (#1542's seven positions), verbatim
# =====================================================================

_WRAP = "private data Wrap<A> {\n  W(A)\n}\n\n"
_F = "public fn f(@Int -> @Nat)\n  requires(true)\n  ensures(true)\n  effects(pure)\n"

_P1 = _WRAP + _F + """\
{
  let @Array<Wrap<Nat>> = [W(@Int.0)];
  match @Array<Wrap<Nat>>.0[0] {
    W(@Nat) -> @Nat.0
  }
}
"""

_P2 = _WRAP + _F + """\
{
  let @Array<Wrap<Nat>> = [W(@Int.0)];
  let @Wrap<Nat> = @Array<Wrap<Nat>>.0[0];
  match @Wrap<Nat>.0 {
    W(@Nat) -> @Nat.0
  }
}
"""

_P3 = _WRAP + """\
private fn first(@Array<Wrap<Nat>> -> @Wrap<Nat>)
  requires(array_length(@Array<Wrap<Nat>>.0) > 0)
  ensures(true)
  effects(pure)
{
  @Array<Wrap<Nat>>.0[0]
}

""" + _F + """\
{
  let @Array<Wrap<Nat>> = [W(@Int.0)];
  match first(@Array<Wrap<Nat>>.0) {
    W(@Nat) -> @Nat.0
  }
}
"""

_P4 = _WRAP + _F + """\
{
  let @Tuple<Int, Int> = Tuple(1, @Int.0);
  match W(@Tuple<Int, Int>.0) {
    W(@Tuple<Int, Nat>) -> match @Tuple<Int, Nat>.0 {
      Tuple(@Int, @Nat) -> @Nat.0
    }
  }
}
"""

_P5 = _F + """\
{
  let @Array<Option<Nat>> = [Some(@Int.0)];
  option_unwrap_or(@Array<Option<Nat>>.0[0], 7)
}
"""

_P6 = _F + """\
{
  let @Option<Int> = Some(@Int.0);
  let @Option<Nat> = @Option<Int>.0;
  match @Option<Nat>.0 {
    Some(@Nat) -> @Nat.0,
    None -> 0
  }
}
"""

_P7 = """\
private fn peekn(@Option<Nat> -> @Nat)
  requires(true)
  ensures(true)
  effects(pure)
{
  option_unwrap_or(@Option<Nat>.0, 0)
}

""" + _F + """\
{
  let @Option<Int> = Some(@Int.0);
  peekn(@Option<Int>.0)
}
"""


def _assert_one_guard(src: str) -> None:
    """`vera verify` passes with no warning and the coercion's check answered
    by its row's record (#1695; base: one W004 naming it); -5 traps as a
    narrowing does; 5 runs to 5."""
    verified = _verified(src)
    assert verified.ok, [(d.error_code, d.description[:120])
                         for d in verified.errors]
    assert "W004" not in {w.error_code for w in verified.warnings}
    assert len(_coercion_answered(verified)) == 1, verified.warnings
    _assert_traps(_ran(src, "f", -5))
    _assert_returns(_ran(src, "f", 5), 5)


def _assert_refused_one_guard(src: str) -> None:
    """An `@Int` written in place at a `Nat` field inside an array element:
    the construction descent decides it where it is built (#1943), and the
    solver refutes it (`@Int.0` may be negative), so `vera verify` refuses it
    (`E503`) and nothing else; -5 traps as a narrowing does and 5 runs to 5.
    The element is built at the element type its binding declares (spec
    §4.12.1, #1948), so the `@Int` is the field's own narrowing, checked
    where it is stored, and no array value is coerced: the module holds no
    composite coercion's check (it held one when the element was built at
    `Wrap<Int>` and the array coerced to `Array<Wrap<Nat>>`)."""
    verified = _verified(src)
    assert [d.error_code for d in verified.errors] == ["E503"], [
        (d.error_code, d.description[:120]) for d in verified.errors]
    assert "W004" not in {w.error_code for w in verified.warnings}
    assert _coercion_checks(_compiled(src)) == []
    _assert_traps(_ran(src, "f", -5))
    _assert_returns(_ran(src, "f", 5), 5)


def test_repro_p1_index_scrutinee() -> None:
    """A constructor nested in an array literal under an `Array<Wrap<Nat>>`
    binding: the descent reaches the field two levels down (kills the
    descent cut to one level), and refuses the `@Int` there (#1943)."""
    _assert_refused_one_guard(_P1)


def test_repro_p2_slot_scrutinee() -> None:
    _assert_refused_one_guard(_P2)


def test_repro_p3_call_scrutinee() -> None:
    _assert_refused_one_guard(_P3)


def test_repro_p4_rebound_composite_pattern() -> None:
    """A binder declared `Tuple<Int, Nat>` over a `Tuple<Int, Int>` field
    walks the bound value (kills the binder rule reverted)."""
    _assert_one_guard(_P4)


def test_repro_p5_option_unwrap_or() -> None:
    _assert_refused_one_guard(_P5)


def test_repro_p6_let_option_coercion() -> None:
    """A slot reference under a composite target: the opaque walk (kills
    the rule applied to constructions alone)."""
    _assert_one_guard(_P6)


def test_repro_p7_call_argument_option() -> None:
    """An `Option<Int>` argument at an `Option<Nat>` formal: the opaque walk
    at the argument (kills the rule applied to constructions alone)."""
    _assert_one_guard(_P7)


# =====================================================================
# An array literal's element after the first (PR #1818 review, finding 1)
# =====================================================================

# The literal's element type is its first element's, so a later element of
# another type is admitted at it (is_subtype rule 3b) with the literal's own
# type equal to its requirement: nothing reaches the element from the
# literal, and the checker records the element type as its target.

_FI = "public fn f(@Int -> @Int)\n  requires(true)\n  ensures(true)\n  effects(pure)\n"

_LATE_LET = _FI + """\
{
  let @Option<Int> = Some(@Int.0);
  let @Option<Nat> = None;
  let @Array<Option<Nat>> = [@Option<Nat>.0, @Option<Int>.0];
  option_unwrap_or(@Array<Option<Nat>>.0[1], 7)
}
"""

_LATE_RETURN = """\
private fn mk(@Option<Nat>, @Option<Int> -> @Array<Option<Nat>>)
  requires(true)
  ensures(array_length(@Array<Option<Nat>>.result) == 2)
  effects(pure)
{
  [@Option<Nat>.0, @Option<Int>.0]
}

""" + _FI + """\
{
  let @Option<Int> = Some(@Int.0);
  let @Option<Nat> = None;
  let @Array<Option<Nat>> = mk(@Option<Nat>.0, @Option<Int>.0);
  option_unwrap_or(@Array<Option<Nat>>.0[1], 7)
}
"""

_LATE_ARGUMENT = """\
private fn g(@Array<Option<Nat>> -> @Int)
  requires(array_length(@Array<Option<Nat>>.0) == 2)
  ensures(true)
  effects(pure)
{
  option_unwrap_or(@Array<Option<Nat>>.0[1], 7)
}

""" + _FI + """\
{
  let @Option<Int> = Some(@Int.0);
  let @Option<Nat> = None;
  g([@Option<Nat>.0, @Option<Int>.0])
}
"""

_LATE_DATA = _WRAP + _FI + """\
{
  let @Wrap<Int> = W(@Int.0);
  let @Wrap<Nat> = W(0);
  let @Array<Wrap<Nat>> = [@Wrap<Nat>.0, @Wrap<Int>.0];
  match @Array<Wrap<Nat>>.0[1] {
    W(@Nat) -> nat_to_int(@Nat.0)
  }
}
"""

# `None` leaves the element type open and the second element completes it
# at `Option<Nat>`, so the third is held to the type the join settled on.
_LATE_AFTER_JOIN = _FI + """\
{
  let @Option<Int> = Some(@Int.0);
  let @Option<Nat> = Some(3);
  let @Array<Option<Nat>> = [None, @Option<Nat>.0, @Option<Int>.0];
  option_unwrap_or(@Array<Option<Nat>>.0[2], 7)
}
"""

# A literal nested in another is checked first with no context and then
# again against the one its position gives it, where the generic call in it
# takes the context's type: each check records against its own element
# type.  Here the second check settles on `Tuple<Nat, Nat>`, so the
# `Tuple<Nat, Int>` element is walked at its second component, where the
# first check's `Tuple<Int, Int>` would walk nothing.
_PICK = """\
private forall<T> fn pick(@T, @T -> @T)
  requires(true)
  ensures(true)
  effects(pure)
{
  @T.1
}

"""

_LATE_RECHECKED = _PICK + _FI + """\
{
  let @Tuple<Nat, Int> = Tuple(1, @Int.0);
  let @Array<Array<Tuple<Nat, Nat>>> = [[pick(Tuple(1, 2), Tuple(3, 4)), @Tuple<Nat, Int>.0]];
  match @Array<Array<Tuple<Nat, Nat>>>.0[0][1] {
    Tuple(@Nat, @Nat) -> nat_to_int(@Nat.0)
  }
}
"""

# Spec §4.12.1: an array literal is an `Array<T>` whose `T` is its first
# element's type, completed by the later elements, and every element has
# that type, so a wider later element enters only through the `Int`-to-`Nat`
# coercion (is_subtype rule 3b), whose run-time check is the language's.
# The order of a mixed literal decides whether a check exists, whatever the
# binding's element type: with the narrower element first the wider one is
# coerced to it and checked, with the wider first the narrower one widens.
_NARROWER_FIRST = _FI + """\
{
  let @Tuple<Int, Nat> = Tuple(@Int.0, 5);
  let @Tuple<Nat, Nat> = Tuple(1, 2);
  let @Array<Tuple<Int, Nat>> = [@Tuple<Nat, Nat>.0, @Tuple<Int, Nat>.0];
  match @Array<Tuple<Int, Nat>>.0[1] {
    Tuple(@Int, @Nat) -> @Int.0
  }
}
"""

_WIDER_FIRST = _FI + """\
{
  let @Tuple<Int, Nat> = Tuple(@Int.0, 5);
  let @Tuple<Nat, Nat> = Tuple(1, 2);
  let @Array<Tuple<Int, Nat>> = [@Tuple<Int, Nat>.0, @Tuple<Nat, Nat>.0];
  match @Array<Tuple<Int, Nat>>.0[0] {
    Tuple(@Int, @Nat) -> @Int.0
  }
}
"""

# The open-first-element order: the wide element completes the element
# type, the literal's own type differs from its requirement, and the
# literal hands the requirement to every element, as it did before.
_OPEN_FIRST_OPAQUE = _FI + """\
{
  let @Option<Int> = Some(@Int.0);
  let @Array<Option<Nat>> = [None, @Option<Int>.0];
  option_unwrap_or(@Array<Option<Nat>>.0[1], 7)
}
"""

_OPEN_FIRST_BUILT = _FI + """\
{
  let @Array<Option<Nat>> = [None, Some(@Int.0)];
  option_unwrap_or(@Array<Option<Nat>>.0[1], 7)
}
"""


def test_repro_a_later_array_element_at_a_let() -> None:
    """`[@Option<Nat>.0, @Option<Int>.0]` bound at `Array<Option<Nat>>`: the
    second element is walked (kills the checker's record of a later
    element's target removed)."""
    _assert_one_guard(_LATE_LET)


def test_repro_a_later_array_element_at_a_declared_return() -> None:
    _assert_one_guard(_LATE_RETURN)


def test_repro_a_later_array_element_at_a_call_argument() -> None:
    _assert_one_guard(_LATE_ARGUMENT)


def test_repro_a_later_array_element_of_a_data_type() -> None:
    _assert_one_guard(_LATE_DATA)


def test_repro_a_later_array_element_after_the_join_completes() -> None:
    """The record is written against the element type the join settled on,
    not the first element's open one."""
    _assert_one_guard(_LATE_AFTER_JOIN)


def test_repro_a_rechecked_literal_walks_its_later_element() -> None:
    """The record is the last check's: a literal checked again against its
    context walks the component that check's element type makes a `Nat`
    (kills the earlier check's record kept)."""
    _assert_one_guard(_LATE_RECHECKED)


def test_a_narrower_first_element_takes_the_binding_s_element_type() -> None:
    """`[@Tuple<Nat, Nat>.0, @Tuple<Int, Nat>.0]` bound at
    `Array<Tuple<Int, Nat>>` is an `Array<Tuple<Int, Nat>>`, the binding's
    element type, which each element fits (spec §4.12.1, #1684), in this
    order as in the other: no component is coerced, and a negative first
    component runs to its value.  Before #1684 the first element decided,
    and the second's `Int` component was coerced to `Nat` and checked."""
    verified = _verified(_NARROWER_FIRST)
    assert verified.ok, [(d.error_code, d.description[:120])
                         for d in verified.errors]
    assert "W004" not in {w.error_code for w in verified.warnings}
    compiled = _compiled(_NARROWER_FIRST)
    assert _coercion_checks(compiled) == []
    assert pipeline.checks(compiled.result, kind="nat_guard") == ()
    _assert_returns(_ran(_NARROWER_FIRST, "f", -5), -5)
    _assert_returns(_ran(_NARROWER_FIRST, "f", 5), 5)


def test_a_wider_first_element_checks_nothing() -> None:
    """`[@Tuple<Int, Nat>.0, @Tuple<Nat, Nat>.0]` is an
    `Array<Tuple<Int, Nat>>` (spec §4.12.1): the second element widens, no
    component is coerced, and a negative first component runs to its
    value."""
    verified = _verified(_WIDER_FIRST)
    assert verified.ok, [(d.error_code, d.description[:120])
                         for d in verified.errors]
    assert "W004" not in {w.error_code for w in verified.warnings}
    compiled = _compiled(_WIDER_FIRST)
    assert _coercion_checks(compiled) == []
    assert pipeline.checks(compiled.result, kind="nat_guard") == ()
    _assert_returns(_ran(_WIDER_FIRST, "f", -5), -5)
    _assert_returns(_ran(_WIDER_FIRST, "f", 5), 5)


def test_an_open_first_element_keeps_the_literal_s_hand_down() -> None:
    """`[None, <wide>]` at `Array<Option<Nat>>` was guarded before the
    record and stays guarded by the one check it had."""
    _assert_one_guard(_OPEN_FIRST_OPAQUE)
    assert len(_coercion_checks(_compiled(_OPEN_FIRST_OPAQUE))) == 1


def test_an_open_first_element_built_in_place_is_decided() -> None:
    """`[None, Some(@Int.0)]` at `Array<Option<Nat>>`: the payload is
    written in place, so the construction descent decides it (#1943) and
    refuses the `@Int`; the one check it had stays."""
    _assert_refused_one_guard(_OPEN_FIRST_BUILT)


# =====================================================================
# The walk's own boundaries: each a mutant's killer
# =====================================================================

_ARRAY_LATE = _F + """\
{
  let @Array<Int> = [1, 2, @Int.0];
  let @Array<Nat> = @Array<Int>.0;
  @Array<Nat>.0[0]
}
"""

_EMPTY_SIDES = """\
private fn pick(@Int -> @Result<Int, String>)
  requires(true)
  ensures(true)
  effects(pure)
{
  if @Int.0 > 0 then { Err("e") } else { Ok(@Int.0) }
}

private fn none_or(@Int -> @Option<Int>)
  requires(true)
  ensures(true)
  effects(pure)
{
  if @Int.0 > 0 then { None } else { Some(@Int.0) }
}

""" + _F + """\
{
  let @Result<Nat, String> = pick(@Int.0);
  let @Option<Nat> = none_or(@Int.0);
  result_unwrap_or(@Result<Nat, String>.0, 3) + option_unwrap_or(@Option<Nat>.0, 4)
}
"""


_MIXED_BOUNDARY = """\
private fn g(@Tuple<Nat, Option<Nat>> -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @Tuple<Nat, Option<Nat>>.0 {
    Tuple(@Nat, @Option<Nat>) -> nat_to_int(@Nat.0) + nat_to_int(option_unwrap_or(@Option<Nat>.0, 0))
  }
}

public fn f(@Int, @Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Tuple<Int, Option<Int>> = Tuple(@Int.1, Some(@Int.0));
  g(@Tuple<Int, Option<Int>>.0)
}
"""


def test_repro_a_boundary_defers_only_its_own_positions() -> None:
    """`g`'s entry checks the tuple's `Nat` component (#746) and nothing
    inside the `Option`: the call site walks the `Option` alone, so a
    negative first component traps at the boundary, a negative payload at
    the walk, and one W004 names the coercion."""
    _assert_one_guard_count(_MIXED_BOUNDARY, 1)
    compiled = _compiled(_MIXED_BOUNDARY)
    _assert_traps(pipeline.run(compiled.result, "f", [-5, 1],
                               capture_stderr=False), _BOUNDARY_TRAP)
    _assert_traps(pipeline.run(compiled.result, "f", [1, -5],
                               capture_stderr=False))
    _assert_returns(pipeline.run(compiled.result, "f", [2, 3],
                                 capture_stderr=False), 5)


_LIB_BOUNDARY = """\
public fn g(@Tuple<Int, Nat> -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @Tuple<Int, Nat>.0 {
    Tuple(@Int, @Nat) -> nat_to_int(@Nat.0)
  }
}
"""

_MAIN_BOUNDARY = "import lib(g);\n\n" + _FI + """\
{
  let @Tuple<Int, Int> = Tuple(1, @Int.0);
  g(@Tuple<Int, Int>.0)
}
"""


def test_repro_an_imported_callee_s_boundary_is_deferred_to(
    tmp_path: Path,
) -> None:
    """An opaque `Tuple<Int, Int>` at an imported function's
    `Tuple<Int, Nat>` formal defers to that function's entry guard (#746)
    as an in-module call does: the linked module holds the one check, the
    boundary's, none of them in the caller, and -5 traps with the
    boundary's message (PR #1818 review: the imported module's boundary
    positions reach the importer's code generation)."""
    entry = pipeline.write_tree(
        tmp_path, {"lib.vera": _LIB_BOUNDARY, "main.vera": _MAIN_BOUNDARY})
    verified = pipeline.verify(entry, root=tmp_path, reconcile=True)
    assert verified.ok, [(d.error_code, d.description[:120])
                         for d in verified.errors]
    assert _coercion_w004(verified) == []
    compiled = pipeline.compile(entry, root=tmp_path)
    assert [c.emitter for c in pipeline.checks(compiled.result)] == [
        "codegen/contracts.py:_emit_refinement_check"]
    assert pipeline.checks(compiled.result, function="f") == ()
    _assert_traps(pipeline.run(compiled.result, "f", [-5],
                               capture_stderr=False), _BOUNDARY_TRAP)
    _assert_returns(pipeline.run(compiled.result, "f", [5],
                                 capture_stderr=False), 5)


def test_repro_the_walk_reads_every_array_element() -> None:
    """The negative is the third element of an opaque `Array<Int>` coerced
    to `Array<Nat>`: a walk that skips the elements, or reads one, lets it
    through (kills the walk skipping Array elements)."""
    _assert_one_guard_count(_ARRAY_LATE, 1)
    _assert_traps(_ran(_ARRAY_LATE, "f", -5))
    _assert_returns(_ran(_ARRAY_LATE, "f", 5), 1)


_MAP_LATE = _FI + """\
{
  let @Map<String, Int> = map_insert(map_insert(map_new(), "a", 1), "b", @Int.0);
  let @Map<String, Nat> = @Map<String, Int>.0;
  match map_get(@Map<String, Nat>.0, "b") {
    Some(@Nat) -> nat_to_int(@Nat.0),
    None -> 7
  }
}
"""


def test_repro_the_walk_reads_every_map_value() -> None:
    """The negative is the value under the second key of an opaque
    `Map<String, Int>` coerced to `Map<String, Nat>`: a walk that skips the
    values lets it through (kills the walk skipping the `map_values`
    projection, PR #1818 review, finding 2)."""
    _assert_one_guard(_MAP_LATE)


def test_repro_the_walk_passes_none_and_err() -> None:
    """`None` and an `Err` hold no `Nat` component: at 5 both coercions see
    their empty side and the run returns 3 + 4 (kills the walk trapping on
    `None` or `Err`); at -5 the `Ok` side traps."""
    _assert_one_guard_count(_EMPTY_SIDES, 2)
    _assert_returns(_ran(_EMPTY_SIDES, "f", 5), 7)
    _assert_traps(_ran(_EMPTY_SIDES, "f", -5))


def _assert_one_guard_count(src: str, count: int) -> None:
    verified = _verified(src)
    assert verified.ok, [(d.error_code, d.description[:120])
                         for d in verified.errors]
    assert "W004" not in {w.error_code for w in verified.warnings}
    assert len(_coercion_answered(verified)) == count, verified.warnings


# =====================================================================
# The differing tree (vera/narrowing.py), the rule's pure half
# =====================================================================

_TREE_DECLS = """\
private data List<A> {
  Nil,
  Cons(A, List<A>)
}

private data Spin<A> {
  Stop,
  Go(Spin<A>)
}

public fn f(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Int.0
}
"""


def _tree(source: object, target: object) -> object:
    from vera import narrowing

    typed = pipeline.check(_TREE_DECLS, file="tree.vera").typed
    return narrowing.differing_tree(
        source, target, typed.field_types_at, typed.constructors_of)


def _positions(tree: object, path: tuple[object, ...] = ()) -> set[tuple[object, ...]]:
    """Every `Nat` position of *tree* by its path, an `again` by its own."""
    if tree is None:
        return set()
    if tree.kind in ("nat", "again"):
        return {path + (tree.kind,)}
    out: set[tuple[object, ...]] = set()
    for ctor, index, child in tree.parts:
        out |= _positions(child, path + ((ctor.split("$")[-1], index),))
    return out


def test_the_tree_reaches_every_nested_position() -> None:
    """A tuple's components, a nested tuple's, an `Option`'s `Some`, a
    `Map`'s keys and values: each `Int` under a `Nat` is a position, and
    nothing else is."""
    from vera.types import INT, NAT, AdtType

    def tup(*args: object) -> AdtType:
        return AdtType("Tuple", tuple(args))

    source = tup(INT, tup(INT, INT), AdtType("Option", (INT,)),
                 AdtType("Map", (INT, INT)))
    target = tup(NAT, tup(INT, NAT), AdtType("Option", (NAT,)),
                 AdtType("Map", (NAT, INT)))
    assert _positions(_tree(source, target)) == {
        (("Tuple", 0), "nat"),
        (("Tuple", 1), ("Tuple", 1), "nat"),
        (("Tuple", 2), ("Some", 0), "nat"),
        (("Tuple", 3), ("key", 0), "nat"),
    }


def test_a_recursive_type_is_walked_to_its_fixpoint() -> None:
    """`List<Int>` at `List<Nat>`: the head is a position and the tail is
    the same walk again; `Spin<A>` holds its parameter nowhere, so its
    recursion alone is no position and there is no tree."""
    from vera.types import INT, NAT, AdtType

    assert _positions(_tree(AdtType("List", (INT,)),
                            AdtType("List", (NAT,)))) == {
        (("Cons", 0), "nat"), (("Cons", 1), "again")}
    assert _tree(AdtType("Spin", (INT,)), AdtType("Spin", (NAT,))) is None


def test_a_refinement_or_a_function_target_holds_no_position() -> None:
    """A refinement component is the refinement walk's record (#1410), and
    a function's result or parameter is produced by a later call: neither
    is a `Nat` position (rulings 1 and 2)."""
    from vera import ast as vast
    from vera.types import INT, NAT, AdtType, FunctionType, PureEffectRow, RefinedType

    pos = RefinedType(INT, vast.BoolLit(value=True))
    assert _tree(AdtType("Option", (INT,)), AdtType("Option", (pos,))) is None
    fn_int = FunctionType((INT,), INT, PureEffectRow())
    fn_nat = FunctionType((INT,), NAT, PureEffectRow())
    assert _tree(AdtType("Option", (fn_int,)),
                 AdtType("Option", (fn_nat,))) is None


def test_a_boundary_guard_s_positions_leave_the_tree() -> None:
    """`without_paths` drops the tuple positions a function boundary's
    component guard checks (#746) and keeps every other: the `Some` under
    the third component is no tuple path, so it stays."""
    from vera import narrowing
    from vera.types import INT, NAT, AdtType

    def tup(*args: object) -> AdtType:
        return AdtType("Tuple", tuple(args))

    tree = _tree(tup(INT, tup(INT, INT), AdtType("Option", (INT,))),
                 tup(NAT, tup(INT, NAT), AdtType("Option", (NAT,))))
    pruned = narrowing.without_paths(tree, frozenset({(0,), (1, 1)}))
    assert _positions(pruned) == {(("Tuple", 2), ("Some", 0), "nat")}
    assert narrowing.without_paths(
        _tree(tup(INT, INT), tup(INT, NAT)), frozenset({(1,)})) is None
