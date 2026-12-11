"""An array literal's element type, in every order and every context
(#1949, #1948; part of #1952).

Spec §4.12.1: the element type never depends on which element comes first.
Where the context expects an `Array<T>`, the element type is `T` and each
element is checked against it as a call's argument is checked against its
parameter: a literal takes `T` where `T` holds its value, an element of a
subtype is a `T`, one that narrows into `T` is obligated where it stands,
and one that is not a `T` is refused where it stands (E162).  With nothing
expected, the element type is the join of the elements' types (§4.8), in
every order, and an element a literal types takes its type from the
elements whose type is declared, as a literal argument takes its
parameter's at a generic call (§4.2): `[@Nat.0, -1]` and `[-1, @Nat.0]`
are each an `Array<Nat>` whose `-1` is refused (E503), as
`second(@Nat.0, -1)` refuses it in either order.

Before this, the element type was the first typed element's, and elements
that held a literal were left out of the agreement test (#1949): `[@Nat.0,
-1]` was an `Array<Nat>` whose `-1` failed at run time where `[-1, @Nat.0]`
was an `Array<Int>`.  Each element was synthesized with nothing expected
(#1948), so `let @Array<Byte> = [1, 2]` was refused (E170).

The class is every literal of two or three elements over twelve element
kinds (a `Nat` expression, an `Int` one, a literal a `Byte` holds, one only
a `Nat` holds, a negative literal, a `Byte`, a `Float64`, a `Bool`, a
refinement, a data value, a nested literal and a generic call's result),
in every order, in nine contexts: two with nothing expected (`show`'s
argument, and a user generic's, `idg`), a `let`, a function's argument,
its result, an element of an enclosing literal and a tuple's component,
each at `Array<Int>`, and a `let` at `Array<Nat>` and at `Array<Byte>`.
A cell is a multiset of kinds and a context; it holds every order of its
elements to one verdict and one element type, and to an oracle of its
own, a different mechanism's answer: with nothing expected, the elements
as a generic call's arguments (`pick2(@T, @T -> @T)`) where a literal sits
beside a declared integer element, its type and its verify codes, and
otherwise the type of a `match` whose arms are the elements; with a type
expected, each element alone bound at that type (`let @T = e;`), the
literal refused at exactly the elements that binding refuses, at check and
at verify, and trapping where it traps: never weaker.  An accepted cell's obligations are the same in every order, and
it runs, natively and with `VERA_EAGER_GC=1`, printing what a Python
rendering of its values prints.
"""

from __future__ import annotations

import functools
import itertools
from collections import Counter
from collections.abc import Iterator

import pytest

from vera import ast
from vera.types import pretty_type
from tests import pipeline

# A generated class instrument (tests/matrix_sample.py): a pull request runs
# a sample of its cells, and all of them when it changes this file or a
# module that decides its class, the checker's typing of an array literal
# and of a `Tuple`'s arguments, and the join of an `if` and a `match`.
pytestmark = pytest.mark.matrix(
    decides=[
        "vera/checker/expressions.py",
        "vera/checker/calls.py",
        "vera/checker/control.py",
    ],
)


# =====================================================================
# The cells
# =====================================================================

#: kind -> (the element as written, its value as `show` renders it at
#: an element type that is not `Byte`, its value as a number or None).
KINDS: dict[str, tuple[str, str, int | None]] = {
    "nat": ("@Nat.0", "5", 5),
    "int": ("@Int.0", "-3", -3),
    "byte_lit": ("7", "7", 7),
    "nat_lit": ("300", "300", 300),
    "neg_lit": ("-4", "-4", -4),
    "byte": ("@Byte.0", "B", None),
    "float": ("@Float64.0", "1.5", None),
    "bool": ("@Bool.0", "true", None),
    "refined": ("@PosInt.0", "4", 4),
    "adt": ("Some(@Nat.0)", "Some(5)", None),
    "nested": ("[@Nat.0]", "[5]", None),
    "generic": ("idg(@Int.0)", "-3", -3),
}

#: context -> the element type it expects, or None.
CONTEXTS: dict[str, str | None] = {
    "none": None,
    "call": None,
    "let": "Int",
    "param": "Int",
    "ret": "Int",
    "nested": "Int",
    "tuple": "Int",
    "let_nat": "Nat",
    "let_byte": "Byte",
}

_PRE = """type PosInt = { @Int | @Int.0 > 0 };

private forall<T> fn idg(@T -> @T)
  requires(true)
  ensures(true)
  effects(pure)
{
  @T.0
}

private forall<T> fn pick2(@T, @T -> @T)
  requires(true)
  ensures(true)
  effects(pure)
{
  @T.0
}

private forall<T> fn pick3(@T, @T, @T -> @T)
  requires(true)
  ensures(true)
  effects(pure)
{
  @T.0
}

"""

#: The values every element reads, bound in `main` and taken as `mk`'s
#: parameters, one of each type so each slot is `.0`.
_FORMALS = "@Nat, @Int, @Byte, @Float64, @Bool, @PosInt"
_BINDINGS = ("let @Nat = 5;\n  let @Int = 0 - 3;\n  let @Byte = 66;\n"
             "  let @Float64 = 1.5;\n  let @Bool = true;\n"
             "  let @PosInt = 4;\n  ")
_ACTUALS = "@Nat.0, @Int.0, @Byte.0, @Float64.0, @Bool.0, @PosInt.0"


def _fn(name: str, formals: str, ret: str, body: str,
        effects: str = "pure", visibility: str = "private") -> str:
    return (f"{visibility} fn {name}({formals} -> @{ret})\n"
            f"  requires(true)\n  ensures(true)\n  effects({effects})\n"
            f"{{\n  {body}\n}}\n\n")


def program(literal: str, context: str) -> str:
    """`main` printing the literal *literal* where *context* puts it."""
    t = CONTEXTS[context]
    helpers = ""
    if context == "none":
        use = f"IO.print(show({literal}))"
    elif context == "call":
        use = f"IO.print(show(idg({literal})))"
    elif context in ("let", "let_nat", "let_byte"):
        use = (f"let @Array<{t}> = {literal};\n"
               f"  IO.print(show(@Array<{t}>.0))")
    elif context == "param":
        helpers = _fn("take", f"@Array<{t}>", "String",
                      f"show(@Array<{t}>.0)")
        use = f"IO.print(take({literal}))"
    elif context == "ret":
        helpers = _fn("mk", _FORMALS, f"Array<{t}>", literal)
        use = f"IO.print(show(mk({_ACTUALS})))"
    elif context == "nested":
        use = (f"let @Array<Array<{t}>> = [{literal}];\n"
               f"  IO.print(show(@Array<Array<{t}>>.0[0]))")
    else:
        assert context == "tuple"
        use = (f"let Tuple<@Array<{t}>, @Int> = Tuple({literal}, 0);\n"
               f"  IO.print(show(@Array<{t}>.0))")
    return (_PRE + helpers
            + _fn("main", "@Unit", "Unit", _BINDINGS + use,
                  effects="<IO>", visibility="public"))


def _literal(kinds: tuple[str, ...]) -> str:
    return "[" + ", ".join(KINDS[k][0] for k in kinds) + "]"


def orders(kinds: tuple[str, ...]) -> list[tuple[str, ...]]:
    """Every distinct order of the multiset *kinds*."""
    return sorted(set(itertools.permutations(kinds)))


CELLS = [
    pytest.param(kinds, context, id=f"{'+'.join(kinds)}-{context}")
    for size in (2, 3)
    for kinds in itertools.combinations_with_replacement(KINDS, size)
    for context in CONTEXTS
]


# =====================================================================
# What the checker records, and the oracles
# =====================================================================

def _walk(node: object) -> Iterator[ast.Node]:
    if isinstance(node, ast.Node):
        yield node
        for value in vars(node).values():
            if isinstance(value, (list, tuple)):
                for item in value:
                    yield from _walk(item)
            else:
                yield from _walk(value)


def _type_of(checked: pipeline.Checked, text: str, node_type: type) -> str:
    """The recorded type of the node of *node_type* whose source is
    *text*, in `main` or `mk`."""
    lines = checked.source.splitlines()
    for node in _walk(checked.program):
        if not isinstance(node, node_type) or node.span is None:
            continue
        span = node.span
        if span.line != span.end_line:
            continue
        written = lines[span.line - 1][span.column - 1:span.end_column - 1]
        if written != text:
            continue
        ty = checked.artifacts.node_semantic_types.get(node.node_id)
        return "?" if ty is None else pretty_type(ty)
    raise AssertionError(f"no {node_type.__name__} {text!r}")


def _codes(diagnostics: tuple[object, ...]) -> list[str]:
    return sorted(d.error_code for d in diagnostics)  # type: ignore[attr-defined]


def _match_oracle(kinds: tuple[str, ...]) -> tuple[bool, str | None]:
    """With nothing expected: whether a `match` whose arms are the
    elements, in this order, checks, and its type."""
    arms = [f"{i} -> {KINDS[k][0]}" for i, k in enumerate(kinds[:-1])]
    arms.append(f"_ -> {KINDS[kinds[-1]][0]}")
    match = "match @Nat.0 { " + ", ".join(arms) + " }"
    checked = pipeline.check(program(f"[{match}]", "none"))
    if not checked.ok:
        return False, None
    return True, _type_of(checked, match, ast.MatchExpr)


#: The kinds that are integer literals, and those whose integer type is
#: declared (a slot, a call's result).
_LITERALS = frozenset({"byte_lit", "nat_lit", "neg_lit"})
_DECLARED = frozenset({"nat", "int", "byte", "refined", "generic"})


def _literal_beside_declared(kinds: tuple[str, ...]) -> bool:
    """Whether a literal element sits beside one whose integer type is
    declared: the elements a literal argument's rule decides (§4.2)."""
    return bool(set(kinds) & _LITERALS) and bool(set(kinds) & _DECLARED)


@functools.cache
def _call_oracle(kinds: tuple[str, ...]) -> tuple[bool, str | None, list[str]]:
    """With nothing expected and a literal beside a declared element: the
    elements as a generic call's arguments, `pick2(@T, @T -> @T)` (§4.2),
    in this order: whether it checks, the type `T` its result has, and its
    verify codes (`second(@Nat.0, -1)` is E503 in either order)."""
    call = (f"pick{len(kinds)}("
            + ", ".join(KINDS[k][0] for k in kinds) + ")")
    source = _PRE + _fn("main", "@Unit", "Unit",
                        _BINDINGS + f"IO.print(show({call}))",
                        effects="<IO>", visibility="public")
    checked = pipeline.check(source)
    if not checked.ok:
        return False, None, []
    return (True, _type_of(checked, call, ast.FnCall),
            _codes(pipeline.verify(source).errors))


@functools.cache
def _alone(kind: str, t: str) -> tuple[list[str], list[str], bool]:
    """The element *kind* bound alone at *t* (`let @T = e;`): its check
    codes, for one that checks its verify codes, and for one that
    verifies whether its run traps.  The literal's verdict is held to be
    exactly as strong: refused at check and at verify where this is, and
    trapping where this does (a narrowing left to run time, a generic
    call's result, §4.2), never weaker."""
    source = _PRE + _fn("main", "@Unit", "Unit",
                        _BINDINGS + f"let @{t} = {KINDS[kind][0]};\n  ()",
                        effects="<IO>", visibility="public")
    checked = pipeline.check(source)
    if not checked.ok:
        return _codes(checked.errors), [], False
    verify = _codes(pipeline.verify(source).errors)
    if verify:
        return [], verify, False
    return [], [], pipeline.run(source).trap is not None


def _rendered(kinds: tuple[str, ...], element_type: str) -> str:
    """What `show` prints for the literal: a `Byte` element is the
    character of its value (§9.8.2)."""
    parts = []
    for k in kinds:
        shown, value = KINDS[k][1], KINDS[k][2]
        if element_type == "Byte" and value is not None:
            shown = chr(value)
        parts.append(shown)
    return "[" + ", ".join(parts) + "]"


def _obligations(source: str) -> Counter[tuple[str, str]]:
    """`main`'s and `mk`'s obligations, by kind and status: the same in
    every order, since an order moves none."""
    verified = pipeline.verify(source, reconcile=True)
    return Counter((o.kind, o.status) for o in verified.obligations
                   if o.fn_name in ("main", "mk"))


# =====================================================================
# The matrix
# =====================================================================

@pytest.mark.parametrize(("kinds", "context"), CELLS)
def test_one_element_type_in_every_order(
        kinds: tuple[str, ...], context: str,
        monkeypatch: pytest.MonkeyPatch) -> None:
    t = CONTEXTS[context]
    verdicts = []
    for order in orders(kinds):
        literal = _literal(order)
        checked = pipeline.check(program(literal, context))
        refused = _codes(checked.errors)
        shown = (_type_of(checked, literal, ast.ArrayLit)
                 if checked.ok else None)
        verdicts.append((order, refused, shown))
        if t is None:
            if _literal_beside_declared(order):
                # A literal takes its type from the declared elements, as
                # a literal argument takes its parameter's (§4.2).
                ok, joined, _v = _call_oracle(order)
            else:
                # The join an `if`'s branches and a `match`'s arms take.
                ok, joined = _match_oracle(order)
            assert checked.ok == ok, (order, refused)
            if ok:
                assert shown == f"Array<{joined}>", (order, joined)
            else:
                assert refused and set(refused) <= {
                    "E162", "E135", "E149"}, refused
        else:
            # Each element alone, bound at the element type.
            alone = [_alone(k, t) for k in order]
            want = sorted("E162" if c == "E170" else c
                          for codes, _v, _t in alone for c in codes)
            assert refused == want, (order, refused, alone)
            if checked.ok:
                assert shown == f"Array<{t}>", (order, shown)
    # One verdict and one element type in every order.  Where the
    # elements have no join, which of them is refused may move with the
    # order (the closed elements are joined first, in the order written);
    # that they are refused does not.
    assert len({(bool(r), s) for _o, r, s in verdicts}) == 1, verdicts
    if verdicts[0][1]:
        return
    # Accepted: the same obligations in every order, and the run prints
    # the values, natively in every order and with eager collection once.
    element_type = (verdicts[0][2] or "")[len("Array<"):-1]
    sources = {order: program(_literal(order), context)
               for order, _r, _s in verdicts}
    obligations = {order: _obligations(s) for order, s in sources.items()}
    assert len({tuple(sorted(c.items())) for c in obligations.values()}) == 1, (
        obligations)
    first = next(iter(sources))
    verified = {order: pipeline.verify(s, reconcile=True)
                for order, s in sources.items()}
    traps = False
    if t is None and _literal_beside_declared(first):
        # As strong as the generic call, in every order: refused at verify
        # where it is.  Directly as `show`'s argument the literal's element
        # is a composite walk's row the solver is not asked (a verifier
        # mechanism the order does not move), so there the refusal is the
        # Tier 3 check, and the run traps.
        want = _call_oracle(first)[2]
        for order in sources:
            got = _codes(verified[order].errors)
            if context == "none" and want and not got:
                traps = True
                continue
            assert got == want, (order, got, want)
    elif t is not None:
        # At least as strong as each element bound alone, in every order:
        # the same verify codes, and a trap where one alone traps.
        for order in sources:
            alone_verify = sorted(c for k in order for c in _alone(k, t)[1])
            assert _codes(verified[order].errors) == alone_verify, order
        traps = any(_alone(k, t)[2] for k in first)
    if verified[first].errors:
        return
    for order, source in sources.items():
        ran = pipeline.run(source)
        if traps:
            assert ran.trap is not None, order
            continue
        assert ran.trap is None, (order, ran.trap)
        assert ran.stdout == _rendered(order, element_type), order
    if traps:
        return
    with monkeypatch.context() as patch:
        patch.setenv("VERA_EAGER_GC", "1")
        ran = pipeline.run(sources[first])
    assert ran.trap is None and ran.stdout == _rendered(first, element_type)


def test_the_matrix_spans_the_class() -> None:
    assert len(KINDS) == 12
    assert {c.values[1] for c in CELLS} == set(CONTEXTS)
    sizes = Counter(len(c.values[0]) for c in CELLS)
    assert sizes == {2: 78 * len(CONTEXTS), 3: 364 * len(CONTEXTS)}


# =====================================================================
# The issues' programs, red before (#1949, #1948, #2010)
# =====================================================================

def _f(params: str, ret: str, body: str) -> str:
    return _fn("f", params, ret, body, visibility="public")


def test_repro_1949_a_nat_beside_a_negative_literal_in_either_order() -> None:
    """`let @Array<Int> = [@Nat.0, -1]` was an `Array<Nat>` whose `-1` was
    a `nat_bind` obligation left to run time (E800 when run); `[-1,
    @Nat.0]` was an `Array<Int>`.  Each is the `Array<Int>` it is declared
    as, and runs."""
    for literal in ("[@Nat.0, -1]", "[-1, @Nat.0]"):
        source = _f("@Nat", "Int",
                    f"let @Array<Int> = {literal};\n  @Array<Int>.0[1]")
        checked = pipeline.check(source)
        assert checked.ok
        assert _type_of(checked, literal, ast.ArrayLit) == "Array<Int>"
        verified = pipeline.verify(source, reconcile=True)
        assert verified.errors == ()
        assert not [o for o in verified.obligations if o.kind == "nat_bind"]
        ran = pipeline.run(source, "f", [3])
        assert ran.trap is None
        assert ran.value == (-1 if literal.startswith("[@Nat") else 3)


def test_repro_1949_the_forms_with_no_declared_type() -> None:
    """The issue's table.  Where no type is declared, the `-1` beside a
    `@Nat` takes `Nat` from it, as a literal argument takes its
    parameter's type (`second(@Nat.0, -1)`, §4.2), and is refused where it
    stands (E503) in either order; `main` refused the `Nat`-first order
    alone, and ran the other.  Declared `Array<Tuple<Int, Int>>`, the
    tuple forms are what they are declared as, in either order."""
    for body in (
            "let @Int = array_reverse([@Nat.0, -1])[0];\n  @Int.0",
            "let @Int = array_reverse([-1, @Nat.0])[0];\n  @Int.0",
            "let @Nat = array_length([Tuple(@Nat.0, 0), Tuple(-1, 0)]);"
            "\n  7",
            "let @Nat = array_length([Tuple(-1, 0), Tuple(@Nat.0, 0)]);"
            "\n  7",
    ):
        # The `-1`, where it stands: after the body's two-space indent.
        column = 3 + body.index("-1")
        source = _f("@Nat", "Int", body)
        assert pipeline.check(source).ok, body
        errors = pipeline.verify(source, reconcile=True).errors
        assert [(e.error_code, e.location.column) for e in errors] == [
            ("E503", column)], (body, [e.format() for e in errors])
    for literal in ("[Tuple(@Nat.0, 0), Tuple(-1, 0)]",
                    "[Tuple(-1, 0), Tuple(@Nat.0, 0)]"):
        source = _f("@Nat", "Int",
                    f"let @Array<Tuple<Int, Int>> = {literal};\n  7")
        assert pipeline.verify(source, reconcile=True).errors == (), literal
        ran = pipeline.run(source, "f", [3])
        assert ran.trap is None and ran.value == 7, literal


def test_repro_a_negative_beside_a_nat_into_a_refinement_of_nat() -> None:
    """`let @Array<Small> = arev([-1, @Nat.0])` (`Small` a refinement of
    `Nat`) ran on `main` and returned 7 with a -1 inside an
    `Array<Small>`, its narrowing of the generic call's result unguarded;
    the `Nat`-first order was E503.  The `-1` takes `Nat` from the
    `@Nat.0` beside it, in either order, and is refused where it stands."""
    for literal in ("[-1, @Nat.0]", "[@Nat.0, -1]"):
        column = 3 + len("let @Array<Small> = arev(") + literal.index("-1")
        source = (_PRE + "type Small = { @Nat | @Nat.0 < 100 };\n\n"
                  "private forall<T> fn arev(@Array<T> -> @Array<T>)\n"
                  "  requires(true)\n  ensures(true)\n  effects(pure)\n"
                  "{\n  array_reverse(@Array<T>.0)\n}\n\n"
                  + _f("@Nat", "Int",
                       f"let @Array<Small> = arev({literal});\n  7"))
        assert pipeline.check(source).ok, literal
        errors = pipeline.verify(source, reconcile=True).errors
        assert [(e.error_code, e.location.column) for e in errors] == [
            ("E503", column)], (literal, [e.format() for e in errors])


def test_repro_1948_a_byte_array_and_a_byte_component() -> None:
    """The issue's program was refused twice (E170 at 6:22 and 7:27); it
    checks, verifies and returns 209 at `0`."""
    source = _f("@Int", "Int",
                "let @Array<Byte> = [1, 200];\n"
                "  let @Tuple<Byte, Int> = Tuple(7, 2);\n"
                "  let Tuple<@Byte, @Int> = @Tuple<Byte, Int>.0;\n"
                "  byte_to_int(@Array<Byte>.0[1]) + byte_to_int(@Byte.0)"
                " + @Int.0")
    assert pipeline.check(source).ok
    assert pipeline.verify(source, reconcile=True).errors == ()
    ran = pipeline.run(source, "f", [0])
    assert ran.trap is None and ran.value == 209


def test_repro_1948_a_byte_array_result_and_the_bare_literal() -> None:
    """`let @Array<Byte> = [1, 2]`, and a function whose result is
    `@Array<Byte>` and whose body is `[1, 2]` (E121 before)."""
    let = _f("@Int", "Int",
             "let @Array<Byte> = [1, 2];\n"
             "  byte_to_int(@Array<Byte>.0[1])")
    ret = _f("@Int", "Array<Byte>", "[1, 2]")
    for source in (let, ret):
        assert pipeline.check(source).ok, source
        assert pipeline.verify(source, reconcile=True).errors == ()
    assert pipeline.run(let, "f", [0]).value == 2


def test_repro_1948_a_literal_a_byte_does_not_hold_is_refused_at_it() -> None:
    """`let @Array<Byte> = [1, 300]`: the `300` is refused where it stands
    as a literal out of the `Byte` range (E149, §4.2), not the binding
    (E170)."""
    source = _f("@Int", "Int", "let @Array<Byte> = [1, 300];\n  0")
    errors = pipeline.check(source).errors
    assert [(e.error_code, e.location.column) for e in errors] == [
        ("E149", 26)], [e.format() for e in errors]


def test_repro_2010_a_nat_first_beside_a_computed_negative() -> None:
    """#2010's first program, written on `main` with a `Nat` first: the
    first element decided `Array<Nat>` and the `-27` was refuted (E503);
    the declared `Array<Int>` governs, and it prints `-27`."""
    source = _PRE + _fn(
        "main", "@Unit", "Unit",
        "let @Nat = 4;\n"
        "  let @Array<Int> = [@Nat.0, 3 * -3 * 3];\n"
        "  IO.print(int_to_string(@Array<Int>.0[1]))",
        effects="<IO>", visibility="public")
    assert pipeline.verify(source, reconcile=True).errors == ()
    ran = pipeline.run(source)
    assert ran.trap is None and ran.stdout == "-27"


@pytest.mark.xfail(strict=True, reason=(
    "#2010's second program: `array_append`'s `T` is fixed at `Nat` by its "
    "array argument before the `0 - 5` is met (spec §4.2's `pick(@Nat.0, "
    "0 - 1)` rule), #1952's type-argument inference member (#1891), not the "
    "array literal's; `[@Nat.0]` is an `Array<Nat>` in any order."))
def test_repro_2010_an_appended_negative_after_a_nat() -> None:
    source = _PRE + _fn(
        "main", "@Unit", "Unit",
        "let @Nat = 4;\n"
        "  let @Array<Int> = array_append([@Nat.0], 0 - 5);\n"
        "  IO.print(int_to_string(@Array<Int>.0[1]))",
        effects="<IO>", visibility="public")
    assert pipeline.verify(source, reconcile=True).errors == ()
    assert pipeline.run(source).stdout == "-5"


def test_repro_a_tuple_argument_is_checked_against_its_component() -> None:
    """A `Tuple`'s argument meets its component as a call's argument
    meets its parameter: a literal takes a `Byte` component, and a
    `Nat` beside a negative literal in an `Int` component is an `Int`."""
    source = _f("@Nat", "Int",
                "let @Tuple<Byte, Int> = Tuple(250, -1);\n"
                "  let @Tuple<Int, Byte> = Tuple(@Nat.0, 3);\n"
                "  let Tuple<@Byte, @Int> = @Tuple<Byte, Int>.0;\n"
                "  byte_to_int(@Byte.0) + @Int.0")
    assert pipeline.verify(source, reconcile=True).errors == ()
    assert pipeline.run(source, "f", [0]).value == 249
