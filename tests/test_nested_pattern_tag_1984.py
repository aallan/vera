"""A nested pattern reads a field only where every enclosing constructor
matched (#1984).

A match arm `Add(_, Num(@Int))` tested the outer tag and the inner tag joined
with `i32.and`, which evaluates both sides, so a scrutinee of another
constructor (`Num(-1)`) had its payload word dereferenced as a pointer and the
run trapped `out_of_bounds`.  No eager GC is needed for that: the payload is a
plain integer.  `ch04_match_nested`'s fuller run hit the same defect under
`VERA_EAGER_GC=1`, where `Nil`'s unwritten word held a stale pointer.

The class is every read an arm's condition makes below the scrutinee's own
tag: the field a nested constructor sub-pattern's tag is read through, and
the field a nested literal sub-pattern (`I(7)`, `S("hi")`) is compared from
(`_nested_literal_check`), at any depth.  Each such read is now made only
once every enclosing constructor's tag has matched: the arm's condition is a
short-circuit conjunction of its tests, in the order the pattern encloses
them (`_translate_match_condition` in `vera/wasm/data.py`).  What an arm
matches does not change; only what is read for a value it does not match.

The instrument crosses the scrutinee's constructor at the level that decides
the arm (nullary `Leaf`; `I(0 - 1)`, whose words are not addresses; `I(7)`;
`F(0.1)`; `S("hi")`), the position of the nested field in the enclosing
constructor (each of `Tri`'s three fields), the depth of the pattern (two and
three constructors), and the innermost sub-pattern (a constructor with a
binder, `I(@Int)`; an `Int` literal, `I(7)`; a `String` literal, `S("hi")`).
Each program prints the arm's value for the scrutinee at every level the
pattern can fail at (`Tri` wrapped round the value zero, one or two times),
and runs under the default collector and under `VERA_EAGER_GC=1`; its output
is compared with the value an oracle works out from the source by
first-match semantics.  Before the fix 90 of the 180 cells trapped
`out_of_bounds`, half under each collector.
"""

from __future__ import annotations

import itertools

import pytest

from tests import pipeline

# A generated class instrument (tests/matrix_sample.py): a pull request runs a
# sample of its parametrised cells, and all of them when it changes this file
# or the module that decides its class, the pattern compiler.
pytestmark = pytest.mark.matrix(decides=["vera/wasm/data.py"])


# =====================================================================
# The reported program
# =====================================================================

_DATA = """\
private data Expr {
  Num(Int),
  Add(Expr, Expr)
}

"""

_MAIN = """
public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  IO.print("small \\(right_literal(Num(7)))\\n");
  IO.print("add \\(right_literal(Add(Num(1), Num(2))))\\n");
  IO.print("large \\(right_literal(Num(100000)))\\n");
  IO.print("negative \\(right_literal(Num(0 - 1)))\\n")
}
"""

_HEAD = """\
private fn right_literal(@Expr -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @Expr.0 {
"""

#: The reduction #1984 names: the nested arm first.
_NESTED_FIRST = _DATA + _HEAD + """\
    Add(_, Num(@Int)) -> @Int.0,
    _ -> 0
  }
}
""" + _MAIN

_EXPECTED = "small 0\nadd 2\nlarge 0\nnegative 0\n"


def test_repro_1984_a_nested_arm_reads_no_tag_of_another_constructor() -> None:
    assert pipeline.verify(_NESTED_FIRST).ok
    ran = pipeline.run(_NESTED_FIRST)
    assert ran.trap is None, (
        f"trapped {ran.trap.kind} after printing {ran.stdout!r}")
    assert ran.returncode == 0
    assert ran.stdout == _EXPECTED


def test_repro_1984_the_inner_read_is_inside_the_outer_test() -> None:
    """The emitted shape: the inner tag's load sits inside the `if` the
    outer tag's comparison opens, and no `i32.and` joins the two."""
    wat = pipeline.compile(_NESTED_FIRST).result.wat
    body = wat[wat.index("(func $:right_literal "):]
    body = body[:body.index("\n  )")]
    lines = [ln.strip() for ln in body.splitlines()]
    outer = lines.index("i32.eq")
    assert lines[outer + 1] == "if (result i32)", lines[:outer + 8]
    inner_load = lines.index("i32.load offset=8")
    assert inner_load > outer + 1
    assert lines[inner_load + 1].startswith("local.tee ")
    assert lines[inner_load + 2] == "i32.load"
    assert "i32.and" not in lines


# =====================================================================
# The matrix
# =====================================================================

#: A value: a constructor name and its fields, in source order.
Value = tuple[object, ...]

_LEAVES: dict[str, tuple[Value, str]] = {
    # name: (the value, its source)
    "leaf": (("Leaf",), "Leaf"),
    "int_neg": (("I", -1), "I(0 - 1)"),
    "int_7": (("I", 7), "I(7)"),
    "float": (("F", 0.1), "F(0.1)"),
    "string": (("S", "hi"), 'S("hi")'),
}

#: The innermost sub-pattern: its pattern model, its source, and the arm's
#: value as source.
_INNER: dict[str, tuple[Value, str, str]] = {
    "ctor": (("I", "bind"), "I(@Int)", "@Int.0"),
    "int_literal": (("I", 7), "I(7)", "1"),
    "string_literal": (("S", "hi"), 'S("hi")', "1"),
}

_DEPTHS = (2, 3)
_POSITIONS = (0, 1, 2)


def _pattern(inner: str, depth: int, position: int) -> tuple[Value, str]:
    """The arm's pattern: *inner* wrapped in `Tri` `depth - 1` times, at
    field *position*, with a wildcard in the other two fields."""
    model, source, _ = _INNER[inner]
    for _ in range(depth - 1):
        subs: list[object] = ["_", "_", "_"]
        srcs = ["_", "_", "_"]
        subs[position] = model
        srcs[position] = source
        model = ("Tri", *subs)
        source = f"Tri({', '.join(srcs)})"
    return model, source


def _wrap(leaf: str, times: int) -> tuple[Value, str]:
    """The scrutinee: *leaf* with `Tri` round it *times* times, every field
    of each `Tri` the level below."""
    value, source = _LEAVES[leaf]
    for _ in range(times):
        value = ("Tri", value, value, value)
        source = f"Tri({source}, {source}, {source})"
    return value, source


def _match(pattern: object, value: Value) -> tuple[bool, int | None]:
    """First-match semantics for one pattern: whether *value* matches it,
    and the `Int` its binder binds, if it has one."""
    if pattern == "_":
        return True, None
    assert isinstance(pattern, tuple)
    name, *subs = pattern
    if value[0] != name:
        return False, None
    bound = None
    for sub, field in zip(subs, value[1:]):
        if sub == "bind":
            assert isinstance(field, int)
            bound = field
            continue
        if sub == "_":
            continue
        if isinstance(sub, tuple):
            assert isinstance(field, tuple)
            ok, got = _match(sub, field)
            if not ok:
                return False, None
            bound = got if got is not None else bound
            continue
        if sub != field:  # a literal
            return False, None
    return True, bound


def _oracle(inner: str, depth: int, position: int, leaf: str) -> str:
    model, _ = _pattern(inner, depth, position)
    out = []
    for times in range(depth):
        value, _ = _wrap(leaf, times)
        ok, bound = _match(model, value)
        if not ok:
            result = 0
        elif inner == "ctor":
            assert bound is not None
            result = bound
        else:
            result = 1
        out.append(f"k{times} {result}\n")
    return "".join(out)


def _program(inner: str, depth: int, position: int, leaf: str) -> str:
    _, pattern = _pattern(inner, depth, position)
    _, _, arm_value = _INNER[inner]
    prints = []
    for times in range(depth):
        _, source = _wrap(leaf, times)
        prints.append(f"  let @Tree = {source};\n"
                      f'  IO.print("k{times} \\(probe(@Tree.0))\\n")')
    body = ";\n".join(prints)
    return f"""\
private data Tree {{
  Leaf,
  I(Int),
  F(Float64),
  S(String),
  Tri(Tree, Tree, Tree)
}}

private fn probe(@Tree -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{{
  match @Tree.0 {{
    {pattern} -> {arm_value},
    _ -> 0
  }}
}}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{{
{body}
}}
"""


_CELLS = list(itertools.product(
    _INNER, _DEPTHS, _POSITIONS, _LEAVES, ("default", "eager")))


@pytest.mark.parametrize(
    ("inner", "depth", "position", "leaf", "gc"), _CELLS,
    ids=[f"{i}-d{d}-p{p}-{leaf}-{gc}" for i, d, p, leaf, gc in _CELLS])
def test_a_nested_read_waits_for_its_enclosing_tags(
    inner: str, depth: int, position: int, leaf: str, gc: str,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    source = _program(inner, depth, position, leaf)
    # `VERA_EAGER_GC` is read as `$alloc` is emitted, so it is set for the
    # compile.
    with monkeypatch.context() as patch:
        if gc == "eager":
            patch.setenv("VERA_EAGER_GC", "1")
        else:
            patch.delenv("VERA_EAGER_GC", raising=False)
        compiled = pipeline.compile(source, file="cell.vera")
    assert compiled.ok, compiled.diagnostics
    ran = pipeline.run(compiled)
    assert ran.trap is None, (
        f"trapped {ran.trap.kind} after printing {ran.stdout!r}")
    assert ran.stdout == _oracle(inner, depth, position, leaf)


def test_the_oracle_takes_the_arm_where_the_pattern_matches() -> None:
    """The oracle's positives, so a matrix of zeroes cannot pass for one
    that compares anything: the full path to the leaf matches at the last
    level, and nowhere above it."""
    assert _oracle("ctor", 3, 1, "int_7") == "k0 0\nk1 0\nk2 7\n"
    assert _oracle("ctor", 2, 0, "int_neg") == "k0 0\nk1 -1\n"
    assert _oracle("int_literal", 2, 2, "int_7") == "k0 0\nk1 1\n"
    assert _oracle("int_literal", 2, 2, "int_neg") == "k0 0\nk1 0\n"
    assert _oracle("string_literal", 3, 0, "string") == "k0 0\nk1 0\nk2 1\n"
    assert _oracle("string_literal", 3, 0, "leaf") == "k0 0\nk1 0\nk2 0\n"


# =====================================================================
# Beside the class: the workarounds the known-issue rows gave
# =====================================================================

#: The constructor without the nested field gets its arm first.
_PLAIN_ARM_FIRST = _DATA + _HEAD + """\
    Num(@Int) -> 0,
    Add(_, Num(@Int)) -> @Int.0,
    _ -> 0
  }
}
""" + _MAIN


def test_an_earlier_plain_arm_still_runs() -> None:
    """The arm order the workaround used still takes the same arms."""
    ran = pipeline.run(_PLAIN_ARM_FIRST)
    assert ran.trap is None
    assert ran.stdout == _EXPECTED
