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

Beside it, a second matrix puts two independently refutable siblings in one
`Tri` (`I(7)` or `I(@Int)`, then `S("hi")`, at each pair of fields) and
fails each on its own, by its value and by its constructor, so a join that
dropped a later sibling's test would take the arm (twelve cells go red with
the last test dropped by hand).  The conjunction is flat, one block that a
failed test branches out of, so a pattern of 1,500 literal fields compiles
and runs; built by recursion it dropped the function (E602) past 986.  The
emitted condition is pinned by its property, read by a small abstract run
of the WAT: with the outer comparison false, no inner read is reached.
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


_OPENERS = ("block", "loop", "if", "try_table")

#: The `if` that selects `right_literal`'s arm, which returns an `Int`.
_ARM_SELECTION = "if (result i64)"


def _ends(lines: list[str]) -> dict[int, int]:
    """Each block opener's line, and each `else`'s, mapped to the line of
    the `end` that closes it."""
    ends: dict[int, int] = {}
    open_: list[list[int]] = []
    for i, line in enumerate(lines):
        word = line.split(" ", 1)[0]
        if word in _OPENERS:
            open_.append([i])
        elif word == "else":
            open_[-1].append(i)
        elif word == "end":
            for start in open_.pop():
                ends[start] = i
    assert not open_
    return ends


def _lines_run_when_the_first_test_fails(lines: list[str]) -> list[str]:
    """The lines a run visits from the scrutinee's tag comparison (the first
    `i32.eq`) to the `if` that selects the arm, with that comparison false.

    A small abstract run over the structured control flow the condition can
    use (`block`, `if`/`else`, `br`, `br_if`, `i32.eqz`): it tracks the one
    value it knows, the failed comparison (and the 0 a failed test leaves),
    and stops at the arm's own `if`, or at an `if` it cannot decide.  Any
    join that evaluates a later test whatever the first one gave
    (`i32.and`) visits that test's lines.
    """
    ends = _ends(lines)
    first = lines.index("i32.eq")
    known: bool | None = None
    visited: list[str] = []
    frames: list[int] = []  # the openers of the blocks the run is inside
    i = 0
    while i < len(lines):
        line = lines[i]
        word = line.split(" ", 1)[0]
        if line == _ARM_SELECTION:
            return visited
        if i <= first:
            # up to the comparison itself: enter the blocks it sits in
            if word in _OPENERS:
                frames.append(i)
            known = False if i == first else None
            i += 1
            continue
        if word == "i32.eqz" and known is not None:
            known = not known
        elif word in ("if", "br_if"):
            if known is None:
                return visited
            taken = known
            known = None
            if word == "if":
                frames.append(i)
                if not taken:
                    j = i + 1
                    depth = 0
                    # to the matching `else`, or past the `end`
                    while lines[j].split(" ", 1)[0] != "else" or depth:
                        w = lines[j].split(" ", 1)[0]
                        if w in _OPENERS:
                            depth += 1
                        elif w == "end":
                            if depth == 0:
                                break
                            depth -= 1
                        j += 1
                    if lines[j] == "end":
                        frames.pop()
                    i = j + 1
                    continue
            elif taken:
                label = int(line.split()[1])
                target = frames[-1 - label]
                del frames[len(frames) - 1 - label:]
                i = ends[target] + 1
                known = False  # a branch out of a test carries its 0
                continue
        elif word == "br":
            label = int(line.split()[1])
            target = frames[-1 - label]
            del frames[len(frames) - 1 - label:]
            i = ends[target] + 1
            known = False
            continue
        elif word in ("block", "loop", "try_table"):
            frames.append(i)
        elif word == "else":
            # the `then` arm ran to its end: skip the `else` arm
            i = ends[frames.pop()] + 1
            continue
        elif word == "end":
            frames.pop()
        elif word == "i32.const" and line == "i32.const 0":
            known = False
            visited.append(line)
            i += 1
            continue
        else:
            known = None
        visited.append(line)
        i += 1
    return visited


def test_repro_1984_a_failed_outer_test_runs_no_inner_read() -> None:
    """The property, whatever form the conjunction takes: with the outer
    tag's comparison false, the run reaches the arm's selection without
    reading the field at offset 8 or the tag behind it."""
    wat = pipeline.compile(_NESTED_FIRST).result.wat
    body = wat[wat.index("(func $:right_literal "):]
    body = body[:body.index("\n  )")]
    lines = [ln.strip() for ln in body.splitlines()][1:]
    lines = [ln for ln in lines if not ln.startswith("(local ")]
    visited = _lines_run_when_the_first_test_fails(lines)
    assert "i32.load offset=8" not in visited, visited
    assert "i32.load" not in visited, visited
    # and the walk does see a read where one is evaluated regardless
    joined = ["local.get 1", "i32.load", "i32.const 1", "i32.eq",
              "local.get 1", "i32.load offset=8", "local.tee 2", "i32.load",
              "i32.const 0", "i32.eq", "i32.and", "if (result i64)",
              "i64.const 1", "else", "i64.const 0", "end"]
    assert "i32.load offset=8" in _lines_run_when_the_first_test_fails(
        joined)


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
    return _probe_program(
        pattern, arm_value, [_wrap(leaf, times)[1] for times in range(depth)])


def _probe_program(pattern: str, arm_value: str, scrutinees: list[str]) -> str:
    """`probe` matching *pattern* (taking *arm_value*) or else 0, and a
    `main` printing `k<i> <value>` for each of *scrutinees* in turn."""
    prints = []
    for i, source in enumerate(scrutinees):
        prints.append(f"  let @Tree = {source};\n"
                      f'  IO.print("k{i} \\(probe(@Tree.0))\\n")')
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
    printed = _run_under(_program(inner, depth, position, leaf), gc,
                         monkeypatch)
    assert printed == _oracle(inner, depth, position, leaf)


def _run_under(source: str, gc: str,
               monkeypatch: pytest.MonkeyPatch) -> str:
    """What *source*'s `main` prints under the collector *gc* names, held to
    run without a trap and with no function dropped."""
    # `VERA_EAGER_GC` is read as `$alloc` is emitted, so it is set for the
    # compile.
    with monkeypatch.context() as patch:
        if gc == "eager":
            patch.setenv("VERA_EAGER_GC", "1")
        else:
            patch.delenv("VERA_EAGER_GC", raising=False)
        compiled = pipeline.compile(source, file="cell.vera")
    assert compiled.ok, compiled.diagnostics
    assert not compiled.warnings, compiled.warnings
    ran = pipeline.run(compiled)
    assert ran.trap is None, (
        f"trapped {ran.trap.kind} after printing {ran.stdout!r}")
    return ran.stdout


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
# Two siblings, each refutable on its own
# =====================================================================

#: The siblings' sub-patterns: the first an `Int` literal or a binder, the
#: second a `String` literal, as (model, source, the arm's value).
_FIRST_SIBLING: dict[str, tuple[object, str, str]] = {
    "int_literal": (7, "I(7)", "1"),
    "binder": ("bind", "I(@Int)", "@Int.0"),
}

#: The pairs of `Tri`'s fields the two siblings sit at.
_SIBLING_POSITIONS = ((0, 1), (0, 2), (1, 2))

#: The values in the two siblings' fields: both match, the first fails by
#: its value or by its constructor, the second fails by its value or by its
#: constructor (one whose payload is not an address).
_SIBLING_VALUES: dict[str, tuple[Value, str, Value, str]] = {
    "both_match": (("I", 7), "I(7)", ("S", "hi"), 'S("hi")'),
    "first_value": (("I", 8), "I(8)", ("S", "hi"), 'S("hi")'),
    "first_ctor": (("F", 0.1), "F(0.1)", ("S", "hi"), 'S("hi")'),
    "second_value": (("I", 7), "I(7)", ("S", "ho"), 'S("ho")'),
    "second_ctor": (("I", 7), "I(7)", ("I", -1), "I(0 - 1)"),
}


def _sibling_case(first: str, positions: tuple[int, int],
                  values: str) -> tuple[str, str, str, str]:
    """The pattern's source, the arm's value, the scrutinee's source, and
    the line the oracle expects."""
    model_a, source_a, arm_value = _FIRST_SIBLING[first]
    a, b = positions
    pat_model: list[object] = ["_", "_", "_"]
    pat_src = ["_", "_", "_"]
    pat_model[a] = ("I", model_a)
    pat_src[a] = source_a
    pat_model[b] = ("S", "hi")
    pat_src[b] = 'S("hi")'
    va, sa, vb, sb = _SIBLING_VALUES[values]
    val: list[object] = [("Leaf",), ("Leaf",), ("Leaf",)]
    src = ["Leaf", "Leaf", "Leaf"]
    val[a], src[a], val[b], src[b] = va, sa, vb, sb
    ok, bound = _match(("Tri", *pat_model), ("Tri", *val))
    result = (0 if not ok else bound if first == "binder" else 1)
    return (f"Tri({', '.join(pat_src)})", arm_value,
            f"Tri({', '.join(src)})", f"k0 {result}\n")


_SIBLING_CELLS = list(itertools.product(
    _FIRST_SIBLING, _SIBLING_POSITIONS, _SIBLING_VALUES,
    ("default", "eager")))


@pytest.mark.parametrize(
    ("first", "positions", "values", "gc"), _SIBLING_CELLS,
    ids=[f"{f}-p{a}{b}-{v}-{gc}" for f, (a, b), v, gc in _SIBLING_CELLS])
def test_each_sibling_is_tested_on_its_own(
    first: str, positions: tuple[int, int], values: str, gc: str,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    pattern, arm_value, scrutinee, expected = _sibling_case(
        first, positions, values)
    printed = _run_under(_probe_program(pattern, arm_value, [scrutinee]),
                         gc, monkeypatch)
    assert printed == expected


def test_the_sibling_oracle_fails_each_sibling_on_its_own() -> None:
    """Only `both_match` takes the arm, so a dropped test on either sibling
    turns a 0 the oracle expects into the arm's value."""
    for first in _FIRST_SIBLING:
        for positions in _SIBLING_POSITIONS:
            taken = {v for v in _SIBLING_VALUES
                     if _sibling_case(first, positions, v)[3] != "k0 0\n"}
            # a binder takes any `Int`, so `I(8)` fails nothing for it
            assert taken == ({"both_match"} if first == "int_literal"
                             else {"both_match", "first_value"})


# =====================================================================
# A wide pattern
# =====================================================================

#: Fields in the wide constructor: past the 986 at which a conjunction
#: built by Python recursion, one frame per test, dropped the function
#: (E602) under the test runner's recursion limit.
_WIDE = 1500


def test_a_pattern_of_many_literal_fields_compiles_and_runs() -> None:
    """A constructor of `_WIDE` `Int` fields matched by as many literals:
    one test per field, so the conjunction is as long as the pattern is
    wide.  It compiles with nothing dropped, and runs to each arm."""
    fields = ", ".join(["Int"] * _WIDE)
    zeros = ", ".join(["0"] * _WIDE)
    last_one = ", ".join(["0"] * (_WIDE - 1) + ["1"])
    first_one = ", ".join(["1"] + ["0"] * (_WIDE - 1))
    source = f"""\
private data Wide {{
  W({fields})
}}

private fn probe(@Wide -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{{
  match @Wide.0 {{
    W({zeros}) -> 1,
    _ -> 0
  }}
}}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{{
  IO.print("all \\(probe(W({zeros})))\\n");
  IO.print("last \\(probe(W({last_one})))\\n");
  IO.print("first \\(probe(W({first_one})))\\n")
}}
"""
    compiled = pipeline.compile(source, file="wide.vera")
    assert compiled.ok, compiled.diagnostics
    assert not compiled.warnings, compiled.warnings
    ran = pipeline.run(compiled)
    assert ran.trap is None, ran.trap
    assert ran.stdout == "all 1\nlast 0\nfirst 0\n"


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
