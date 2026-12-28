"""Class instrument for #2105: a `State<T>` cell's value is the module's, and
the module's collector keeps it (spec §11.7.2, §12.4.2, §12.5.4).

The hosts held each cell.  A cell's value is a heap pointer where `T` is a
compound type, so a collection between a `put` and the next `get` freed a
block that only the host still named, and a later allocation reused it.

The matrix crosses four dimensions:

- the cell's type (`TYPES`): the scalars, which hold no pointer, and each
  kind of value that is one;
- where the allocation that collects stands (`PLACES`) between the value's
  last store and the read;
- who made the value (`MAKERS`): the function that stores it, or a callee
  that returned it, whose own roots are gone;
- the collector (`HEAPS`): allocations too small for a collection, ones
  past the first collection, and a collection at every allocation.

The oracle is the program's text: it prints the value it reads, whole, and
that is compared with the value it stored.  Each program stores two values,
neither of which is a default, and each place reads the one a wrong cell
would not hold.  A read of a freed block can print any length, so every
string and array a program reads is measured before it is printed.

With the cell in the host, 400 of the 1344 native cells printed another
value or trapped (6d73eac1).  With the cell in the module and no root for a
`get` clause's `resume` value, 40 did (d80bd764): `with_resumed`, for each
type that is a pointer.  The rest were right on both: the scalar types, the
small allocations, which collect nothing, and four places.  A cell that keeps
its initial value (`init`) has its maker's own root for as long as the handler
runs, and a value an operation or a handler gave (`result`, `replaced`,
`payload`) is rooted where it lands.
"""

from __future__ import annotations

import json
import re
from collections.abc import Iterator
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Any

import pytest
import wasmtime

from tests import pipeline
from tests.node_helpers import needs_node, run_harness
from vera.codegen import execute
from vera.codegen.api import HostBindingError

pytestmark = pytest.mark.matrix(decides=[
    "vera/browser/runtime.mjs",
    "vera/codegen/assembly.py",
    "vera/codegen/contracts.py",
    "vera/wasm/calls_handlers.py",
    "vera/wasm/context.py",
])


# =====================================================================
# The programs
# =====================================================================

#: `churn` allocates `SIZE` bytes, which may collect, and then `BLOCKS` small
#: strings, which write over the blocks a collection freed.  `Spent` is its own slot
#: name, so binding it moves no other slot.
_CHURN = """\
type Spent = Nat;

private fn refill(@Nat -> @Nat)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(pure)
{
  if @Nat.0 == 0 then { 0 } else { string_length(string_repeat("x", @Nat.0 % 40 + 1)) + refill(@Nat.0 - 1) }
}

private fn churn(@Unit -> @Spent)
  requires(true)
  ensures(true)
  effects(pure)
{
  string_length(string_repeat("z", SIZE)) + refill(BLOCKS)
}

private fn short(@String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  if string_length(@String.0) > 64 then { "too long" } else { @String.0 }
}

"""

#: Twice, since the first may fit in a free block and collect nothing.
_SPEND = "let @Spent = churn(()); let @Spent = churn(());"


@dataclass(frozen=True)
class Value:
    """A cell type: its spelling, the declarations it needs, two expressions
    of it, the body of its reader over `@T.0`, and what that prints for
    each."""

    type: str
    first: str
    second: str
    show: str
    shows_first: str
    shows_second: str
    decls: str = ""
    pointer: bool = True


_HELLO = 'string_concat("hel", "lo")'
_WORLD = 'string_concat("wor", "ld")'


def _scalar(ty: str, first: str, second: str, show: str,
            shows: tuple[str, str], decls: str = "") -> Value:
    return Value(ty, first, second, f"{show}(@{ty}.0)", *shows, decls, False)


def _option(ty: str, first: str, second: str, some: str,
            shows: tuple[str, str], decls: str = "") -> Value:
    return Value(ty, first, second,
                 f'match @{ty}.0 {{ {some}, None -> "none" }}', *shows, decls)


_INTS = ("42", "51")
_TEXTS = ("hello", "world")

TYPES: dict[str, Value] = {
    "int": _scalar("Int", "41 + 1", "50 + 1", "int_to_string", _INTS),
    "nat": _scalar("Nat", "41 + 1", "50 + 1", "nat_to_string", _INTS),
    "bool": _scalar("Bool", "1 == 1", "1 == 2", "bool_to_string",
                    ("true", "false")),
    "byte": _scalar("Byte", "200", "201", "byte_to_string", ("200", "201")),
    "float": _scalar("Float64", "1.25", "2.5", "float_to_string",
                     ("1.25", "2.5")),
    "refined": _scalar("Pos", "41 + 1", "50 + 1", "int_to_string", _INTS,
                       "type Pos = { @Int | @Int.0 > 0 };\n\n"),
    "alias": _option("MaybeText", f"Some({_HELLO})", f"Some({_WORLD})",
                     "Some(@String) -> short(@String.0)", _TEXTS,
                     "type MaybeText = Option<String>;\n\n"),
    # A write of this cell runs a predicate that allocates.
    "refined_option": _option(
        "Held", f"Some({_HELLO})", f"Some({_WORLD})",
        "Some(@String) -> short(@String.0)", _TEXTS, """\
type Held = { @Option<String> | holds(@Option<String>.0) };

private fn holds(@Option<String> -> @Bool)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Spent = churn(());
  let @Spent = churn(());
  match @Option<String>.0 { Some(@String) -> string_length(@String.0) == 5, None -> false }
}

"""),
    "option_string": _option(
        "Option<String>", f"Some({_HELLO})", f"Some({_WORLD})",
        "Some(@String) -> short(@String.0)", _TEXTS),
    "option_int": _option(
        "Option<Int>", "Some(41 + 1)", "Some(50 + 1)",
        "Some(@Int) -> int_to_string(@Int.0)", _INTS),
    "option_array": _option(
        "Option<Array<Int>>", "Some(array_append(array_append([], 7), 8))",
        "Some(array_append(array_append([], 9), 6))",
        "Some(@Array<Int>) -> if array_length(@Array<Int>.0) > 64 then "
        '{ "too long" } else { string_join(array_map(@Array<Int>.0, '
        "fn(@Int -> @String) effects(pure) { int_to_string(@Int.0) }), "
        '"/") }', ("7/8", "9/6")),
    "result": Value(
        "Result<Int, String>", f"Err({_HELLO})", "Ok(50 + 1)",
        "match @Result<Int, String>.0 { Ok(@Int) -> int_to_string(@Int.0), "
        "Err(@String) -> short(@String.0) }", "hello", "51"),
    "tuple": Value(
        "Tuple<Int, String>", f"Tuple(41 + 1, {_HELLO})",
        f"Tuple(50 + 1, {_WORLD})",
        "match @Tuple<Int, String>.0 { Tuple(@Int, @String) -> "
        "string_concat(int_to_string(@Int.0), short(@String.0)) }",
        "42hello", "51world"),
    "data": Value(
        "Tree", f'Node(Leaf({_HELLO}), 41 + 1, Leaf(string_concat("a", "b")))',
        f"Leaf({_WORLD})", "tree(@Tree.0)", "(hello 42 ab)", "world", """\
private data Tree {
  Leaf(String),
  Node(Tree, Int, Tree)
}

private fn tree(@Tree -> @String)
  requires(true)
  ensures(true)
  decreases(@Tree.0)
  effects(pure)
{
  match @Tree.0 {
    Leaf(@String) -> short(@String.0),
    Node(@Tree, @Int, @Tree) -> short("(\\(tree(@Tree.1)) \\(@Int.0) \\(tree(@Tree.0)))")
  }
}

"""),
    "map": Value(
        "Map<String, Int>",
        f'map_insert(map_insert(map_new(), {_HELLO}, 42), "k", 7)',
        f'map_insert(map_insert(map_new(), "k", 8), {_HELLO}, 51)',
        "string_concat(int_to_string(option_unwrap_or("
        'map_get(@Map<String, Int>.0, "hello"), 0 - 1)), int_to_string('
        'option_unwrap_or(map_get(@Map<String, Int>.0, "k"), 0 - 1)))',
        "427", "518"),
    "function": Value(
        "Adder", "adder(41)", "adder(50)",
        "int_to_string(apply_fn(@Adder.0, 1))", "42", "51", """\
type Adder = fn(Int -> Int) effects(pure);

private fn adder(@Int -> @Adder)
  requires(true)
  ensures(true)
  effects(pure)
{
  fn(@Int -> @Int) effects(pure) { @Int.0 + @Int.1 }
}

"""),
}


def _fn(name: str, sig: str, row: str, body: str, clauses: str = "") -> str:
    return (f"private fn {name}({sig})\n  requires(true)\n  ensures(true)\n"
            f"{clauses}  effects({row})\n{{\n  {body}\n}}\n\n")


def _handle(v: Value, init: str, body: str, *, get: str = "", put: str = "",
            update: str = "", resume: str = "", get_update: str = "") -> str:
    return (f"handle[State<{v.type}>](@{v.type} = {init}) {{ "
            f"get(@Unit) -> {{ {get}resume({resume or f'@{v.type}.0'}) }}"
            f"{get_update}, "
            f"put(@{v.type}) -> {{ {put}resume(()) }}{update} }} "
            f"in {{ {body} }}")


_SHOW = "IO.print(show(get(())))"

#: A place's helper functions, `main`'s body, and what it prints, given the
#: type and its first and second value as the maker writes them.
Place = tuple[str, str, str]


def _put_get(v: Value, a: str, b: str) -> Place:
    return "", _handle(v, b, f"put({a}); {_SPEND} {_SHOW}"), v.shows_first


def _init(v: Value, a: str, b: str) -> Place:
    return "", _handle(v, a, f"{_SPEND} {_SHOW}"), v.shows_first


def _init_expression(v: Value, a: str, b: str) -> Place:
    """The initial value is read from the enclosing cell, which then takes
    another."""
    init = f"{{ let @{v.type} = get(()); put({b}); {_SPEND} @{v.type}.0 }}"
    inner = _handle(v, init, f"{_SPEND} show(get(()))")
    return (_fill(v, a), _handle(
        v, b, f"fill(()); let @String = {inner}; "
        "IO.print(string_concat(@String.0, show(get(()))))"),
        v.shows_first + v.shows_second)


def _callee(v: Value, a: str, b: str) -> Place:
    row = f"<State<{v.type}>>"
    deep = _fn(
        "deep", "@Nat -> @Spent", row,
        f"if @Nat.0 == 0 then {{ put({a}); churn(()) }} else "
        "{ let @Spent = deep(@Nat.0 - 1); churn(()) }",
        "  decreases(@Nat.0)\n")
    read = _fn("read", "@Unit -> @String", row, f"{_SPEND} show(get(()))")
    return (deep + read,
            _handle(v, b, "let @Spent = deep(3); IO.print(read(()))"),
            v.shows_first)


def _clause(v: Value, a: str, b: str) -> Place:
    return ("", _handle(v, b, f"put({a}); {_SPEND} {_SHOW}", get=f"{_SPEND} ",
                        put=f"{_SPEND} "), v.shows_first)


def _with(v: Value, a: str, b: str) -> Place:
    """The clause stores its argument again, which `@T.1` names."""
    return ("", _handle(
        v, b, f"put({a}); {_SPEND} {_SHOW}",
        update=f" with @{v.type} = {{ {_SPEND} @{v.type}.1 }}"),
        v.shows_first)


def _fill(v: Value, a: str) -> str:
    """A callee that puts *a*, whose own roots are gone when it returns."""
    return _fn("fill", "@Unit -> @Unit", f"<State<{v.type}>>", f"put({a})")


def _with_resumed(v: Value, a: str, b: str) -> Place:
    """The `get` clause resumes with a value no cell holds, and its `with`
    runs after that (spec §7.5.2)."""
    return ("", _handle(
        v, b, _SHOW, resume=a,
        get_update=f" with @{v.type} = {{ {_SPEND} {b} }}"),
        v.shows_first)


def _with_kept(v: Value, a: str, b: str) -> Place:
    """The `put` clause stores the value the cell held before the `put`,
    which is in no cell while the `with` expression runs."""
    return (_fill(v, a), _handle(
        v, b, f"fill(()); put({b}); {_SPEND} {_SHOW}",
        update=f" with @{v.type} = {{ {_SPEND} @{v.type}.0 }}"),
        v.shows_first)


def _beside(v: Value) -> str:
    return _fn("beside", f"@{v.type}, @Spent -> @String", "pure",
               f"show(@{v.type}.0)")


def _result(v: Value, a: str, b: str) -> Place:
    """The handler's result, whose cell is gone, waits for a sibling."""
    handled = _handle(v, b, "fill(()); get(())")
    return (_fill(v, a) + _beside(v),
            f"IO.print(beside({handled}, {{ {_SPEND} churn(()) }}))",
            v.shows_first)


def _replaced(v: Value, a: str, b: str) -> Place:
    """What a `get` gave waits for a sibling that replaces the cell."""
    return (_fill(v, a) + _beside(v), _handle(
        v, b, f"fill(()); IO.print(beside(get(()), "
        f"{{ put({b}); {_SPEND} churn(()) }}))"), v.shows_first)


def _payload(v: Value, a: str, b: str) -> Place:
    """The exception that leaves the handler carries the cell's value."""
    throws = _fn("throws", "@Unit -> @Spent",
                 f"<State<{v.type}>, Exn<{v.type}>>", "throw(get(()))")
    inner = _handle(v, b, 'fill(()); let @Spent = throws(()); "none thrown"')
    return (_fill(v, a) + throws,
            f"IO.print(handle[Exn<{v.type}>] {{ throw(@{v.type}) -> "
            f"{{ {_SPEND} show(@{v.type}.0) }} }} in {{ {inner} }})",
            v.shows_first)


def _nested(v: Value, a: str, b: str) -> Place:
    inner = _handle(v, b, f"{_SPEND} put({b}); {_SPEND} show(get(()))")
    return ("", _handle(
        v, b, f"put({a}); let @String = {inner}; "
        "IO.print(string_concat(@String.0, show(get(()))))"),
        v.shows_second + v.shows_first)


def _throw(v: Value, a: str, b: str) -> Place:
    """The exception leaves the inner handler for one inside the outer."""
    inner = _handle(v, b, f"{_SPEND} throw(3)")
    return ("", _handle(
        v, b, f"put({a}); let @Int = handle[Exn<Int>] {{ throw(@Int) -> "
        f"{{ @Int.0 }} }} in {{ {inner} }}; {_SPEND} "
        "IO.print(string_concat(int_to_string(@Int.0), show(get(()))))"),
        "3" + v.shows_first)


def _old(v: Value, a: str, b: str) -> Place:
    """The body replaces the cell's value, so the snapshot alone holds the
    old one when the contract reads it."""
    swap = (f"private fn swap(@Unit -> @Spent)\n  requires(true)\n"
            f"  ensures(show(old(State<{v.type}>)) == \"{v.shows_first}\")\n"
            f"  ensures(show(new(State<{v.type}>)) == \"{v.shows_second}\")\n"
            f"  effects(<State<{v.type}>>)\n{{\n  put({b}); {_SPEND} churn(())\n}}\n\n")
    return (swap + _fill(v, a),
            _handle(v, b, f"fill(()); let @Spent = swap(()); {_SHOW}"),
            v.shows_second)


PLACES = {
    "put_get": _put_get, "init": _init, "init_expression": _init_expression,
    "callee": _callee, "clause": _clause, "with": _with, "nested": _nested,
    "throw": _throw, "old": _old, "with_resumed": _with_resumed,
    "with_kept": _with_kept, "result": _result, "replaced": _replaced,
    "payload": _payload,
}
MAKERS = ("own", "returned")
#: The heap's name to the size `churn` allocates and whether every
#: allocation collects.  The first collection is near 33,000 bytes.
HEAPS = {"small": (10, False), "collected": (40_000, False),
         "eager": (10, True)}


def _program(ty: str, place: str, maker: str = "own",
             size: int = 40_000) -> tuple[str, str]:
    """A program of the matrix, and what it prints."""
    v = TYPES[ty]
    makers, a, b = "", v.first, v.second
    if maker == "returned":
        makers = (_fn("make_first", f"@Unit -> @{v.type}", "pure", a)
                  + _fn("make_second", f"@Unit -> @{v.type}", "pure", b))
        a, b = "make_first(())", "make_second(())"
    helpers, body, printed = PLACES[place](v, a, b)
    return (v.decls + _CHURN.replace("SIZE", str(size)).replace(
        "BLOCKS", str(40 + size // 100))
            + _fn("show", f"@{v.type} -> @String", "pure", v.show)
            + makers + helpers
            + "public fn main(@Unit -> @Unit)\n  requires(true)\n"
              f"  ensures(true)\n  effects(<IO>)\n{{\n  {body}\n}}\n",
            printed)


def _compile(source: str, patch: pytest.MonkeyPatch,
             eager: bool) -> pipeline.Compiled:
    if eager:
        patch.setenv("VERA_EAGER_GC", "1")
    else:
        patch.delenv("VERA_EAGER_GC", raising=False)
    compiled = pipeline.compile(source)
    assert compiled.ok, compiled.diagnostics
    return compiled


def _prints(source: str, patch: pytest.MonkeyPatch, *,
            eager: bool = False) -> str:
    """What `main` prints, or how it stopped."""
    ran = pipeline.run(_compile(source, patch, eager), budget_s=60)
    return ran.stdout if ran.trap is None else f"trapped: {ran.trap.kind}"


def _browser(source: str, patch: pytest.MonkeyPatch, tmp_path: Path, *,
             eager: bool = False) -> dict[str, Any]:
    """The browser runtime's report of a run of `main` under Node."""
    wasm = tmp_path / "cell.wasm"
    wasm.write_bytes(_compile(source, patch, eager).result.wasm_bytes)
    done = run_harness(wasm)
    assert done.returncode == 0, done.stderr
    report: dict[str, Any] = json.loads(done.stdout)
    return report


# =====================================================================
# The reported program, and one program for each root a cell needs
# =====================================================================

_REPORTED = """\
private fn churn(@Unit -> @Nat)
  requires(true)
  ensures(@Nat.result > 0)
  effects(pure)
{
  string_length(string_repeat("z", N))
}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  handle[State<Option<String>>](@Option<String> = None) {
    get(@Unit) -> { resume(@Option<String>.0) },
    put(@Option<String>) -> { resume(()) }
  } in {
    put(Some(string_concat("hel", "lo")));
    let @Nat = churn(());
    match get(()) {
      Some(@String) -> if string_length(@String.0) > 64 then { IO.print("too long") } else { IO.print(@String.0) },
      None -> IO.print("none")
    }
  }
}
"""


def test_repro_2105_the_reported_program(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """6d73eac1 prints `none` from 33,000 bytes."""
    printed = {n: _prints(_REPORTED.replace("N))", f"{n}))"), monkeypatch)
               for n in (32_000, 33_000, 34_000, 65_000)}
    assert printed == dict.fromkeys(printed, "hello")


def test_repro_2105_the_reported_program_collected_at_every_allocation(
        monkeypatch: pytest.MonkeyPatch) -> None:
    source = _REPORTED.replace("N))", "10))")
    assert _prints(source, monkeypatch, eager=True) == "hello"


@needs_node
def test_repro_2105_the_reported_program_in_the_browser(
        monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    source = _REPORTED.replace("N))", "40000))")
    report = _browser(source, monkeypatch, tmp_path)
    assert (report["error"], report["stdout"]) == (None, "hello")


def _holds(place: str, patch: pytest.MonkeyPatch,
           ty: str = "option_string") -> None:
    source, printed = _program(ty, place)
    assert _prints(source, patch) == printed


def test_repro_2105_a_cell_keeps_its_value_across_callees(
        monkeypatch: pytest.MonkeyPatch) -> None:
    _holds("callee", monkeypatch)


def test_repro_2105_a_cell_keeps_its_value_while_a_clause_allocates(
        monkeypatch: pytest.MonkeyPatch) -> None:
    _holds("clause", monkeypatch)


def test_repro_2105_a_cell_keeps_what_a_with_expression_stored(
        monkeypatch: pytest.MonkeyPatch) -> None:
    _holds("with", monkeypatch)


def test_repro_2105_a_resume_value_outlives_its_clauses_with_expression(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """The operation's result is computed before `with` runs (spec §7.5.2),
    and nothing else holds a value the clause made.  d80bd764 prints `none`,
    and `updated` where every allocation collects."""
    source = _CHURN.replace("SIZE", "40000").replace("BLOCKS", "0") + """\
private fn show(@Option<String> -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @Option<String>.0 { Some(@String) -> short(@String.0), None -> "none" }
}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  handle[State<Option<String>>](@Option<String> = Some(string_concat("a", "b"))) {
    get(@Unit) -> { resume(Some(string_concat("resu", "med"))) } with @Option<String> = {
      let @Nat = string_length(string_repeat("z", 40000)) + string_length(string_repeat("y", 24)) + string_length(string_repeat("x", 5));
      Some(string_concat("up", "dated"))
    },
    put(@Option<String>) -> { resume(()) }
  } in {
    IO.print(show(get(())))
  }
}
"""
    printed = [_prints(source, monkeypatch, eager=eager)
               for eager in (False, True)]
    assert printed == ["resumed", "resumed"]


def test_repro_2105_a_resume_value_of_each_type_outlives_the_with(
        monkeypatch: pytest.MonkeyPatch) -> None:
    got = {}
    for ty in ("data", "tuple", "option_int", "option_string"):
        source, printed = _program(ty, "with_resumed")
        got[ty] = (_prints(source, monkeypatch), printed)
    assert {ty: ran for ty, (ran, _) in got.items()} == {
        ty: printed for ty, (_, printed) in got.items()}


def test_repro_2105_a_resume_value_outlives_the_guard_of_the_with(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """The `with` allocates nothing of its own: the refinement predicate
    its store is checked against does."""
    source, printed = _program("refined_option", "with_resumed")
    spent = f"{{ {_SPEND} {TYPES['refined_option'].second} }}"
    assert source.count(spent) == 1
    source = source.replace(spent, TYPES["refined_option"].second)
    assert _prints(source, monkeypatch) == printed


def test_repro_2105_a_with_expression_keeps_the_value_a_put_replaced(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """The clause's captured state is the one reference to it."""
    _holds("with_kept", monkeypatch)


def test_repro_2105_an_enclosing_cell_keeps_its_value_under_a_nested_one(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """The inner handler's local is the one reference to the outer value."""
    _holds("nested", monkeypatch)


def test_repro_2105_an_enclosing_cell_keeps_its_value_across_a_throw(
        monkeypatch: pytest.MonkeyPatch) -> None:
    _holds("throw", monkeypatch)


def test_repro_2105_an_old_snapshot_keeps_the_value_the_body_replaced(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """The snapshot's local is the one reference to the old value."""
    _holds("old", monkeypatch)


def test_repro_2105_a_cell_of_each_pointer_type_keeps_its_value(
        monkeypatch: pytest.MonkeyPatch) -> None:
    pointers = [ty for ty, v in TYPES.items() if v.pointer]
    got = {}
    for ty in pointers:
        source, printed = _program(ty, "put_get")
        got[ty] = _prints(source, monkeypatch) == printed
    assert got == dict.fromkeys(pointers, True)


@needs_node
def test_repro_2105_the_browser_keeps_a_nested_cell_and_a_snapshot(
        monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    for place in ("nested", "old"):
        source, printed = _program("option_string", place)
        report = _browser(source, monkeypatch, tmp_path)
        assert (report["error"], report["stdout"]) == (None, printed), place


# =====================================================================
# The cell is the module's own global
# =====================================================================

_TWO_CELLS = """\
public fn tick(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(<State<Int>>)
{
  put(get(()) + 1);
  get(())
}

public fn keep(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<State<Option<Int>>>)
{
  put(Some(7))
}

public fn main(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  handle[State<Int>](@Int = 5) {
    get(@Unit) -> { resume(@Int.0) },
    put(@Int) -> { resume(()) }
  } in {
    tick(())
  }
}
"""


def _cell_lines(wat: str) -> list[str]:
    return [line.strip() for line in wat.splitlines() if "vera.state" in line]


def test_repro_2105_a_module_exports_each_cell_and_imports_none() -> None:
    wat = pipeline.compile(_TWO_CELLS).result.wat
    assert _cell_lines(wat) == [
        '(global $state_Int (export "vera.state.Int") (mut i64) (i64.const 0))',
        "(global $state_Option_LInt_R "
        '(export "vera.state.Option<Int>") (mut i32) (i32.const 0))',
    ]
    assert re.findall(r"\(import .*state", wat) == []


def test_repro_2105_a_host_reads_and_sets_a_cell_by_its_type() -> None:
    module = pipeline.compile(_TWO_CELLS).result
    ran = execute(module, fn_name="tick", initial_state={"Int": 40})
    assert (ran.value, ran.state["Int"]) == (41, 41)
    assert set(ran.state) == {"Int", "Option<Int>"}


def test_repro_2105_an_initial_state_key_names_a_cell() -> None:
    """A key of an earlier release is an error, not a cell left at zero."""
    module = pipeline.compile(_TWO_CELLS).result
    with pytest.raises(ValueError, match=r"'State_Int'.*'Int'"):
        execute(module, fn_name="tick", initial_state={"State_Int": 40})


@pytest.mark.parametrize("wrong", [1.5, "40", None])
def test_repro_2105_an_initial_state_value_is_of_the_cells_type(
        wrong: Any) -> None:
    """The error names the cell and what it holds."""
    module = pipeline.compile(_TWO_CELLS).result
    with pytest.raises(TypeError) as raised:
        execute(module, fn_name="tick", initial_state={"Int": wrong})
    assert str(raised.value) == (
        f"initial_state sets the State cell 'Int' to {wrong!r}, which is "
        f"{type(wrong).__name__}: the cell holds int")


def test_repro_2105_a_handler_restores_the_cell_it_replaced() -> None:
    module = pipeline.compile(_TWO_CELLS).result
    ran = execute(module, fn_name="main", initial_state={"Int": 40})
    assert (ran.value, ran.state["Int"]) == (6, 40)


def test_repro_2105_a_cell_type_with_a_quote_in_it_exports_its_text() -> None:
    """A refinement's predicate is part of the cell's type, so its text is
    the export's name and the host's key."""
    refined = """\
type Even = { @Int | string_length("é\\"q") == 3 };

public fn main(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(<State<Even>>)
{
  get(())
}
"""
    ran = pipeline.run(refined)
    assert ran.trap is None
    assert [key for key in ran.execution.state
            if "é" in key and '"' in key] == (
        list(ran.execution.state))
    assert len(ran.execution.state) == 1


#: A module with a private type, and an alias of a function type that shares
#: its name with `main`'s.
_BOX_MODULE = """\
module box;

private data Box {
  B(String)
}

type F = fn(Int -> String) effects(pure);

private fn shout(@Unit -> @F)
  requires(true)
  ensures(true)
  effects(pure)
{
  fn(@Int -> @String) effects(pure) { string_concat("s", int_to_string(@Int.0)) }
}

public fn own(@Unit -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @String = handle[State<Box>](@Box = B("yes")) { get(@Unit) -> { resume(@Box.0) } } in {
    match get(()) { B(@String) -> @String.0 }
  };
  let @String = handle[State<F>](@F = shout(())) { get(@Unit) -> { resume(@F.0) } } in {
    apply_fn(get(()), 7)
  };
  string_concat(@String.1, @String.0)
}
"""

_NAMES = """\
import box(own);

type Count = Int;

type F = fn(Int -> Int) effects(pure);

type Pos = { @Int | @Int.0 > 0 };

private fn adder(@Int -> @F)
  requires(true)
  ensures(true)
  effects(pure)
{
  fn(@Int -> @Int) effects(pure) { @Int.0 + @Int.1 }
}

private fn bump(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<State<Int>>)
{
  put(get(()) + 1)
}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  let @Int = handle[State<Count>](@Count = 5) { get(@Unit) -> { resume(@Count.0) } } in { bump(()); get(()) };
  let @Int = handle[State<Pos>](@Pos = 4) { get(@Unit) -> { resume(@Pos.0) } } in { get(()) };
  handle[State<F>](@F = adder(100)) { get(@Unit) -> { resume(@F.0) } } in {
    let @String = own(());
    IO.print("\\(@Int.1) \\(@Int.0) \\(@String.0) \\(apply_fn(get(()), 4))")
  }
}
"""


def test_repro_2105_each_cells_export_names_its_type(tmp_path: Path) -> None:
    """Spec §12.4.2's table: a plain alias shares the cell of its type, a
    refinement is its base and predicate, an alias of a function type is the
    function type, and an imported module's data type carries its module.
    The two aliases `F` name two types, so `main`'s cell survives the call
    of `own`."""
    (tmp_path / "box.vera").write_text(_BOX_MODULE, encoding="utf-8")
    main = tmp_path / "main.vera"
    main.write_text(_NAMES, encoding="utf-8")
    ran = pipeline.run(main)
    assert (ran.trap, ran.stdout) == (None, "6 4 yess7 104")
    assert set(ran.execution.state) == {
        "Int", "{Int|@Int.0 > 0}", "fn(Int -> Int) effects(pure)",
        "mod$box$Box", "fn(Int -> String) effects(pure)"}


# =====================================================================
# A module an earlier release compiled
# =====================================================================

_EARLIER = """\
(module
  (import "vera" "state_get_Int" (func $get (result i64)))
  (func (export "main") (result i64) call $get))
"""


def _earlier() -> bytes:
    return bytes(wasmtime.wat2wasm(_EARLIER))


def test_repro_2105_the_native_host_names_the_missing_import() -> None:
    built = pipeline.compile(
        "public fn main(@Unit -> @Int)\n  requires(true)\n  ensures(true)\n"
        "  effects(pure)\n{\n  1\n}\n").result
    earlier = replace(built, wat=_EARLIER)
    with pytest.raises(HostBindingError, match=r"vera\.state_get_Int"):
        execute(earlier)


@needs_node
def test_repro_2105_the_browser_names_the_missing_import(
        tmp_path: Path) -> None:
    wasm = tmp_path / "earlier.wasm"
    wasm.write_bytes(_earlier())
    done = run_harness(wasm)
    assert "vera.state_get_Int" in done.stdout + done.stderr


# =====================================================================
# The matrix
# =====================================================================


def _cells() -> Iterator[Any]:
    for ty in TYPES:
        for place in PLACES:
            for maker in MAKERS:
                for heap in HEAPS:
                    yield pytest.param(
                        ty, place, maker, heap,
                        id=f"{ty}-{place}-{maker}-{heap}")


@pytest.mark.parametrize(("ty", "place", "maker", "heap"), list(_cells()))
def test_a_read_gives_the_value_stored(
        ty: str, place: str, maker: str, heap: str,
        monkeypatch: pytest.MonkeyPatch) -> None:
    size, eager = HEAPS[heap]
    source, printed = _program(ty, place, maker, size)
    assert _prints(source, monkeypatch, eager=eager) == printed


@needs_node
@pytest.mark.parametrize("place", PLACES)
@pytest.mark.parametrize(
    "ty", ["int", "option_string", "data", "map", "function"])
def test_a_read_gives_the_value_stored_in_the_browser(
        ty: str, place: str, monkeypatch: pytest.MonkeyPatch,
        tmp_path: Path) -> None:
    source, printed = _program(ty, place)
    report = _browser(source, monkeypatch, tmp_path)
    assert (report["error"], report["stdout"]) == (None, printed)
