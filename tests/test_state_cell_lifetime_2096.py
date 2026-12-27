"""Class instrument for #2096: a `State` handler's cell exists exactly while
its handled body runs (spec §12.4.2), however control leaves the body.

A `throw` that left a `handle[State<T>]` for an `Exn` handler outside it
skipped the handler's `state_pop_T` (a host import until #2105), so the cell
stayed on its stack, and an enclosing `State<T>` handler then read and wrote
the leftover cell.

The matrix crosses four dimensions:

- the way control leaves the inner handler (`EXITS`): each place an exception
  can start in a handled body, in a clause inlined there or in the state's
  own expression, and two controls that no exception leaves;
- the handlers left at once (`NESTS`): one, two of one cell type, two of two;
- the enclosing handler's cell (`ENCLOSING`): of the inner type, or another;
- the inner cell's type (`TYPES`), and what the enclosing body does next
  (`AFTER`): a `get`, or a `put` and then a `get`.

Two enclosing handlers stand around every cell.  A `put` and a `get` that
both reach a leftover cell agree with each other, and the outermost handler's
`get` is what shows the wrong cell was written.

The oracle is `Machine`: a stack of cells per type, a Python `raise` for a
`throw`, and nothing of the compiler.  Every program part carries its source
beside its meaning on that machine.  A run is compared on what it prints and
on each type's last cell, which is the base cell's default once every
handler has removed its own.
"""

from __future__ import annotations

import json
from collections.abc import Callable, Iterator
from contextlib import contextmanager
from dataclasses import dataclass, field, replace
from pathlib import Path
from typing import Any

import pytest

from tests import pipeline
from tests.node_helpers import needs_node, run_harness

pytestmark = pytest.mark.matrix(decides=["vera/wasm/calls_handlers.py"])


# =====================================================================
# The reported programs
# =====================================================================

_CLAUSES = "{ get(@Unit) -> { resume(@Int.0) }, put(@Int) -> { resume(()) } }"

_PURE_CALL = """\
private fn quiet(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  handle[Exn<Int>] { throw(@Int) -> { @Int.0 } } in {
    handle[State<Int>](@Int = 5) CLAUSES in {
      throw(1)
    }
  }
}

public fn main(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  handle[State<Int>](@Int = 100) CLAUSES in {
    let @Int = quiet(());
    get(())
  }
}
""".replace("CLAUSES", _CLAUSES)

_WITHDRAW = """\
private fn withdraw(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(<Exn<Int>>)
{
  handle[State<Int>](@Int = 0) CLAUSES in {
    put(@Int.0);
    if get(()) > 50 then { throw(0 - 1) } else { get(()) }
  }
}

private fn attempt(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  handle[Exn<Int>] { throw(@Int) -> { @Int.0 } } in { withdraw(@Int.0) }
}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  handle[State<Int>](@Int = 1000) CLAUSES in {
    let @Int = attempt(10);
    IO.print("balance after ok attempt: \\(get(()))\\n");
    let @Int = attempt(75);
    IO.print("balance after failed attempt: \\(get(()))\\n")
  }
}
""".replace("CLAUSES", _CLAUSES)

_BALANCES = ("balance after ok attempt: 1000\n"
             "balance after failed attempt: 1000\n")


def _browser(source: str, tmp_path: Path) -> dict[str, Any]:
    """The browser harness's report of a run of *source*'s `main`."""
    wasm = tmp_path / "cell.wasm"
    wasm.write_bytes(pipeline.compile(source).result.wasm_bytes)
    done = run_harness(wasm)
    assert done.returncode == 0, done.stderr
    report: dict[str, Any] = json.loads(done.stdout)
    return report


def test_repro_2096_a_pure_call_leaves_its_callers_cell_alone() -> None:
    """76a158e8 returns 5, the cell of the handler the `throw` left."""
    assert pipeline.run(_PURE_CALL).value == 100


def test_repro_2096_a_failed_attempt_leaves_the_balance_alone() -> None:
    """76a158e8 prints 75 after the failed attempt."""
    assert pipeline.run(_WITHDRAW).stdout == _BALANCES


@needs_node
def test_repro_2096_the_browser_runs_both_programs_the_same(
        tmp_path: Path) -> None:
    pure = _browser(_PURE_CALL, tmp_path)
    assert (pure["error"], pure["value"], pure["state"]) == (
        None, 100, {"Int": 0})
    failed = _browser(_WITHDRAW, tmp_path)
    assert (failed["error"], failed["stdout"], failed["state"]) == (
        None, _BALANCES, {"Int": 0})


# =====================================================================
# What ends the program is not an exit from the body
# =====================================================================

_ENDS = """\
public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  handle[State<Int>](@Int = 100) CLAUSES in {
    handle[Exn<Int>] { throw(@Int) -> { IO.print("caught\\n") } } in {
      handle[State<Int>](@Int = 5) CLAUSES in {
        IO.print("in\\n");
        END
      }
    };
    IO.print("after\\n")
  }
}
""".replace("CLAUSES", _CLAUSES)

_EXITS_PROGRAM = _ENDS.replace("END", "IO.exit(7)")
_TRAPS = _ENDS.replace("END", "let @Int = get(()); assert(@Int.0 == 6)")


def test_repro_2096_an_exit_and_a_trap_in_the_body_end_the_program() -> None:
    """Neither is an exception, so no handler's code runs after one."""
    left = pipeline.run(_EXITS_PROGRAM)
    assert (left.exit_code, left.stdout) == (7, "in\n")
    stopped = pipeline.run(_TRAPS)
    assert stopped.trap is not None
    assert (stopped.trap.kind, stopped.stdout) == ("assertion_failed", "in\n")


@needs_node
def test_repro_2096_an_exit_and_a_trap_in_the_body_end_it_in_the_browser(
        tmp_path: Path) -> None:
    """The browser's host ends a program by throwing a JavaScript error, which
    a `catch_all_ref` does see: it must leave the module as it was thrown."""
    left = _browser(_EXITS_PROGRAM, tmp_path)
    assert (left["exitCode"], left["stdout"], left["error"]) == (
        7, "in\n", None)
    stopped = _browser(_TRAPS, tmp_path)
    assert (stopped["trapKind"], stopped["stdout"]) == (
        "assertion_failed", "in\n")


# =====================================================================
# The model
# =====================================================================


class Thrown(Exception):
    """A `throw`, with the type its handler names and its payload."""

    def __init__(self, tag: str, payload: Any) -> None:
        super().__init__(tag, payload)
        self.tag = tag
        self.payload = payload


@dataclass
class Machine:
    """The rule of §12.4.2: a stack of cells per type, and a handler's own
    cell on it exactly while its body runs."""

    cells: dict[str, list[Any]] = field(default_factory=dict)
    printed: str = ""

    @contextmanager
    def cell(self, ty: str, value: Any) -> Iterator[None]:
        stack = self.cells.setdefault(ty, [])
        stack.append(value)
        try:
            yield
        finally:
            stack.pop()


@dataclass(frozen=True)
class Part:
    """An `Int` expression's source, and its value on the machine."""

    src: str
    run: Callable[[Machine], int]


@dataclass(frozen=True)
class Cell:
    """A cell type: its source spelling, how a value of it is written, and
    the `Int` its reader function gives for a value."""

    name: str
    write: Callable[[Any], str]
    read: Callable[[Any], int]
    #: The inner, second inner, middle, outermost and stored values, and the
    #: one an inner `put` stores.  No two that a wrong cell could swap agree.
    inner: Any
    second: Any
    middle: Any
    outermost: Any
    stored: Any
    put_inside: Any
    reader: str

    @property
    def tag(self) -> str:
        return "".join(ch for ch in self.name if ch.isalnum())


INT = Cell("Int", str, lambda v: v, 5, 6, 100, 200, 300, 7, "@Int.0")
#: Two values only, so neighbours in the nest alternate.
BOOL = Cell("Bool", lambda v: "true" if v else "false",
            lambda v: 31 if v else 32,
            False, False, True, False, False, True,
            "if @Bool.0 then { 31 } else { 32 }")
#: Beside an enclosing cell of another type only the type's last cell shows a
#: leftover one, and `false` is that cell's default.
BOOL_BESIDE = replace(BOOL, inner=True, second=True, put_inside=True)
OPTION = Cell("Option<Int>",
              lambda v: "None" if v is None else f"Some({v})",
              lambda v: 77 if v is None else v,
              None, 16, 110, 210, 310, 17,
              "match @Option<Int>.0 { Some(@Int) -> @Int.0, None -> 77 }")
BOX = Cell("Box", lambda v: f"MkBox({v})", lambda v: v,
           25, 26, 120, 220, 320, 27,
           "match @Box.0 { MkBox(@Int) -> @Int.0 }")

TYPES = {"int": INT, "bool": BOOL, "option": OPTION, "box": BOX}

_ROW = "  requires(true)\n  ensures(true)\n"


def _handler(cell: Cell, value: str, body: str, *, get: str = "",
             put: str = "", update: str = "") -> str:
    name = cell.name
    return (f"handle[State<{name}>](@{name} = {value}) {{ "
            f"get(@Unit) -> {{ {get}resume(@{name}.0) }}, "
            f"put(@{name}) -> {{ {put}resume(()) }}{update} "
            f"}} in {{ {body} }}")


def _state(cell: Cell, value: Any, body: Part, **clauses: str) -> Part:
    def run(m: Machine) -> int:
        with m.cell(cell.name, value):
            return body.run(m)
    return Part(_handler(cell, cell.write(value), body.src, **clauses), run)


def _catch(body: Part, *, tag: str = "Int") -> Part:
    """An `Exn<Int>` handler gives its payload plus 1000, an `Exn<String>`
    one its payload's length plus 2000."""
    clause = ("throw(@Int) -> { @Int.0 + 1000 }" if tag == "Int" else
              "throw(@String) -> { string_length(@String.0) + 2000 }")

    def run(m: Machine) -> int:
        try:
            return body.run(m)
        except Thrown as thrown:
            if thrown.tag != tag:
                raise
            return (thrown.payload + 1000 if tag == "Int"
                    else len(thrown.payload) + 2000)
    return Part(f"handle[Exn<{tag}>] {{ {clause} }} in {{ {body.src} }}", run)


def _throws(src: str, payload: Any = 8, tag: str = "Int",
            put: tuple[Cell, Any] | None = None) -> Part:
    """*src* throws *payload*, after storing *put* in the cell it names."""
    def run(m: Machine) -> int:
        if put is not None:
            m.cells[put[0].name][-1] = put[1]
        raise Thrown(tag, payload)
    return Part(src, run)


def _get(cell: Cell) -> Part:
    return Part(f"read{cell.tag}(get(()))",
                lambda m: cell.read(m.cells[cell.name][-1]))


def _helpers(cell: Cell) -> str:
    """The reader of a cell's value, and a function of its type that always
    throws."""
    name, tag = cell.name, cell.tag
    return (f"private fn read{tag}(@{name} -> @Int)\n{_ROW}"
            f"  effects(pure)\n{{\n  {cell.reader}\n}}\n\n"
            f"private fn boom{tag}(@Unit -> @{name})\n{_ROW}"
            f"  effects(<Exn<Int>>)\n{{\n"
            f"  if thrower(8) > 0 then {{ {cell.write(cell.inner)} }} "
            f"else {{ {cell.write(cell.inner)} }}\n}}\n\n")


_PRELUDE = f"""\
type Thrower = fn(Int -> Int) effects(<Exn<Int>>);

private data Box {{
  MkBox(Int)
}}

private fn thrower(@Int -> @Int)
{_ROW}  effects(<Exn<Int>>)
{{
  if @Int.0 > 7 then {{ throw(@Int.0) }} else {{ 0 }}
}}

private fn stop(@Unit -> @Unit)
{_ROW}  effects(<Exn<Int>>)
{{
  let @Int = thrower(8);
  ()
}}

"""


# =====================================================================
# The ways out of a handled body
# =====================================================================

#: Wraps a body, and an innermost handler's clauses, in the handlers of one
#: nest: `(body, **clauses) -> Part`.
Nest = Callable[..., Part]
#: An exit: the expression that enters the nest and ends caught, or
#: normally, with a function the program needs beside it.
Exit = Callable[[Cell, Nest], tuple[Part, str]]


def _simple(make: Callable[[Cell], Part]) -> Exit:
    return lambda cell, nest: (_catch(nest(make(cell))), "")


def _in_a_function(cell: Cell, nest: Nest) -> tuple[Part, str]:
    body = nest(_throws("throw(8)"))
    helper = (f"private fn leaves(@Unit -> @Int)\n{_ROW}"
              f"  effects(<Exn<Int>>)\n{{\n  {body.src}\n}}\n\n")
    return _catch(Part("leaves(())", body.run)), helper


def _in_a_closure(cell: Cell, nest: Nest) -> tuple[Part, str]:
    body = nest(_throws("thrower(8)"))
    return _catch(Part(
        "let @Thrower = fn(@Int -> @Int) effects(<Exn<Int>>) "
        f"{{ {body.src} }}; apply_fn(@Thrower.0, 1)", body.run)), ""


def _init_throws(cell: Cell, nest: Nest) -> tuple[Part, str]:
    """The state's own expression throws: the innermost handler has pushed
    no cell, and the ones around it have."""
    inner = _throws(_handler(cell, f"boom{cell.tag}(())", "1"))
    return _catch(nest(inner)), ""


def _again(cell: Cell) -> Part:
    def run(m: Machine) -> int:
        raise Thrown("Int", 18)
    return Part("handle[Exn<Int>] { throw(@Int) -> { throw(@Int.0 + 10) } } "
                "in { throw(8) }", run)


def _after_an_inner_catch(cell: Cell) -> Part:
    """An exception caught inside the body, and then the normal exit."""
    caught, read = _catch(_throws("throw(8)")), _get(cell)
    return Part(f"{caught.src} + {read.src}",
                lambda m: caught.run(m) + read.run(m))


def _stored(cell: Cell) -> str:
    return cell.write(cell.put_inside)


EXITS: dict[str, Exit] = {
    # Controls: no handler is left by an exception.
    "normal": _simple(_get),
    "caught_inside": _simple(_after_an_inner_catch),
    # The body.
    "throw": _simple(lambda c: _throws("throw(8)")),
    "qualified_throw": _simple(lambda c: _throws("Exn.throw(8)")),
    "throw_after_put": _simple(lambda c: _throws(
        f"put({_stored(c)}); throw(8)", put=(c, c.put_inside))),
    "throw_in_a_branch": _simple(lambda c: _throws(
        f"if read{c.tag}(get(())) > 0 then {{ throw(8) }} else {{ 1 }}")),
    "throw_under_operands": _simple(
        lambda c: _throws("1 + (2 * thrower(8))")),
    "callee": _simple(lambda c: _throws("thrower(8)")),
    "closure": _simple(lambda c: _throws(
        "let @Thrower = fn(@Int -> @Int) effects(<Exn<Int>>) "
        "{ thrower(@Int.0) }; apply_fn(@Thrower.0, 8)")),
    "string_payload": lambda cell, nest: (
        _catch(nest(_throws('throw("abc")', "abc", "String")),
               tag="String"), ""),
    "past_another_exn_handler": _simple(
        lambda c: _catch(_throws("thrower(8)"), tag="String")),
    "clause_throws_again": _simple(_again),
    # A function, and a closure, whose own handlers the exception leaves.
    "out_of_a_function": _in_a_function,
    "out_of_a_closure": _in_a_closure,
    # The clauses, inlined at the operation in the body.
    "get_clause": lambda cell, nest: (_catch(nest(
        _throws(_get(cell).src), get="stop(()); ")), ""),
    "put_clause": lambda cell, nest: (_catch(nest(
        _throws(f"put({_stored(cell)}); 1", put=(cell, cell.put_inside)),
        put="stop(()); ")), ""),
    "put_update": lambda cell, nest: (_catch(nest(
        _throws(f"put({_stored(cell)}); 1", put=(cell, cell.put_inside)),
        update=f" with @{cell.name} = boom{cell.tag}(())")), ""),
    # The state's own expression, evaluated before the cell is pushed.
    "init": _init_throws,
}


def _one(cell: Cell) -> Nest:
    return lambda body, **clauses: _state(cell, cell.inner, body, **clauses)


def _two(cell: Cell) -> Nest:
    return lambda body, **clauses: _state(
        cell, cell.second, _state(cell, cell.inner, body, **clauses))


def _two_types(cell: Cell) -> Nest:
    other = _other(cell)
    return lambda body, **clauses: _state(
        other, other.inner, _state(cell, cell.inner, body, **clauses))


def _other(cell: Cell) -> Cell:
    return INT if cell is not INT else OPTION


NESTS = {"one": _one, "two": _two, "two_types": _two_types}
ENCLOSING = ("same", "other")
AFTER = ("get", "put_get")


def _program(ty: str, exit_: str, nest: str, enclosing: str,
             after: str) -> tuple[str, Callable[[Machine], None]]:
    """The cell's program, and what its `main` does on a machine."""
    inner = TYPES[ty]
    around = inner if enclosing == "same" else _other(inner)
    if inner is BOOL and enclosing == "other":
        inner = BOOL_BESIDE
    leave, helper = EXITS[exit_](inner, NESTS[nest](inner))
    read = _get(around)

    def show(label: str) -> str:
        return f'IO.print("{label} \\({read.src})\\n")'

    store = f"put({around.write(around.stored)}); " if after == "put_get" else ""
    middle = _handler(
        around, around.write(around.middle),
        f'let @Int = {leave.src}; IO.print("left \\(@Int.0)\\n"); '
        f'{store}{show("middle")}')
    outermost = _handler(around, around.write(around.outermost),
                         f'{middle}; {show("outermost")}')
    helpers = "".join(_helpers(c) for c in dict.fromkeys(
        (inner, around, _other(inner))))
    source = (f"{_PRELUDE}{helpers}{helper}"
              f"public fn main(@Unit -> @Unit)\n{_ROW}  effects(<IO>)\n"
              f"{{\n  {outermost}\n}}\n")

    def run(m: Machine) -> None:
        with m.cell(around.name, around.outermost):
            with m.cell(around.name, around.middle):
                m.printed += f"left {leave.run(m)}\n"
                if after == "put_get":
                    m.cells[around.name][-1] = around.stored
                m.printed += f"middle {read.run(m)}\n"
            m.printed += f"outermost {read.run(m)}\n"

    return source, run


def _expected(run: Callable[[Machine], None]) -> str:
    machine = Machine()
    run(machine)
    assert all(stack == [] for stack in machine.cells.values())
    return machine.printed


@pytest.mark.parametrize("after", AFTER)
@pytest.mark.parametrize("enclosing", ENCLOSING)
@pytest.mark.parametrize("nest", NESTS)
@pytest.mark.parametrize("exit_", EXITS)
@pytest.mark.parametrize("ty", TYPES)
def test_every_exit_removes_the_cells_it_leaves(
        ty: str, exit_: str, nest: str, enclosing: str, after: str) -> None:
    source, model = _program(ty, exit_, nest, enclosing, after)
    ran = pipeline.run(source)
    assert ran.stdout == _expected(model), source
    assert set(ran.execution.state.values()) == {0}, (
        ran.execution.state, source)


@needs_node
@pytest.mark.parametrize("nest", NESTS)
@pytest.mark.parametrize("exit_", EXITS)
@pytest.mark.parametrize("ty", ["int", "option"])
def test_every_exit_removes_the_cells_it_leaves_in_the_browser(
        ty: str, exit_: str, nest: str, tmp_path: Path) -> None:
    source, model = _program(ty, exit_, nest, "same", "put_get")
    report = _browser(source, tmp_path)
    assert (report["error"], report["stdout"]) == (None, _expected(model))
    assert set(report["state"].values()) == {0}, report["state"]


def test_the_model_gives_the_values_the_issue_states() -> None:
    """The model against the numbers written by hand: the enclosing cell,
    what it is after a `put`, and the cell around that one."""
    _source, run = _program("int", "throw", "one", "same", "put_get")
    assert _expected(run) == "left 1008\nmiddle 300\noutermost 200\n"
    _source, run = _program("int", "normal", "one", "same", "get")
    assert _expected(run) == "left 5\nmiddle 100\noutermost 200\n"
