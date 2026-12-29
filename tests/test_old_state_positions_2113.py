"""Class instrument for #2113: an `old(State<T>)` is found at every child
position of every expression kind an `ensures` may hold.

Code generation saves the cell's value at entry for each `old(State<T>)` in
a function's `ensures`.  It looked for them through a list of expression
kinds of its own, which left out a branch of an `if`, a `match`, a
constructor and most other kinds, so such a contract was an internal error
(E699).  It now walks the clause with `vera.fold.walk`.

The class is read from the node classes (`POSITIONS`): every field, of every
expression class and of the nodes between two expressions (a match arm, a
statement, a handler's clause), that holds a node the fold enters.  Each
position has a clause in `CELLS` or the checker's refusal in `REFUSED`, and
`test_every_position_has_a_cell` fails for a kind added later until it has
one.  A cell runs `bump`, which takes the cell from 4 to 5, under two clauses:
one that is true of the state it names, and one that is not, which must trap,
so a wrong snapshot cannot pass.  `new(State<T>)` is searched for by nothing:
its read is lowered where it stands.  The same cells hold it.
"""

from __future__ import annotations

import dataclasses
import inspect
import typing
from collections.abc import Iterator
from pathlib import Path

import pytest

from tests import pipeline
from vera import ast, fold

pytestmark = pytest.mark.matrix(
    decides=["vera/codegen/contracts.py", "vera/fold.py"])

_LIB = """\
module lib;

public fn same(@Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.0)
  effects(pure)
{
  @Int.0
}
"""

_MAIN = """\
import lib(same);

private fn bump(@Unit -> @Unit)
  requires(true)
  ensures(<clause>)
  effects(<State<Int>>)
{
  put(get(()) + 1)
}

public fn main(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  handle[State<Int>](@Int = 4) {
    get(@Unit) -> { resume(@Int.0) },
    put(@Int) -> { resume(()) }
  } in {
    bump(());
    get(())
  }
}
"""

#: The value `bump`'s cell holds where each form reads it.
VALUE = {"old": 4, "new": 5}


# =====================================================================
# The positions, from the node classes
# =====================================================================

def _node_classes(annotation: object) -> Iterator[type[ast.Node]]:
    """The node classes a field annotated *annotation* may hold."""
    if inspect.isclass(annotation) and issubclass(annotation, ast.Node):
        yield annotation
    for arg in typing.get_args(annotation):
        yield from _node_classes(arg)


def _concrete(cls: type[ast.Node]) -> set[type[ast.Node]]:
    """*cls* and its subclasses in `vera/ast.py`, bar the abstract bases."""
    declared = {c for c in vars(ast).values()
                if inspect.isclass(c) and issubclass(c, cls)
                and c.__module__ == ast.__name__}
    return {c for c in declared
            if not any(b is not c and issubclass(b, c) for b in declared)}


def _positions() -> dict[tuple[str, str], bool]:
    """Every (class, field) an expression is reached through, and whether the
    field holds a tuple of them."""
    found: dict[tuple[str, str], bool] = {}
    todo: list[type[ast.Node]] = list(_concrete(ast.Expr))
    seen: set[type[ast.Node]] = set()
    while todo:
        cls = todo.pop()
        if cls in seen:
            continue
        seen.add(cls)
        hints = typing.get_type_hints(cls)
        for field in dataclasses.fields(cls):
            held = [c for c in _node_classes(hints[field.name])
                    if not issubclass(c, fold.OPAQUE)]
            if held:
                many = any(a is Ellipsis for option in
                           (hints[field.name],
                            *typing.get_args(hints[field.name]))
                           for a in typing.get_args(option))
                found[cls.__name__, field.name] = many
                for c in held:
                    todo.extend(_concrete(c))
    return found


POSITIONS = _positions()


# =====================================================================
# The cells
# =====================================================================

_BOOL_HANDLER = (
    "handle[State<Bool>](@Bool = <init>) { get(@Unit) -> { <get> }, "
    "put(@Bool) -> { resume(()) }<with> } in { <body> }")


def _handler(init: str = "false", get: str = "resume(@Bool.0)",
             with_: str = "", body: str = "get(())") -> str:
    return (_BOOL_HANDLER.replace("<init>", init).replace("<get>", get)
            .replace("<with>", with_ and f" with @Bool = {with_}")
            .replace("<body>", body))


#: One clause or more per position.  `S` is the state form, once in each
#: clause, so each position between it and the clause must be entered.  `V`
#: is the value the clause claims for it.
CELLS: dict[tuple[str, str], tuple[str, ...]] = {
    ("BinaryExpr", "left"): ("S == V",),
    ("BinaryExpr", "right"): ("V == S",),
    ("UnaryExpr", "operand"): ("-S == -V",),
    ("IndexExpr", "collection"): ("[S][0] == V",),
    ("IndexExpr", "index"): ("[0, 1, 2, 3, 4, 5, 6][S] == V",),
    ("InterpolatedString", "parts"): (
        '"\\(S) and \\(1)" == "V and 1"', '"\\(1) and \\(S)" == "1 and V"'),
    ("FnCall", "args"): ("max(S, 0) == V", "max(0, S) == V"),
    ("ConstructorCall", "args"): (
        "Some(S) == Some(V)",
        "match Tuple(1, S) { Tuple(@Int, @Int) -> @Int.0 == V }"),
    ("QualifiedCall", "args"): (
        "handle[Exn<Int>] { throw(@Int) -> { @Int.0 == V } } "
        "in { Exn.throw(S) }",),
    ("ModuleCall", "args"): ("lib::same(S) == V",),
    ("IfExpr", "condition"): ("if S == V then { true } else { false }",),
    ("IfExpr", "then_branch"): ("if true then { S == V } else { true }",),
    ("IfExpr", "else_branch"): ("if false then { true } else { S == V }",),
    ("MatchExpr", "scrutinee"): ("match S { V -> true, _ -> false }",),
    ("MatchExpr", "arms"): (
        "match true { true -> S == V, false -> true }",
        "match false { true -> true, false -> S == V }"),
    ("MatchArm", "body"): (
        "match Some(1) { Some(@Int) -> S == V, None -> true }",),
    ("Block", "statements"): (
        "{ let @Int = S; @Int.0 == V }",
        "{ let @Int = 1; let @Int = S; @Int.0 == V }"),
    ("Block", "expr"): ("{ let @Int = 1; S == V }",),
    ("LetStmt", "value"): ("{ let @Int = S + 1; @Int.0 == V + 1 }",),
    ("LetDestruct", "value"): (
        "{ let Tuple<@Int, @Bool> = Tuple(S, true); @Int.0 == V }",),
    ("ExprStmt", "expr"): ("{ assert(S == V); true }",),
    ("HandleExpr", "state"): (_handler(init="S == V"),),
    ("HandlerState", "init_expr"): (_handler(init="S == V"),),
    ("HandleExpr", "body"): (_handler(body="S == V"),),
    ("HandleExpr", "clauses"): (
        _handler(get="resume(S == V)"),
        _handler(with_="S == V", body="put(true); get(())")),
    ("HandlerClause", "body"): (
        "handle[Exn<Int>] { throw(@Int) -> { S == V } } in { throw(1) }",),
    ("HandlerClause", "state_update"): (
        _handler(with_="S == V", body="put(true); get(())"),),
    ("AssertExpr", "expr"): ("{ assert(S == V); true }",),
    ("AssumeExpr", "expr"): ("{ assume(S == V); true }",),
    ("ForallExpr", "domain"): (
        "forall(@Int, S, fn(@Int -> @Bool) effects(pure) { @Int.0 < V })",),
    ("ExistsExpr", "domain"): (
        "exists(@Int, S, fn(@Int -> @Bool) effects(pure) "
        "{ @Int.0 == V - 1 })",),
    ("ArrayLit", "elements"): ("[S, 0][0] == V", "[0, S][1] == V"),
}

#: The false claim, where the other form's value is not one: a domain of `n`
#: holds 0 to `n - 1`, so `forall` needs a value too small and `exists` one
#: too large.  `assume` is no check, so its clause has no false claim.
FALSE: dict[tuple[str, str], int | None] = {
    ("ForallExpr", "domain"): 3,
    ("ExistsExpr", "domain"): 6,
    ("AssumeExpr", "expr"): None,
}

#: The positions whose every clause the checker refuses, with each clause
#: and its code: a closure's body reads the row the closure writes, so a pure
#: one names no state (E177), and calling one that is not pure is an effect
#: in a contract (E187).
REFUSED: dict[tuple[str, str], tuple[tuple[str, str], ...]] = {
    ("ForallExpr", "predicate"): (
        ("forall(@Int, 3, fn(@Int -> @Bool) effects(pure) { S == V })",
         "E177"),
        ("forall(@Int, 3, fn(@Int -> @Bool) effects(<State<Int>>) "
         "{ S == V })", "E187")),
    ("ExistsExpr", "predicate"): (
        ("exists(@Int, 3, fn(@Int -> @Bool) effects(pure) { S == V })",
         "E177"),
        ("exists(@Int, 3, fn(@Int -> @Bool) effects(<State<Int>>) "
         "{ S == V })", "E187")),
    ("AnonFn", "body"): (
        ("array_fold([1], 0, fn(@Int, @Int -> @Int) effects(pure) { S }) "
         "== V", "E177"),),
}


def _clause(template: str, form: str, value: int) -> str:
    """*template* with the state form at `S` and *value* at `V`."""
    words = {"S": f"{form}(State<Int>)", "V": str(value)}
    out, word = [], ""
    for char in template + "\0":
        if char.isalnum() or char == "_":
            word += char
            continue
        out.append(words.get(word, word))
        word = ""
        out.append(char)
    return "".join(out)[:-1]


def _write(root: Path, clause: str) -> Path:
    return pipeline.write_tree(root, {
        "main.vera": _MAIN.replace("<clause>", clause), "lib.vera": _LIB})


def _holds(value: object, form: type[ast.Node]) -> bool:
    """Whether a *form* node is anywhere in *value*, read off every field:
    not the fold's answer."""
    if isinstance(value, tuple):
        return any(_holds(item, form) for item in value)
    if isinstance(value, form):
        return True
    return dataclasses.is_dataclass(value) and any(
        _holds(getattr(value, f.name), form)
        for f in dataclasses.fields(value))


def _at(value: object, cls: str, field: str, form: type[ast.Node],
        ) -> Iterator[int]:
    """The index the *form* node is reached at in *field* of each *cls* node
    in *value* (0 where the field is no tuple)."""
    if isinstance(value, tuple):
        for item in value:
            yield from _at(item, cls, field, form)
    elif dataclasses.is_dataclass(value):
        if type(value).__name__ == cls:
            held = getattr(value, field)
            items = held if isinstance(held, tuple) else (held,)
            nodes = [i for i in items if not isinstance(i, str)]
            yield from (i for i, item in enumerate(nodes)
                        if _holds(item, form))
        for f in dataclasses.fields(value):
            yield from _at(getattr(value, f.name), cls, field, form)


def _ensures(path: Path) -> ast.Expr:
    program = pipeline.parse(path).program
    [clause] = [c.expr for top in program.declarations
                if isinstance(top.decl, ast.FnDecl) and top.decl.name == "bump"
                for c in top.decl.contracts if isinstance(c, ast.Ensures)]
    return clause


# =====================================================================
# The class
# =====================================================================

def test_every_position_has_a_cell() -> None:
    """A kind or a field added to `vera/ast.py` fails here until it has a
    clause or a refusal."""
    assert not CELLS.keys() & REFUSED.keys()
    assert CELLS.keys() | REFUSED.keys() == POSITIONS.keys()


def test_each_clause_is_at_its_position(tmp_path: Path) -> None:
    """Each clause holds one state form, at the position it is filed under,
    and a tuple's clauses put it at the first item and at a later one."""
    # `Exn.throw` and the module's function take one argument.
    one_item = {("QualifiedCall", "args"), ("ModuleCall", "args")}
    for (cls, field), templates in CELLS.items():
        indices = set()
        for template in templates:
            clause = _ensures(_write(tmp_path, _clause(template, "old", 4)))
            assert sum(isinstance(n, ast.OldExpr)
                       for n in fold.walk(clause)) == 1, template
            found = list(_at(clause, cls, field, ast.OldExpr))
            assert found, (cls, field, template)
            indices.update(found)
        if POSITIONS[cls, field] and (cls, field) not in one_item:
            assert 0 in indices and max(indices) > 0, (cls, field, indices)


_ROWS = [
    pytest.param(form, position, template,
                 id=f"{form}-{position[0]}.{position[1]}-{n}")
    for form in VALUE
    for position, templates in CELLS.items()
    for n, template in enumerate(templates)
]


@pytest.mark.parametrize(("form", "position", "template"), _ROWS)
def test_the_state_form_is_read_at_every_position(
    form: str, position: tuple[str, str], template: str, tmp_path: Path,
) -> None:
    """A true clause verifies, compiles and runs, and a false one traps."""
    true = _write(tmp_path, _clause(template, form, VALUE[form]))
    verified = pipeline.verify(true, reconcile=True)
    assert verified.ok, [d.format() for d in verified.errors]
    assert pipeline.run(true, "main").value == 5

    other = VALUE["new" if form == "old" else "old"]
    false = FALSE.get(position, other)
    if false is None:
        return
    ran = pipeline.run(_write(tmp_path, _clause(template, form, false)), "main")
    assert ran.trap is not None, "a false postcondition passed"
    assert ran.trap.kind == (
        "assertion_failed" if "assert(" in template else "contract_violation")


@pytest.mark.parametrize("form", list(VALUE))
@pytest.mark.parametrize("position", list(REFUSED), ids=".".join)
def test_a_closure_that_names_the_state_is_refused(
    position: tuple[str, str], form: str, tmp_path: Path,
) -> None:
    for template, code in REFUSED[position]:
        checked = pipeline.check(
            _write(tmp_path, _clause(template, form, VALUE[form])))
        assert [d.error_code for d in checked.errors] == [code], template


# =====================================================================
# The reported programs, and a compound cell
# =====================================================================

@pytest.mark.parametrize("clause", [
    "if true then { new(State<Int>) == old(State<Int>) + 1 } else { true }",
    "match old(State<Int>) { 4 -> new(State<Int>) == 5, _ -> false }",
    "match true { true -> new(State<Int>) == old(State<Int>) + 1, "
    "false -> false }",
    "Some(old(State<Int>)) == Some(4)",
], ids=["if-branch", "match-scrutinee", "match-arm", "constructor"])
def test_repro_old_where_the_list_of_kinds_did_not_look(
    clause: str, tmp_path: Path,
) -> None:
    """The four failing rows of the issue's table: each was E699."""
    path = _write(tmp_path, clause)
    verified = pipeline.verify(path, reconcile=True)
    assert verified.ok, [d.format() for d in verified.errors]
    ran = pipeline.cli("run", str(path))
    assert (ran.returncode, ran.stdout) == (0, "5\n"), ran.stderr


_OPTION_CELL = """\
private fn bump(@Unit -> @Unit)
  requires(true)
  ensures(match old(State<Option<Int>>) {
    Some(@Int) -> new(State<Option<Int>>) == Some(@Int.0 + <step>),
    None -> false
  })
  effects(<State<Option<Int>>>)
{
  match get(()) {
    Some(@Int) -> put(Some(@Int.0 + 1)),
    None -> put(None)
  }
}

public fn main(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  handle[State<Option<Int>>](@Option<Int> = Some(4)) {
    get(@Unit) -> { resume(@Option<Int>.0) },
    put(@Option<Int>) -> { resume(()) }
  } in {
    bump(());
    match get(()) {
      Some(@Int) -> @Int.0,
      None -> 0 - 1
    }
  }
}
"""


def test_repro_a_compound_cell_taken_apart_by_a_match() -> None:
    """A cell that holds an `Option` is only taken apart by a `match`."""
    true = _OPTION_CELL.replace("<step>", "1")
    verified = pipeline.verify(true, reconcile=True)
    assert verified.ok, [d.format() for d in verified.errors]
    assert pipeline.run(true, "main").value == 5
    trap = pipeline.run(_OPTION_CELL.replace("<step>", "2"), "main").trap
    assert trap is not None and trap.kind == "contract_violation"


# =====================================================================
# What is no child of the clause
# =====================================================================

def test_a_cell_the_row_lacks_is_never_snapshotted(tmp_path: Path) -> None:
    """The checker reads `old()` inside a clause's own `handle` against the
    row the handler extends, so it accepts a cell `bump` does not declare.
    The walk now finds that `old()`.  The cell has no value at entry, and a
    snapshot of it would be a default nobody wrote: the program is refused,
    as `new()` of the same cell is, and does not run."""
    for form in VALUE:
        compiled = pipeline.compile(_write(
            tmp_path, _handler(init="true", body=f"{form}(State<Bool>)")))
        assert compiled.checked.ok
        assert [d.error_code for d in compiled.errors] == ["E699"], form


@pytest.mark.xfail(strict=True, reason=(
    "a refinement type's predicate is no child expression, so an old() in "
    "one written in an ensures has no snapshot unless another old() of the "
    "cell is found: E699"))
def test_old_in_a_refinement_written_in_the_clause(tmp_path: Path) -> None:
    path = _write(tmp_path, "{ let @{ @Int | @Int.0 == old(State<Int>) } = 4; "
                            "true }")
    errors = pipeline.compile(path).errors
    assert "E699" not in [d.error_code for d in errors]


@pytest.mark.xfail(strict=True, reason=(
    "a closure is lifted to a function of its own, which holds none of the "
    "enclosing function's snapshots: E699"))
def test_old_in_a_closure_the_clause_builds_and_does_not_call(
    tmp_path: Path,
) -> None:
    path = _write(tmp_path, "{ let @Reads = fn(@Int -> @Int) "
                            "effects(<State<Int>>) { old(State<Int>) }; true }")
    source = path.read_text(encoding="utf-8").replace(
        "import lib(same);\n",
        "import lib(same);\n\n"
        "type Reads = fn(Int -> Int) effects(<State<Int>>);\n")
    compiled = pipeline.compile(pipeline.write_tree(
        tmp_path, {"main.vera": source}))
    if not compiled.checked.ok:
        return
    assert "E699" not in [d.error_code for d in compiled.errors]
