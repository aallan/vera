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

Both forms name a cell of the function's own row (spec §7.9.2).  Where the
clause cannot read that cell the checker refuses the form (E191): in a type,
in a closure, and where a handler's cell of the same family is the innermost.
`PLACES` are those, each holding every clause of `CELLS`, so every cell of the
class either runs and agrees with the contract or is refused at check.  None
is E699.

A function may have several `ensures` clauses and several cells, so the
class has those two dimensions as well (`CELL_ROWS`).  A form gets two
diagnostics exactly when it has two independent faults, at each place and for
each effect it may name (`EFFECTS`): a wrong place outside every `ensures`,
and an effect with no state.  A fault that follows from another is not
reported beside it.
"""

from __future__ import annotations

import dataclasses
import inspect
import itertools
import re
import sys
import typing
from collections.abc import Iterator
from pathlib import Path

import pytest

from tests import pipeline
from vera import ast, fold
from vera.checker.core import TypeChecker

pytestmark = pytest.mark.matrix(
    decides=["vera/codegen/contracts.py", "vera/fold.py",
             "vera/checker/expressions.py", "vera/obligations/cache.py",
             "vera/wasm/operators.py"])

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

type Reads = fn(Int -> Bool) effects(<State<Int>>);

type Tests = fn(Int -> Bool) effects(pure);

type Count = Int;

type Pos = { @Int | @Int.0 > 0 };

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

#: The positions whose every clause the checker refuses: a predicate and a
#: closure's body are lifted or run once an index, and read no cell of the
#: function's (E191).  A predicate whose row names the state is refused for
#: that too: it performs an effect in a contract (E187).
REFUSED: dict[tuple[str, str], tuple[tuple[str, set[str]], ...]] = {
    ("ForallExpr", "predicate"): (
        ("forall(@Int, 3, fn(@Int -> @Bool) effects(pure) { S == V })",
         {"E191"}),
        ("forall(@Int, 3, fn(@Int -> @Bool) effects(<State<Int>>) "
         "{ S == V })", {"E187", "E191"})),
    ("ExistsExpr", "predicate"): (
        ("exists(@Int, 3, fn(@Int -> @Bool) effects(pure) { S == V })",
         {"E191"}),
        ("exists(@Int, 3, fn(@Int -> @Bool) effects(<State<Int>>) "
         "{ S == V })", {"E187", "E191"})),
    ("AnonFn", "body"): (
        ("array_fold([1], 0, fn(@Int, @Int -> @Int) effects(pure) { S }) "
         "== V", {"E191"}),),
}


def _int_handler(cell: str = "Int", init: str = "77",
                 get: str = "resume(@<cell>.0)", with_: str = "@<cell>.0",
                 body: str = "get(()) == 77") -> str:
    """A `handle` of a cell of the clause's own, which starts at 77."""
    return ("handle[State<<cell>>](@<cell> = <init>) { get(@Unit) -> "
            "{ <get> }, put(@<cell>) -> { resume(()) } with @<cell> = <with> "
            "} in { <body> }").replace("<init>", init).replace(
                "<get>", get).replace("<with>", with_).replace(
                "<body>", body).replace("<cell>", cell)


#: The places in a clause where neither form can name the function's cell:
#: each holds a Bool expression at `B`, and the words its refusal says.
PLACES: dict[str, tuple[str, str]] = {
    "type": ("{ let @{ @Int | B } = 4; true }", "in a type"),
    "closure-pure": (
        "{ let @Tests = fn(@Int -> @Bool) effects(pure) { B }; true }",
        "in the body of an anonymous function"),
    "closure-state": (
        "{ let @Reads = fn(@Int -> @Bool) effects(<State<Int>>) { B }; true }",
        "in the body of an anonymous function"),
    "handler-body": (_int_handler(body="B"), "inside handle[State<Int>]"),
    "handler-clause": (
        _int_handler(get="resume(if B then { 1 } else { 0 })"),
        "inside handle[State<Int>]"),
    "handler-with": (
        _int_handler(with_="if B then { 1 } else { 0 }",
                     body="put(1); get(()) == 1"),
        "inside handle[State<Int>]"),
    "handler-of-an-alias": (
        _int_handler("Count", body="B"), "inside handle[State<Count>]"),
    # The clause of an outer handler runs where its operation is performed:
    # here, in a clause of the nested handler, under the nested cell.
    "clause-run-under-a-handler": (
        _handler(get="resume(B)", body=_int_handler(
            get="resume(if get(()) then { 1 } else { 0 })",
            body="get(()) == 1")),
        "in a clause of handle[State<Bool>], which encloses "
        "handle[State<Int>]"),
    # Refused for the whole clause (spec §7.9.2: "an operation performed
    # before the nested handler starts does not exempt it"), though this one
    # runs before the nested cell exists.
    "clause-run-before-a-nested-handler": (
        _handler(get="resume(B)", body=(
            "let @Bool = get(()); " + _int_handler() + " && @Bool.0")),
        "in a clause of handle[State<Bool>], which encloses "
        "handle[State<Int>]"),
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
    for template, codes in REFUSED[position]:
        checked = pipeline.check(
            _write(tmp_path, _clause(template, form, VALUE[form])))
        assert {d.error_code for d in checked.errors} == codes, template


@pytest.mark.parametrize("place", list(PLACES))
@pytest.mark.parametrize(("form", "position", "template"), _ROWS)
def test_the_state_form_is_refused_at_every_position_of_a_refused_place(
    form: str, position: tuple[str, str], template: str, place: str,
    tmp_path: Path,
) -> None:
    """The form is found under every kind of expression in each place, and
    refused once, for the place it is in."""
    holder, words = PLACES[place]
    bool_ = "(" + template + ")" if template[0] not in "{h" else template
    checked = pipeline.check(_write(
        tmp_path, _clause(holder.replace("B }", bool_ + " }").replace(
            "if B ", f"if {bool_} ").replace("(B)", f"({bool_})"),
            form, VALUE[form])))
    refused = [d for d in checked.errors if d.error_code == "E191"]
    assert len(refused) == 1, [d.format() for d in checked.errors]
    assert refused[0].description.startswith(
        f"{form}(State<Int>) is written {words}"), refused[0].description
    assert "E699" not in [d.error_code for d in checked.errors]


@pytest.mark.parametrize("form", list(VALUE))
@pytest.mark.parametrize("clause", [
    _int_handler(init="S", body="get(()) == V"),
    _int_handler("Pos", body="S == V"),
    "handle[Exn<Int>] { throw(@Int) -> { S == V } } in { "
    + _int_handler(body="throw(1)") + " }",
    _handler(get="resume(S == V)") + " && " + _int_handler(),
], ids=["initial-value", "another-family", "exn-clause", "handler-beside"])
def test_a_form_beside_a_handler_reads_the_function_s_cell(
    clause: str, form: str, tmp_path: Path,
) -> None:
    """What is not refused: a handler's initial value is evaluated before its
    cell is, a refined cell is another cell, and a `throw` leaves the nested
    handler before its clause runs.  Each reads the function's cell."""
    true = _write(tmp_path, _clause(clause, form, VALUE[form]))
    checked = pipeline.check(true)
    assert checked.ok, [d.format() for d in checked.errors]
    assert pipeline.run(true, "main").value == 5
    for wrong in (77, VALUE["new" if form == "old" else "old"]):
        trap = pipeline.run(
            _write(tmp_path, _clause(clause, form, wrong)), "main").trap
        assert trap is not None and trap.kind == "contract_violation", wrong


@pytest.mark.parametrize("form", list(VALUE))
@pytest.mark.parametrize("clause", [
    "{ let @Int = S; forall(@Int, 3, fn(@Int -> @Bool) effects(pure) "
    "{ @Int.1 == V }) }",
    "{ let @Int = S; " + _int_handler(body="@Int.0 == V") + " }",
    "{ let @Int = S; " + _handler(get="resume(@Int.0 == V)") + " }",
    "{ let @{ @Int | @Int.0 > 0 } = V; S == V }",
], ids=["closure", "handler", "clause", "type"])
def test_what_the_fix_says_compiles_and_reads_the_function_s_cell(
    clause: str, form: str, tmp_path: Path,
) -> None:
    true = _write(tmp_path, _clause(clause, form, VALUE[form]))
    assert pipeline.run(true, "main").value == 5
    trap = pipeline.run(
        _write(tmp_path, _clause(clause, form, 9)), "main").trap
    assert trap is not None and trap.kind == "contract_violation"


#: A program that writes the form outside every `ensures`, at `S`, by where.
OUTSIDE: dict[str, str] = {
    "requires": "requires(S == 1)",
    "decreases": "requires(true)\n  ensures(true)\n  decreases(S)",
    "parameter": "{ @Int | @Int.0 == S }",
    "return": "{ @Unit | S == 1 }",
    "body": "S;",
    "closure": "let @Tests = fn(@Int -> @Bool) effects(pure) { S == 1 };",
    "local-type": "let @{ @Int | @Int.0 == S } = 1;",
    "alias": "type Odd = { @Int | @Int.0 == S };",
    "constructor": "private data Box { MkBox({ @Int | @Int.0 == S }) }",
    "invariant": "private data Box invariant(S == 1) { MkBox(Int) }",
    "operation": "effect Ask { op ask({ @Int | @Int.0 == S } -> Unit); }",
}


#: What a form may name, under a row of `State<Int>` and `IO`: the
#: function's cell, a cell it lacks, and an effect with no state, declared
#: and not, each with the code that refuses it inside an `ensures`.
EFFECTS: dict[str, str | None] = {
    "State<Int>": None, "State<Bool>": "E177", "IO": "E189",
    "Exn<Int>": "E189"}

#: Every code `_check_state_forms` gives.
STATE_FORM_CODES = {"E174", "E175", "E177", "E189", "E191"}


def _state_form_errors(program: str) -> list[str | None]:
    return [d.error_code for d in pipeline.check(program).errors
            if d.error_code in STATE_FORM_CODES]


@pytest.mark.parametrize("effect", list(EFFECTS))
@pytest.mark.parametrize("form", list(VALUE))
@pytest.mark.parametrize("where", list(OUTSIDE))
def test_a_form_outside_every_ensures_is_refused(
    where: str, form: str, effect: str,
) -> None:
    """For its place, and for an effect with no state too, which is wrong
    wherever the form stands.  Not for a cell the row lacks (E177): no cell
    is being read there, so no change to the row helps until it is moved."""
    written = OUTSIDE[where]
    program = """\
type Tests = fn(Int -> Bool) effects(pure);

<top>

public fn f(@<parameter> -> @<return>)
  <contract>
  effects(<State<Int>, IO>)
{
  <body>
  ()
}
"""
    holes = {"top": "", "parameter": "Int", "return": "Unit", "body": "",
             "contract": "requires(true)\n  ensures(true)"}
    holes[{"requires": "contract", "decreases": "contract",
           "closure": "body", "local-type": "body", "alias": "top",
           "constructor": "top", "invariant": "top", "operation": "top",
           }.get(where, where)] = (
        written + "\n  ensures(true)" if where == "requires" else written)
    for name, text in holes.items():
        program = program.replace(f"<{name}>", text)
    source = _clause(program, form, 0).replace(
        f"{form}(State<Int>)", f"{form}({effect})")
    assert _state_form_errors(source) == [
        "E174" if form == "old" else "E175",
        *(["E189"] if EFFECTS[effect] == "E189" else [])]


@pytest.mark.parametrize("effect", list(EFFECTS))
@pytest.mark.parametrize("form", list(VALUE))
@pytest.mark.parametrize("place", ["clause", *PLACES])
def test_a_form_in_an_ensures_gets_one_diagnostic(
    place: str, form: str, effect: str,
) -> None:
    """An effect with no state or a cell the function lacks is refused for
    that, wherever in the clause it is, and a cell the function has for the
    place the clause cannot read it in."""
    holder = "B" if place == "clause" else PLACES[place][0]
    claim = f"{form}({effect}) == {form}({effect})"
    clause = "".join(
        f"({claim})" if word == "B" else word
        for word in re.split(r"\b", holder))
    source = _MAIN.replace("import lib(same);\n", "").replace(
        "<clause>", clause).replace(
            "effects(<State<Int>>)\n{\n  put", "effects(<State<Int>, IO>)\n{\n"
            "  put")
    code = EFFECTS[effect] or (None if place == "clause" else "E191")
    assert _state_form_errors(source) == ([code, code] if code else [])


# =====================================================================
# Several clauses, and several cells
# =====================================================================

#: Each cell's type, and its value where each form reads it.
CELL_VALUES: dict[str, dict[str, str]] = {
    "Int": {"old": "4", "new": "5"},
    "Bool": {"old": "true", "new": "false"},
}

_TWO_CELLS = """\
private fn flip(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<State<Bool>>)
{
  put(false)
}

private fn step(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<State<Int>>)
{
  put(get(()) + 1)
}

private fn two(@Unit -> @Unit)
  requires(true)
  <ensures>
  effects(<<row>>)
{
  flip(());
  step(())
}

public fn main(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  handle[State<Bool>](@Bool = true) {
    get(@Unit) -> { resume(@Bool.0) },
    put(@Bool) -> { resume(()) }
  } in {
    handle[State<Int>](@Int = 4) {
      get(@Unit) -> { resume(@Int.0) },
      put(@Int) -> { resume(()) }
    } in {
      two(());
      11
    }
  }
}
"""

#: Each order the row may declare the two cells in, with the reads the
#: contract makes: one form of one cell, one form of both, or all four.
CELL_ROWS = [
    pytest.param(row, reads, id="-".join(
        [*row, "reads", *(f"{form}{cell}" for form, cell in reads)]))
    for row in itertools.permutations(CELL_VALUES)
    for reads in (
        *(((form, cell),) for form in VALUE for cell in CELL_VALUES),
        *(tuple((form, cell) for cell in cells) for form in VALUE
          for cells in itertools.permutations(CELL_VALUES)),
        tuple(itertools.product(VALUE, CELL_VALUES)))
]


def _two_cells(row: tuple[str, ...], clauses: list[str]) -> str:
    return _TWO_CELLS.replace(
        "<row>", ", ".join(f"State<{cell}>" for cell in row)).replace(
        "<ensures>", "\n  ".join(f"ensures({c})" for c in clauses))


@pytest.mark.parametrize("layout", ["one-clause", "a-clause-each",
                                    "after-another-clause"])
@pytest.mark.parametrize(("row", "reads"), CELL_ROWS)
def test_each_cell_is_read_in_every_clause(
    row: tuple[str, ...], reads: tuple[tuple[str, str], ...], layout: str,
) -> None:
    """Every read is of its own cell, in whichever clause it is and whatever
    the row declares first: all true runs, and one false read traps."""
    def program(wrong: int | None) -> str:
        claims = []
        for n, (form, cell) in enumerate(reads):
            other = "new" if form == "old" else "old"
            value = CELL_VALUES[cell][other if n == wrong else form]
            claims.append(f"{form}(State<{cell}>) == {value}")
        if layout == "one-clause":
            claims = [" && ".join(f"({claim})" for claim in claims)]
        elif layout == "after-another-clause":
            claims = ["true", "1 + 1 == 2", *claims]
        return _two_cells(row, claims)

    assert pipeline.run(program(None), "main").value == 11
    for n in range(len(reads)):
        trap = pipeline.run(program(n), "main").trap
        assert trap is not None and trap.kind == "contract_violation", n


@pytest.mark.parametrize("form", list(VALUE))
@pytest.mark.parametrize("at", range(3))
def test_a_form_is_read_in_each_of_several_clauses(
    at: int, form: str, tmp_path: Path,
) -> None:
    """One clause of three reads the state, at each position."""
    for value, holds in ((VALUE[form], True), (9, False)):
        clauses = ["1 + 1 == 2"] * 3
        clauses[at] = _clause("S == V", form, value)
        ran = pipeline.run(
            _write(tmp_path, ")\n  ensures(".join(clauses)), "main")
        if holds:
            assert ran.value == 5
        else:
            assert ran.trap is not None
            assert ran.trap.kind == "contract_violation"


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
# Where the clause cannot read the function's cell
# =====================================================================

def _codes(path: Path) -> list[str | None]:
    return [d.error_code for d in pipeline.check(path).errors]


def test_repro_old_in_a_refinement_written_in_the_clause(
    tmp_path: Path,
) -> None:
    """`vera check` accepted it, and it was E699."""
    assert _codes(_write(
        tmp_path, "{ let @{ @Int | @Int.0 == old(State<Int>) } = 4; true }",
    )) == ["E191"]


def test_repro_old_in_a_closure_the_clause_builds_and_does_not_call(
    tmp_path: Path,
) -> None:
    """`vera check` accepted it, and it was E699."""
    assert _codes(_write(
        tmp_path, "{ let @Reads = fn(@Int -> @Bool) effects(<State<Int>>) "
                  "{ old(State<Int>) == 4 }; true }")) == ["E191"]


@pytest.mark.parametrize("form", list(VALUE))
def test_repro_a_cell_only_the_clause_s_own_handler_has(
    form: str, tmp_path: Path,
) -> None:
    """The row check read the row the handler extends, so `vera check`
    accepted a cell `bump` does not declare, and it was E699."""
    path = _write(tmp_path, _handler(init="true", body=f"{form}(State<Bool>)"))
    [error] = pipeline.check(path).errors
    assert error.error_code == "E177"
    assert "Declared: State<Int>." in error.description


@pytest.mark.parametrize("value", [77, 5, 78])
def test_repro_new_under_the_clause_s_own_handler(
    value: int, tmp_path: Path,
) -> None:
    """`new` read the handler's cell: `== 77` passed at run time, where the
    state after the call is 5, and `== 5` trapped."""
    assert _codes(_write(tmp_path, _int_handler(
        body=f"new(State<Int>) == {value}"))) == ["E191"]


def test_repro_new_in_a_clause_run_under_a_nested_handler(
    tmp_path: Path,
) -> None:
    """The `Bool` handler's `get` clause runs where the nested handler's
    clause performs it, so `new` read the nested cell: `== 77` passed."""
    holder, _ = PLACES["clause-run-under-a-handler"]
    assert _codes(_write(tmp_path, holder.replace(
        "(B)", "(new(State<Int>) == 77)"))) == ["E191"]


def test_repro_a_form_in_a_body_closure_is_refused_once() -> None:
    """`old` in a closure of the body, whose own row has the cell and whose
    function's row has none: E174, and E177 with a row change that would not
    help."""
    [error] = pipeline.check("""\
type R = fn(Int -> Int) effects(<State<Int>>);

public fn main(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @R = fn(@Int -> @Int) effects(<State<Int>>) { old(State<Int>) };
  1
}
""").errors
    assert error.error_code == "E174"


def test_repro_old_in_a_later_ensures(tmp_path: Path) -> None:
    """A search of the first `ensures` alone is E699 here."""
    path = _write(tmp_path, "true)\n"
                  "  ensures(match new(State<Int>) { 5 -> true, _ -> false })\n"
                  "  ensures(old(State<Int>) == 4")
    assert pipeline.run(path, "main").value == 5


def test_repro_old_of_two_cells() -> None:
    """A snapshot of the first `old()` family alone is E699 here."""
    assert pipeline.run(_two_cells(("Int", "Bool"), [
        "match Tuple(old(State<Bool>), old(State<Int>), new(State<Int>)) "
        "{ Tuple(@Bool, @Int, @Int) -> "
        "@Bool.0 && @Int.1 == 4 && @Int.0 == 5 }"]), "main").value == 11


# =====================================================================
# A type parameter's cell
# =====================================================================

_KEEP = """\
private forall<T> fn keep(@T -> @Unit)
  requires(true)
  ensures(<clause>)
  effects(<State<Int>>)
{
  put(5)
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
    keep(<argument>);
    get(())
  }
}
"""

_T_HANDLER = ("handle[State<T>](@T = @T.0) { get(@Unit) -> { resume(@T.0) }, "
              "put(@T) -> { resume(()) } } in { <body> }")

#: A clause with a form at `S` under a type parameter's cell, the words for
#: its place, and why the cell may be the function's.
_MAY_HIDE = {
    "body": (
        _T_HANDLER.replace("<body>", "S == V"), "inside handle[State<T>]",
        "handle[State<T>]",
        "A generic function is checked once for every instantiation, and at "
        "T = Int the handler's cell is of that family and hides the "
        "function's until the handler ends."),
    "clause": (
        _handler(get="resume(S == V)", body=_T_HANDLER.replace(
            "<body>", "true") + " && get(())"),
        "in a clause of handle[State<Bool>], which encloses handle[State<T>]",
        "handle[State<Bool>]",
        "A handler's clause runs where its operation is performed.  A "
        "generic function is checked once for every instantiation, and at "
        "T = Int, under handle[State<T>], the cell of that handler hides the "
        "function's."),
}


@pytest.mark.parametrize("form", list(VALUE))
@pytest.mark.parametrize("where", list(_MAY_HIDE))
def test_repro_a_type_parameter_s_cell_may_hide_the_function_s(
    where: str, form: str,
) -> None:
    """The text said that the handler's cell hides the function's, which is
    untrue where the function is only called at `T = Bool`.  What the fix
    says reads the function's cell at both."""
    clause, words, outside, why = _MAY_HIDE[where]
    value = VALUE[form]
    for argument in ("true", "77"):
        def program(text: str, claim: int) -> str:
            return _clause(_KEEP.replace("<clause>", text).replace(
                "<argument>", argument), form, claim)
        [error] = pipeline.check(program(clause, value)).errors
        assert error.error_code == "E191"
        assert error.description == (
            f"{form}(State<Int>) is written {words}, whose cell may hide the "
            f"function's own cell.")
        assert error.rationale == (
            f"{form}(State<Int>) is the value of the function's State<Int> "
            f"cell {'before' if form == 'old' else 'after'} the call. {why}")
        assert error.fix == (
            f"Bind the value with a let in the ensures clause, outside the "
            f"{outside}, and use the binding there: `let @Int = "
            f"{form}(State<Int>);`.")

        fixed = ("{ let @Int = S; " + clause.replace("S == V", "@Int.0 == V")
                 + " }")
        assert pipeline.run(program(fixed, value), "main").value == 5
        trap = pipeline.run(program(fixed, 9), "main").trap
        assert trap is not None and trap.kind == "contract_violation"


def test_a_concrete_cell_in_a_generic_hides_only_its_own_family() -> None:
    """`State<Bool>` is no instantiation's `State<Int>`, and `State<Int>` is
    the function's at every one."""
    for clause, codes in (
            (_handler(body="S == 5"), []),
            (_int_handler(body="S == 5"), ["E191"])):
        errors = pipeline.check(_clause(_KEEP.replace(
            "<clause>", clause).replace("<argument>", "true"),
            "new", 5)).errors
        assert [d.error_code for d in errors] == codes
        assert all(d.description.endswith(
            "where it cannot name the function's own cell.") for d in errors)


# =====================================================================
# The work of the check
# =====================================================================

def _nest(depth: int) -> str:
    """*depth* handlers, each with a form in a clause and the next in its
    handled body."""
    clause = "true"
    for _ in range(depth):
        clause = _handler(get="resume(S == V)", body=clause)
    return clause


def _in_a_handler_beside(n: int) -> str:
    """*n* forms in one clause of a handler whose body holds *n* others."""
    return _handler(
        get="resume(" + " && ".join(["S == V"] * n) + ")",
        body=" && ".join([_handler()] * n))


@pytest.mark.parametrize("shape", [
    pytest.param(lambda n: " && ".join(["S == V"] * n), id="flat"),
    pytest.param(lambda n: _handler(body=" && ".join(["S == V"] * n)),
                 id="handled-body"),
    pytest.param(lambda n: _int_handler(body=" && ".join(["S == V"] * n)),
                 id="refused"),
    pytest.param(_in_a_handler_beside, id="clause-beside-handlers"),
    pytest.param(_nest, id="nested-handlers"),
])
def test_repro_the_check_of_the_forms_is_linear_in_their_number(
    shape: typing.Callable[[int], str], monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Each form walked the whole clause again, and each handler around it:
    200 pairs took 2.3 s.  The work is the calls Python makes under
    `_check_state_forms`, so no clock is read: twice the forms is twice the
    calls, where a walk for each form is four times."""
    checked = TypeChecker._check_state_forms
    calls = 0

    def count(frame: object, event: str, arg: object) -> None:
        nonlocal calls
        calls += event in ("call", "c_call")

    def counted(self: TypeChecker, root: ast.Node, *,
                postcondition: bool = False) -> None:
        before = sys.getprofile()
        sys.setprofile(count)
        try:
            checked(self, root, postcondition=postcondition)
        finally:
            sys.setprofile(before)

    monkeypatch.setattr(TypeChecker, "_check_state_forms", counted)
    work = []
    for n in (20, 40):
        calls = 0
        pipeline.check(_MAIN.replace("import lib(same);\n", "").replace(
            "<clause>", _clause(shape(n), "old", 4)))
        work.append(calls)
    assert work[0] > 20, "the check was not counted"
    assert work[1] < 2.5 * work[0], work
