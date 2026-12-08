"""A narrowing into a recursive data type is obligated at the recursive
position (#1930, spec §2.6.4).

A value given a type meets that type at every position, at every depth.
Where a `Chain<Int>` is bound, passed or taken apart at `Chain<Small>`, the
first link is a row of its own and so is the tail: the tail is held to
`Chain<Small>` whole, the one row standing for every level below it.  Before
the fix the obligation table cut the walk at the recursive position
(`_Builder._refined_paths` returned at a type it had already seen), so the
tail had no row and `vera verify` passed, all Tier 1, a program whose run
then stopped on `second`'s postcondition.

The tail's row is proved only for a value that already has the type there;
any other is undecided (`refines_K` has no definition below the first level)
and, with no run-time check below the head, disclosed (`E506`).  A value of
the same type at the position has no row: the forwarding controls stay
proved with no warning.

Each `repro` test below is red at `main` a199bd1e for the reason it exists.
The class instrument is `tests/test_recursive_position_matrix_1930.py`.
"""

from __future__ import annotations

from vera.obligations import table as obligation_table
from vera.types import AdtType

from tests import pipeline

FILE = "recursive_position_1930.vera"

HEAD = """\
type Small = { @Int | @Int.0 < 10 };

private data Chain<T> {
  Link(T, Chain<T>),
  End
}

private fn second(@Chain<Small> -> @Int)
  requires(true)
  ensures(@Int.result < 10)
  effects(pure)
{
  match @Chain<Small>.0 {
    Link(@Int, @Chain<Small>) -> match @Chain<Small>.0 {
      Link(@Int, @Chain<Small>) -> @Int.0,
      End -> 0
    },
    End -> 0
  }
}
"""


def _go(body: str, param: str = "@Int", ensures: str = "true") -> str:
    return HEAD + f"""
public fn go({param} -> @Int)
  requires(true)
  ensures({ensures})
  effects(pure)
{{
{body}
}}
"""


LET = _go("""\
  let @Chain<Int> = Link(1, Link(@Int.0, End));
  let @Chain<Small> = @Chain<Int>.0;
  second(@Chain<Small>.0)""")

MATCH_BINDER = _go("""\
  let @Chain<Int> = Link(1, Link(1, Link(@Int.0, End)));
  match @Chain<Int>.0 {
    Link(@Int, @Chain<Small>) -> second(@Chain<Small>.0),
    End -> 0
  }""")

DESTRUCTURE = _go("""\
  let @Chain<Int> = Link(1, Link(@Int.0, End));
  let Tuple<@Int, @Chain<Small>> = Tuple(0, @Chain<Int>.0);
  second(@Chain<Small>.0)""")

ARGUMENT = _go("""\
  let @Chain<Int> = Link(1, Link(@Int.0, End));
  second(@Chain<Int>.0)""")

FORWARD_PARAMETER = _go("""\
  let @Chain<Small> = @Chain<Small>.0;
  second(@Chain<Small>.0)""", param="@Chain<Small>", ensures="@Int.result < 10")

FORWARD_CALL_RESULT = HEAD + """
private fn same(@Chain<Small> -> @Chain<Small>)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Chain<Small>.0
}

public fn go(@Chain<Small> -> @Int)
  requires(true)
  ensures(@Int.result < 10)
  effects(pure)
{
  let @Chain<Small> = same(@Chain<Small>.0);
  second(same(@Chain<Small>.0))
}
"""


def _line(source: str, text: str) -> int:
    return next(i for i, ln in enumerate(source.splitlines(), 1) if text in ln)


def _assert_tail_obligated(source: str, at: str) -> None:
    """The narrowing on the line holding *at* is not all Tier 1 in
    silence: a `refine_bind` row there is refused or disclosed, with its
    diagnostic, and the run at 50 (the second link out of `Small`) stops on
    `second`'s postcondition, the evidence that a clean verdict was
    wrong."""
    line = _line(source, at)
    verified = pipeline.verify(source, file=FILE, reconcile=True)
    assert verified.ran
    rows = [o for o in verified.obligations
            if o.kind == "refine_bind" and o.line == line]
    assert any(o.status in ("tier3_unguarded", "violated") for o in rows), (
        f"line {line}: {[(o.expr_text, o.status) for o in rows]}")
    codes = {d.error_code for d in verified.diagnostics
             if d.location.line == line}
    assert codes & {"E505", "E506"}, codes
    assert not {d.error_code for d in verified.diagnostics} & {"E541", "W004"}
    ran = pipeline.run(source, "go", [50], file=FILE)
    assert ran.trap is not None
    assert pipeline.run(source, "go", [5], file=FILE).value == 5


def test_repro_1930_a_let_is_obligated_below_the_first_link() -> None:
    _assert_tail_obligated(LET, "let @Chain<Small> = @Chain<Int>.0;")


def test_repro_1930_a_match_binder_is_obligated_below_the_first_link() -> None:
    _assert_tail_obligated(MATCH_BINDER, "Link(@Int, @Chain<Small>) -> second")


def test_repro_1930_a_destructure_is_obligated_below_the_first_link() -> None:
    _assert_tail_obligated(DESTRUCTURE, "let Tuple<@Int, @Chain<Small>>")


def test_repro_1930_an_argument_is_obligated_below_the_first_link() -> None:
    _assert_tail_obligated(ARGUMENT, "second(@Chain<Int>.0)")


def test_repro_1930_the_tails_row_holds_it_to_the_data_type() -> None:
    """The row's shape: at the `let`, beside the first link's `Link.0` row
    (held to `Small`), one row at `Link.1` held to `Chain<Small>` itself,
    unguarded (no check reads below a value's head)."""
    table = obligation_table.build(pipeline.typed(LET, file=FILE))
    line = _line(LET, "let @Chain<Small> = @Chain<Int>.0;")
    rows = {r.path: r for r in table.rows
            if r.kind == "refine_bind" and r.node.span is not None
            and r.node.span.line == line}
    assert set(rows) == {("Chain$Link.0",), ("Chain$Link.1",)}, set(rows)
    tail = rows[("Chain$Link.1",)]
    assert isinstance(tail.target, AdtType) and tail.target.name == "Chain"
    assert not tail.guard.check


def test_the_tails_goal_is_what_a_value_of_the_type_holds_there() -> None:
    """The goal of the tail's row is what a value of `Chain<Small>` holds
    of its tail (`_recursive_refinement_fact`): a parameter of the type
    meets it by identity once it is a `Link`, and a model of nothing else
    does (no definition, no axiom)."""
    import z3

    from vera import ast
    from vera.verifier import CalleeScope, ContractVerifier

    typed = pipeline.check(LET, file=FILE).typed
    verifier = ContractVerifier(typed, source=LET)
    verifier.register_program(typed.program)
    decl = next(d.decl for d in typed.program.declarations
                if isinstance(d.decl, ast.FnDecl) and d.decl.name == "second")
    ty = verifier._written_type(decl.params[0])
    assert isinstance(ty, AdtType)
    smt = verifier._fresh_smt(
        CalleeScope(verifier.env, verifier.env.lookup_function))
    p = smt.declare_adt("p", ty)
    assert p is not None
    held, complete = verifier._nested_refinement_facts(smt, ty, p)
    assert complete
    tail = p.sort().accessor(0, 1)(p)
    goal = verifier._recursive_position_goal(smt, ty, tail)
    assert goal is not None
    is_link = p.sort().recognizer(0)(p)
    solver = z3.Solver()
    solver.add(*held, is_link, z3.Not(goal))
    assert solver.check() == z3.unsat
    solver = z3.Solver()
    solver.add(is_link, z3.Not(goal))
    assert solver.check() == z3.sat


def _assert_proved_clean(source: str) -> None:
    verified = pipeline.verify(source, file=FILE, reconcile=True)
    assert verified.ok, verified.errors
    assert not verified.warnings, [d.error_code for d in verified.warnings]
    assert verified.obligations
    assert all(o.status == "verified" for o in verified.obligations), [
        (o.kind, o.expr_text, o.status) for o in verified.obligations]
    table = obligation_table.build(pipeline.typed(source, file=FILE))
    assert not [r for r in table.rows if isinstance(r.target, AdtType)]


def test_a_forwarded_parameter_of_the_type_stays_proved() -> None:
    _assert_proved_clean(FORWARD_PARAMETER)


def test_a_forwarded_call_result_of_the_type_stays_proved() -> None:
    _assert_proved_clean(FORWARD_CALL_RESULT)
