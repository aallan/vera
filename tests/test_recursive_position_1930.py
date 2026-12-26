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

import pytest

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


def _records_at(source: str, at: str) -> tuple[
        list[tuple[str, str, str]], set[str], set[str]]:
    """The `refine_bind` records on the line holding *at*, as `(position,
    status, code)` with the position the record's `[...]` suffix; the codes
    of the diagnostics on that line; and every diagnostic code."""
    line = _line(source, at)
    verified = pipeline.verify(source, file=FILE, reconcile=True)
    assert verified.ran
    records = sorted(
        (o.expr_text.rpartition(" ")[2], o.status, o.error_code or "")
        for o in verified.obligations
        if o.kind == "refine_bind" and o.line == line)
    return (records,
            {d.error_code for d in verified.diagnostics
             if d.location.line == line},
            {d.error_code for d in verified.diagnostics})


def _assert_tail_obligated(source: str, at: str) -> None:
    """The narrowing on the line holding *at* is not all Tier 1 in
    silence: the first link, which is 1, is proved, and the tail is
    disclosed (`E506`), never refused, since nothing can refute the
    undefined `refines_K`; and the run at 50 (the second link out of
    `Small`) stops on `second`'s postcondition, the evidence that a clean
    verdict was wrong."""
    records, codes, every = _records_at(source, at)
    assert records == [("[Link.0]", "verified", ""),
                       ("[Link.1]", "tier3_unguarded", "E506")], records
    assert codes == {"E506"}, codes
    assert not every & {"E541", "W004"}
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


def test_repro_1930_a_refused_first_link_keeps_its_refusal_beside_the_tail(
) -> None:
    """Where the first link is out of `Small` as well, it is refused
    (`E505`) as at `main`, and the tail beside it is disclosed: the tail's
    rule (an undecided `refines_K` is Tier 3) is the recursive row's alone,
    and a refutation of a link's own refinement stays a refusal."""
    source = _go("""\
  let @Chain<Int> = Link(@Int.0, Link(@Int.0, End));
  let @Chain<Small> = @Chain<Int>.0;
  second(@Chain<Small>.0)""")
    records, codes, _ = _records_at(source, "let @Chain<Small> =")
    assert records == [("[Link.0]", "violated", "E505"),
                       ("[Link.1]", "tier3_unguarded", "E506")], records
    assert codes == {"E505", "E506"}, codes


#: Where a value is given `Chain<Small>`: its statements, and the text of
#: the narrowing's line.
_SITES = {
    "let": "  let @Chain<Small> = <v>;\n  0",
    "argument": "  second(<v>)",
    "return": "  <v>",
}


def _at_site(site: str, first: str, value: str) -> list[tuple[str, str, str]]:
    """The component records of *value* given `Chain<Small>` at *site*,
    after the statement *first*."""
    result = "@Chain<Small>" if site == "return" else "@Int"
    source = HEAD + f"""
private fn one(@Int -> @Chain<Int>)
  requires(true)
  ensures(match @Chain<Int>.result {{
    Link(@Int, @Chain<Int>) -> @Int.0 == 1,
    End -> true
  }})
  effects(pure)
{{
  Link(1, Link(@Int.0, End))
}}

public fn go(@Bool, @Int, @Chain<Int> -> {result})
  requires(true)
  ensures(true)
  effects(pure)
{{
  {first}
{_SITES[site].replace("<v>", value)}
}}
"""
    verified = pipeline.verify(source, file=FILE, reconcile=True)
    assert verified.ran, [d.format() for d in verified.checked.errors]
    assert not {d.error_code for d in verified.diagnostics} & {
        "E541", "W004"}
    return sorted(
        (o.expr_text.rpartition(" ")[2], o.status, o.error_code or "")
        for o in verified.obligations
        if o.fn_name == "go" and o.kind == "refine_bind"
        and o.expr_text.endswith("]"))


_PROVED, _REFUSED, _DISCLOSED = (
    ("verified", ""), ("violated", "E505"), ("tier3_unguarded", "E506"))


@pytest.mark.parametrize("site", _SITES)
@pytest.mark.parametrize("chain,first_link,tail", [
    ("Link(1, Link(@Int.0, End))", _PROVED, _DISCLOSED),
    ("Link(1, @Chain<Int>.0)", _PROVED, _DISCLOSED),
    ("Link(1, Link(2, End))", _PROVED, _PROVED),
    ("Link(1, Link(50, End))", _PROVED, _REFUSED),
    ("Link(1, Link(2, Link(50, End)))", _PROVED, _REFUSED),
    ("Link(50, Link(2, End))", _REFUSED, _PROVED),
    ("Link(@Int.0, Link(@Int.0, End))", _REFUSED, _DISCLOSED),
], ids=["unknown_link", "unknown_tail", "whole", "bad_link", "deep_bad_link",
        "bad_head", "unknown_both"])
def test_repro_2072_each_component_has_its_own_verdict(
        site: str, chain: str, first_link: tuple[str, str],
        tail: tuple[str, str]) -> None:
    """Spec §2.6.4: refused where a level refutes the type, disclosed where
    one is of unknown value.  One verdict for the value was written to both
    rows, so a literal 1 was refused beside a tail nothing was known of."""
    assert _at_site(site, f"let @Chain<Int> = {chain};", "@Chain<Int>.0") == [
        ("[Link.0]", *first_link), ("[Link.1]", *tail)]


@pytest.mark.parametrize("site", _SITES)
def test_repro_2072_a_calls_components_have_their_own_verdicts(
        site: str) -> None:
    """`one` promises its first link and nothing of its tail."""
    assert _at_site(site, "", "one(@Int.0)") == [
        ("[Link.0]", *_PROVED), ("[Link.1]", *_DISCLOSED)]


@pytest.mark.parametrize("site", _SITES)
def test_repro_2072_a_joins_leaves_have_their_own_verdicts(site: str) -> None:
    rows = _at_site(
        site, "let @Chain<Int> = Link(1, Link(50, End)); "
        "let @Chain<Int> = Link(2, End);",
        "if @Bool.0 then { @Chain<Int>.0 } else { @Chain<Int>.1 }")
    assert rows == [("[Link.0]", *_PROVED), ("[Link.0]", *_PROVED),
                    ("[Link.1]", *_PROVED), ("[Link.1]", *_REFUSED)]


@pytest.mark.parametrize("given,value,first,second", [
    ("@Map<Small, Small>", "@Map<Tiny, Int>.0", "key]", "value]"),
    ("@Array<Pair<Small, Small>>", "@Array<Pair<Tiny, Int>>.0",
     "element.Pair.0]", "element.Pair.1]"),
], ids=["map", "array_of_pairs"])
def test_repro_2072_each_element_position_has_its_own_verdict(
        given: str, value: str, first: str, second: str) -> None:
    """An element has no accessor to state its row by, so the row asks its
    own position of every element: the one the source's type establishes is
    proved beside the one it does not."""
    verified = pipeline.verify(f"""
type Small = {{ @Int | @Int.0 < 10 }};

type Tiny = {{ @Int | @Int.0 < 5 }};

private data Pair<A, B> {{
  Pair(A, B)
}}

public fn go(@Map<Tiny, Int>, @Array<Pair<Tiny, Int>> -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{{
  let {given} = {value};
  0
}}
""", file=FILE, reconcile=True)
    assert verified.ran, [d.format() for d in verified.checked.errors]
    assert [(o.expr_text.rpartition(" ")[2], o.status, o.error_code or "")
            for o in verified.obligations
            if o.expr_text.startswith(value + " [")] == [
        (first, *_PROVED), (second, *_REFUSED)]


def test_repro_2072_a_caller_reads_nothing_of_a_disclosed_return() -> None:
    """A return whose tail is not known is disclosed, not refused, so its
    caller compiles; the caller's own check of the second link stays at run
    time, and stops the run at a link the type refuses."""
    source = HEAD + """
private fn mk(@Int -> @Chain<Small>)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Chain<Int> = Link(1, Link(@Int.0, End));
  @Chain<Int>.0
}

public fn go(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  match mk(@Int.0) {
    Link(@Small, @Chain<Small>) -> match @Chain<Small>.0 {
      Link(@Small, @Chain<Small>) -> {
        assert(@Small.0 < 10);
        @Small.0
      },
      End -> 0
    },
    End -> 0
  }
}
"""
    verified = pipeline.verify(source, file=FILE, reconcile=True)
    assert verified.ran, [d.format() for d in verified.checked.errors]
    assert [(o.kind, o.status) for o in verified.obligations
            if o.fn_name == "go" and o.kind in ("refine_bind", "assert")] == [
        ("refine_bind", "tier3"), ("refine_bind", "tier3"),
        ("assert", "tier3")]
    assert pipeline.run(source, "go", [5], file=FILE).value == 5
    trap = pipeline.run(source, "go", [50], file=FILE).trap
    assert trap is not None and "Refinement violation" in str(trap)


@pytest.mark.parametrize("site", _SITES)
def test_repro_2072_a_handled_bodys_leaf_is_not_refused(site: str) -> None:
    """A statement of a handled body can establish what the next needs, and
    the walk does not know it, so a leaf there is disclosed: this program is
    valid, and was refused where the leaf was decided by itself."""
    value = ("handle[Exn<Int>] { throw(@Int) -> None } in "
             "{ check(@Int.0); wrap(@Int.0) }")
    body, result = {
        "let": (f"let @Option<Small> = {value};\n  take(@Option<Small>.0)",
                "@Int"),
        "argument": (f"take({value})", "@Int"),
        "return": (value, "@Option<Small>")}[site]
    verified = pipeline.verify(f"""
type Small = {{ @Int | @Int.0 < 10 }};

private fn check(@Int -> @Unit)
  requires(true)
  ensures(@Int.0 < 10)
  effects(<Exn<Int>>)
{{
  if @Int.0 < 10 then {{ () }} else {{ throw(0) }}
}}

private fn wrap(@Int -> @Option<Int>)
  requires(true)
  ensures(@Option<Int>.result == Some(@Int.0))
  effects(pure)
{{
  Some(@Int.0)
}}

private fn take(@Option<Small> -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{{
  1
}}

public fn go(@Int -> {result})
  requires(true)
  ensures(true)
  effects(pure)
{{
  {body}
}}
""", file=FILE, reconcile=True)
    assert verified.ok, [d.format() for d in verified.errors]
    assert [(o.status, o.error_code) for o in verified.obligations
            if o.fn_name == "go" and o.kind == "refine_bind"] == [_DISCLOSED]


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


def _rotating(width: int, at: int) -> str:
    """A pair of data types whose recursion through each other rotates
    their parameters (`Rot<A, B, C>` holds a `Wrap<B, C, A>`), so a source
    `Rot<Small, …, Int, …>` meets the target `Rot<Small, …>` at a repeated
    target type with a different source type each time round, and its `Int`
    parameter is the head only at depth *at*.  `go` narrows the value and
    `rd` reads the head at that depth as a `Small`."""
    ps = [f"P{i}" for i in range(width)]
    rot = ", ".join(ps)
    wrap = ", ".join(ps[1:] + ps[:1])
    small = ", ".join(["Small"] * width)
    src = ", ".join("Int" if i == at else "Small" for i in range(width))
    read = "@Int.0"
    for _ in range(at):
        read = (f"match @Rot<{small}>.0 {{\n"
                f"    RL(@Small, W(@Rot<{small}>)) -> {read},\n"
                f"    RE -> 0\n  }}")
    read = read.replace("@Int.0", f"match @Rot<{small}>.0 {{\n"
                        f"    RL(@Int, W(@Rot<{small}>)) -> @Int.0,\n"
                        f"    RE -> 0\n  }}", 1) if at else (
        f"match @Rot<{small}>.0 {{\n"
        f"    RL(@Int, W(@Rot<{small}>)) -> @Int.0,\n    RE -> 0\n  }}")
    value = "RE"
    for depth in reversed(range(width)):
        head = "@Int.0" if depth == at else "1"
        value = f"RL({head}, W({value}))"
    return f"""\
type Small = {{ @Int | @Int.0 < 10 }};

private data Rot<{rot}> {{
  RL(P0, Wrap<{wrap}>),
  RE
}}

private data Wrap<{rot}> {{
  W(Rot<{rot}>)
}}

private fn rd(@Rot<{small}> -> @Int)
  requires(true)
  ensures(@Int.result < 10)
  effects(pure)
{{
  {read}
}}

private fn mk(@Int -> @Rot<{src}>)
  requires(true)
  ensures(true)
  effects(pure)
{{
  {value}
}}

public fn go(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{{
  let @Rot<{src}> = mk(@Int.0);
  let @Rot<{small}> = @Rot<{src}>.0;
  rd(@Rot<{small}>.0)
}}
"""


@pytest.mark.parametrize(("width", "at"), [
    (w, a) for w in (2, 3, 4) for a in range(w)])
def test_repro_1930_a_rotating_source_is_obligated_where_it_differs(
        width: int, at: int) -> None:
    """The cut of the walk that decides whether a recursive position owes
    anything is the pair of types, the target's and the source's, not the
    target's alone: a source whose instantiation comes round more slowly
    than the target's differs only where the pair has not repeated yet.
    The narrowing is not all Tier 1 in silence, and the run at 50 (out of
    `Small` at depth *at*) stops on `rd`'s postcondition."""
    source = _rotating(width, at)
    small = ", ".join(["Small"] * width)
    line = _line(source, f"let @Rot<{small}> =")
    verified = pipeline.verify(source, file=FILE, reconcile=True)
    assert verified.ran, verified.diagnostics
    statuses = [(o.expr_text, o.status) for o in verified.obligations
                if o.kind == "refine_bind" and o.line == line]
    assert any(s in ("tier3_unguarded", "violated") for _, s in statuses), (
        statuses)
    codes = {d.error_code for d in verified.diagnostics
             if d.location.line == line}
    assert codes & {"E505", "E506"}, codes
    assert pipeline.run(source, "go", [50], file=FILE).trap is not None
    assert pipeline.run(source, "go", [5], file=FILE).value == 5
