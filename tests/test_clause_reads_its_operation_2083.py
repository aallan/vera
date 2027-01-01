"""Class instrument for part of #2083: a handler clause's check reads what
held at its operation.

A `State` handler's clause runs at a `get` or a `put` of the handled body,
which may be the first thing the body does.  Before the fix `evaluation_order`
numbered the clauses after the body, and a `State` body's facts hold to the
end of the function, so a check in a clause was proved from what the body
learns after the operation, and the run then failed at the check.

The class: every check in a clause, over every place its fact can be learned.
The matrix crosses

- the handler (`HANDLERS`): a `State` `get` and `put`, and an `Exn` `throw`;
- the check (`CHECKS`): a division, an `assert`, a call's precondition, an
  array index, a `Nat` subtraction and a narrowing into a refinement;
- what the check reads (`READS`): a call with constant arguments, which is the
  one kind of term a clause shares with the body, and a slot;
- where the fact is learned (`WHERE`): before the `handle`, in the body before
  the operation, in the body after it, in the clause before the check, and
  nowhere.

The run is the oracle.  Each cell runs once with a value that breaks the check
and once with one that fits it.  No cell whose run stops at the check is
`verified`, and the cells that are `verified` are the ones `_proved` names, so
withholding every fact fails here too.

The mirror matrix learns the fact in the clause and puts the check in the
body, before the operation or after it, or after the whole `handle`
(`PLACES`), with the clause's operation performed or not (`PERFORMS`).  Only
the end of the clause's facts keeps them from a check there, and a run that
never enters the clause has not learned them.

Three programs whose answer the clause order makes worse are pinned below the
matrices, each as what the verifier says today.

A handler of a user effect has no cell with a run: the checker refuses it
(E340), which is tested for a clause that resumes and one that does not, and
the order says what its clause may read.
"""

from __future__ import annotations

from dataclasses import dataclass

import pytest

from tests import pipeline
from tests.kept import kept
from vera import ast, fold
from vera.smt import evaluation_order

pytestmark = pytest.mark.matrix(
    decides=["vera/lowering.py", "vera/smt.py"])

FILE = "cell.vera"


# =====================================================================
# The two reported programs
# =====================================================================

_DIVIDES = """\
private fn z(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  string_length(string_upper("")) - 0
}

private fn ge(@Int -> @Bool)
  requires(true)
  ensures(@Int.0 >= 1)
  effects(pure)
{
  assert(@Int.0 >= 1);
  true
}

public fn f(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  handle[State<Int>](@Int = 5) {
    get(@Unit) -> {
      let @Int = 100 / z(());
      resume(@Int.1)
    },
    put(@Int) -> { resume(()) }
  } in {
    let @Int = get(());
    let @Bool = ge(z(()));
    @Int.0
  }
}
"""

_ASSERTS = """\
private fn limit(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  string_length(string_upper("")) - 0
}

private fn positive(@Int -> @Bool)
  requires(true)
  ensures(@Int.0 >= 1)
  effects(pure)
{
  assert(@Int.0 >= 1);
  true
}

public fn f(@Unit -> @Int)
  requires(true)
  ensures(@Int.result == 42)
  effects(pure)
{
  handle[State<Int>](@Int = 5) {
    get(@Unit) -> {
      assert(limit(3) >= 1);
      resume(@Int.0)
    },
    put(@Int) -> { resume(()) }
  } in {
    let @Int = get(());
    let @Bool = positive(limit(3));
    42
  }
}
"""


def _rows(source: str, kind: str) -> list[str]:
    """What `f`'s rows of *kind* are recorded as."""
    verified = pipeline.verify(source, file=FILE)
    assert verified.ran, [d.format() for d in verified.checked.errors]
    return [str(o.status) for o in verified.obligations
            if o.fn_name == "f" and o.kind == kind]


def test_repro_a_later_call_does_not_prove_a_clauses_division() -> None:
    """`ge(z(()))` runs after the `get`, so its promise is no fact at the
    division, which is refused as it is without the call."""
    trap = pipeline.run(_DIVIDES, "f", [], file=FILE).trap
    assert "division by zero" in str(trap)
    assert _rows(_DIVIDES, "div_zero") == ["violated"]
    without = _DIVIDES.replace("ge(z(()))", "true")
    assert without != _DIVIDES
    assert _rows(without, "div_zero") == ["violated"]


def test_repro_a_later_call_does_not_prove_a_clauses_assert() -> None:
    trap = pipeline.run(_ASSERTS, "f", [], file=FILE).trap
    assert "Assertion failed (line 25)" in str(trap)
    assert _rows(_ASSERTS, "assert") == ["tier3"]


# =====================================================================
# The matrix: handler x check x what it reads x where the fact is learned
# =====================================================================

#: `bound`'s promise is its own runtime check, since the verifier cannot read
#: its body.  It stops a run with a failed postcondition, which no check of
#: the matrix does, so a run says which of the two it stopped at.
_PRELUDE = """\
type Subj = Nat;
type Small = {{ @Nat | @Nat.0 >= 1 && @Nat.0 <= 3 }};

private fn z(@Nat -> @Nat)
  requires(true)
  ensures(true)
  effects(pure)
{{
  string_length(string_upper("{text}"))
}}

private fn need(@Nat -> @Int)
  requires(@Nat.0 >= 1)
  ensures(true)
  effects(pure)
{{
  0
}}

private fn bound(@Nat -> @Nat)
  requires(true)
  ensures(@Nat.result == @Nat.0 && @Nat.result >= 1 && @Nat.result <= 3)
  effects(pure)
{{
  apply_fn(fn(@Nat -> @Nat) effects(pure) {{ @Nat.0 }}, @Nat.0)
}}

public fn f(@Bool, @Subj -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{{
  {body}
}}
"""


@dataclass(frozen=True)
class Check:
    #: The statement, over the term `<T>`.
    text: str
    #: The kind of its row, and how a run that breaks it is reported.
    kind: str
    stops: str
    #: A value that breaks it.  2 breaks none of them.
    bad: int = 0


CHECKS = {
    "division": Check("let @Nat = 100 / <T>;", "div_zero", "division by zero"),
    "assert": Check("assert(<T> >= 1);", "assert", "assertion failed"),
    "precondition": Check("let @Int = need(<T>);", "call_pre", "precondition"),
    "index": Check("let @Int = [7, 7, 7, 7][<T>];", "index_bounds",
                   "out of bounds", bad=9),
    "subtraction": Check('let @Nat = <T> - string_length("a");', "nat_sub",
                         "nat"),
    "refinement": Check("let @Small = <T>;", "refine_bind", "refinement"),
}

READS = {"call": "z(3)", "slot": "@Subj.0"}

WHERE = ("before", "body_before", "body_after", "clause", "nowhere")

_STATE = ("handle[State<Float64>](@Float64 = 1.5) {{ "
          "get(@Unit) -> {{ {get}resume(@Float64.0) }}, "
          "put(@Float64) -> {{ {put}resume(()) }} }} in {{ {body} }}")

#: Each handler, over its clause's statements `<clause>`, the operation `<op>`
#: and its body's statements before and after it, `<first>` and `<then>`.
HANDLERS = {
    "state_get": _STATE.format(
        get="<clause>", put="",
        body="<first><op><then>7"),
    "state_put": _STATE.format(
        get="", put="<clause>", body="<first><op><then>7"),
    "exn": ("handle[Exn<String>] { throw(@String) -> { <clause>7 } } in { "
            "<first><op><then>7 }"),
}

_GET = "let @Float64 = get(()); "
_PUT = "put(2.5); "

#: Each handler's operation that runs the clause under test, and a statement
#: in its place that does not.
OPERATIONS = {
    "state_get": (_GET, _PUT),
    "state_put": (_PUT, _GET),
    "exn": ('let @Int = if @Bool.0 then { throw("x") } else { 1 }; ',
            "let @Int = 1; "),
}

CELLS = [(h, c, r, w) for h in HANDLERS for c in CHECKS
         for r in READS for w in WHERE]


def _program(handler: str, check: str, reads: str, where: str, value: int) -> str:
    learn = f"let @Nat = bound({READS[reads]}); "
    at = {w: learn if w == where else "" for w in WHERE}
    clause = at["clause"] + CHECKS[check].text.replace("<T>", READS[reads]) + " "
    body = at["before"] + (HANDLERS[handler]
                           .replace("<clause>", clause)
                           .replace("<op>", OPERATIONS[handler][0])
                           .replace("<first>", at["body_before"])
                           .replace("<then>", at["body_after"]))
    return _PRELUDE.format(text="a" * value, body=body)


@kept
def _status(source: str, kind: str) -> str:
    [row] = _rows(source, kind)
    return row


def _stopped_at_the_check(source: str, check: Check, value: int) -> bool:
    """Whether the run of *source* stopped at its check, where it stopped at
    all: `bound` is the one other thing that can stop it."""
    trap = pipeline.run(source, "f", [1, value], file=FILE).trap
    if trap is None:
        return False
    said = str(trap).lower()
    if "postcondition" in said:
        return False
    assert check.stops in said, said
    return True


def _proved(handler: str, reads: str, where: str) -> bool:
    """Whether the fact holds at the check: it was learned before the
    `handle` or in the clause.  A clause is read without the values of its
    slots, so a check over one is Tier 3 wherever its fact was learned.

    A fact the body learned before the operation does hold there.  No proof
    reads it: the operation may be the first thing the body does, and the
    order says one place for the clause, whichever operation runs it."""
    return reads == "call" and where in ("before", "clause")


@pytest.mark.parametrize(("handler", "check", "reads", "where"), CELLS)
def test_a_clauses_check_reads_what_held_at_its_operation(
        handler: str, check: str, reads: str, where: str) -> None:
    spec = CHECKS[check]
    wrong = _program(handler, check, reads, where, spec.bad)
    right = _program(handler, check, reads, where, 2)
    status = _status(wrong, spec.kind)
    stopped = _stopped_at_the_check(wrong, spec, spec.bad)
    # The fact stops the wrong run first wherever it is learned first.
    assert stopped == (where in ("body_after", "nowhere"))
    # The valid run ends with its value: a run that stopped anywhere, at
    # its postcondition included, or a program that did not compile,
    # would not be one the check let through.
    ran = pipeline.run(right, "f", [1, 2], file=FILE)
    assert ran.ok and ran.value == 7, ran
    assert not (stopped and status == "verified")
    assert (status == "verified") == _proved(handler, reads, where), status
    if handler != "exn" and where.startswith("body"):
        # Nothing the body learns is known in the clause, so the check is
        # answered as it is where nothing is learned at all.
        nowhere = _program(handler, check, reads, "nowhere", spec.bad)
        assert status == _status(nowhere, spec.kind)


# =====================================================================
# The mirror: the fact in the clause, the check outside it
# =====================================================================

PLACES = ("body_before", "body_after", "past_the_handle")
PERFORMS = ("performed", "not_performed")

MIRROR_CELLS = [(h, c, r, p, o) for h in HANDLERS for c in CHECKS
                for r in READS for p in PLACES for o in PERFORMS]


def _mirror_program(handler: str, check: str, reads: str, place: str,
                    performs: str, value: int) -> str:
    asked = CHECKS[check].text.replace("<T>", READS[reads]) + " "
    at = {p: asked if p == place else "" for p in PLACES}
    handle = (HANDLERS[handler]
              .replace("<clause>", f"let @Nat = bound({READS[reads]}); ")
              .replace("<op>", OPERATIONS[handler][PERFORMS.index(performs)])
              .replace("<first>", at["body_before"])
              .replace("<then>", at["body_after"]))
    return _PRELUDE.format(
        text="a" * value,
        body=f"let @Int = {handle}; {at['past_the_handle']}7")


@pytest.mark.parametrize(
    ("handler", "check", "reads", "place", "performs"), MIRROR_CELLS)
def test_a_clauses_fact_proves_no_check_outside_it(
        handler: str, check: str, reads: str, place: str,
        performs: str) -> None:
    spec = CHECKS[check]
    wrong = _mirror_program(handler, check, reads, place, performs, spec.bad)
    right = _mirror_program(handler, check, reads, place, performs, 2)
    stopped = _stopped_at_the_check(wrong, spec, spec.bad)
    # Where the clause runs first its promise stops the wrong run, and a
    # body that throws never reaches the check after the operation.
    assert stopped == (place == "body_before" or performs == "not_performed")
    # The valid run ends with its value: a run that stopped anywhere, at
    # its postcondition included, or a program that did not compile,
    # would not be one the check let through.
    ran = pipeline.run(right, "f", [1, 2], file=FILE)
    assert ran.ok and ran.value == 7, ran
    assert _status(wrong, spec.kind) != "verified"


# =====================================================================
# What the clause order makes worse, as it is answered today
# =====================================================================

def _f(source: str) -> tuple[bool, list[tuple[str, str, str]], set[str]]:
    """Whether `vera verify` accepts *source*, `f`'s rows that are not
    proved, and the codes reported."""
    verified = pipeline.verify(source, file=FILE, reconcile=True)
    assert verified.ran, [d.format() for d in verified.checked.errors]
    return (verified.ok,
            [(str(o.kind), str(o.status), str(o.error_code))
             for o in verified.obligations
             if o.fn_name == "f" and o.status != "verified"],
            {str(d.error_code) for d in verified.diagnostics})


def _get_handler(clause: str, body: str) -> str:
    return _STATE.format(get=clause, put="", body=body)


def test_repro_a_clauses_fact_leaves_a_body_narrowing_to_its_check() -> None:
    """A loss the clause order accepts: the narrowing was refused (E505).

    The clause never runs, and its fact has ended at the body's check, so the
    verifier offers it back and the narrowing is a runtime check, which stops
    the run.  A division in the same place is refused still, because it is
    asked before the walk reads the clause.  The two answers to one question
    are #2083's, and the one walk over a body ends them."""
    def program(check: str) -> str:
        return _PRELUDE.format(text="", body=_get_handler(
            "let @Nat = bound(z(3)); ", check + " 7"))
    narrows = program("let @Small = z(3);")
    trap = pipeline.run(narrows, "f", [1, 0], file=FILE).trap
    assert "Refinement violation in let binding" in str(trap)
    accepted, rows, _codes = _f(narrows)
    assert accepted
    assert rows == [("refine_bind", "tier3", "E506")]
    accepted, rows, _codes = _f(program("let @Nat = 100 / z(3);"))
    assert not accepted
    assert rows == [("div_zero", "violated", "E526")]


def test_repro_a_clause_is_offered_no_ended_fact_of_the_body() -> None:
    """A loss the clause order accepts: a valid program whose division was a
    runtime check (E544) and is refused.  The inner handler's clause learns
    the fact in the outer body, before the outer `get`."""
    inner = ("handle[State<Bool>](@Bool = true) { get(@Unit) -> { "
             "let @Nat = bound(z(3)); resume(@Bool.0) }, "
             "put(@Bool) -> { resume(()) } } in { let @Bool = get(()); 7 }")
    source = _PRELUDE.format(text="aa", body=_get_handler(
        "let @Nat = 100 / z(3); ",
        f"let @Int = {inner}; let @Float64 = get(()); 7"))
    assert pipeline.run(source, "f", [1, 0], file=FILE).value == 7
    accepted, rows, _codes = _f(source)
    assert not accepted
    assert rows == [("div_zero", "violated", "E526")]


_CONTRADICTS = """\
private fn z(@Nat -> @Nat)
  requires(true)
  ensures(true)
  effects(pure)
{
  string_length(string_upper("aa"))
}

private fn bound(@Nat -> @Nat)
  requires(true)
  ensures(@Nat.result == @Nat.0 && @Nat.result >= 1)
  effects(pure)
{
  apply_fn(fn(@Nat -> @Nat) effects(pure) { @Nat.0 }, @Nat.0)
}

private fn zero(@Nat -> @Nat)
  requires(true)
  ensures(@Nat.result == @Nat.0 && @Nat.result == 0)
  effects(<IO>)
{
  IO.print("");
  apply_fn(fn(@Nat -> @Nat) effects(pure) { @Nat.0 }, @Nat.0)
}

public fn f(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  handle[State<Float64>](@Float64 = 1.5) {
    get(@Unit) -> {
      let @Nat = zero(z(3));
      resume(@Float64.0)
    },
    put(@Float64) -> { resume(()) }
  } in {
    let @Nat = bound(z(3));
    put(2.5);
    7
  }
}
"""


def test_repro_a_clause_that_never_runs_contradicts_the_body() -> None:
    """A loss the clause order accepts: a valid program whose proofs of `f`
    are withdrawn (E539).

    `zero` may leave another way, so the promise it makes was not stated
    where the body had learned the opposite first.  The clause now comes
    first, so both are stated, and the screen reads them together though no
    point of the body holds both.  A pure `zero` has the same answer with the
    clause after the body, so the fault is the screen's, which #2083 repairs."""
    pure = (_CONTRADICTS.replace("effects(<IO>)", "effects(pure)")
            .replace('  IO.print("");\n', ""))
    assert pure != _CONTRADICTS
    for source in (_CONTRADICTS, pure):
        assert pipeline.run(source, "f", [], file=FILE).value == 7
        accepted, _rows_of_f, codes = _f(source)
        assert accepted
        assert "E539" in codes


# =====================================================================
# The order, and the handlers no run reaches
# =====================================================================

def _handle(effect: str) -> ast.HandleExpr:
    """A handler of *effect* with a state and two clauses."""
    def clause(name: str) -> ast.HandlerClause:
        return ast.HandlerClause(
            op_name=name, params=(), body=ast.IntLit(1), state_update=None)
    return ast.HandleExpr(
        effect=ast.EffectRef(effect, None),
        state=ast.HandlerState(ast.NamedType("Int", None), ast.IntLit(0)),
        clauses=(clause("a"), clause("b")),
        body=ast.Block((), ast.IntLit(2)))


def test_repro_a_state_clause_stands_before_the_handled_body() -> None:
    """After the state's first value, which every clause may read from, and
    before the body, nothing of which is known at an operation."""
    handle = _handle("State")
    assert handle.state is not None
    order = evaluation_order(handle)
    first, second = (order[id(c)] for c in handle.clauses)
    assert order[id(handle.state)].exit < first.enter
    assert first.exit < second.enter
    assert second.exit < order[id(handle.body)].enter
    assert order[id(handle.body)].exit < order[id(handle)].exit


@pytest.mark.parametrize("effect", ["Exn", "Ask"])
def test_repro_another_clause_stands_past_every_fact_of_the_body(
        effect: str) -> None:
    """An `Exn` clause runs once the body has thrown.  A user effect's stands
    there too, where every fact of the body has ended."""
    handle = _handle(effect)
    order = evaluation_order(handle)
    for clause in handle.clauses:
        for node in fold.walk(handle.body):
            assert order[id(node)].until < order[id(clause)].enter


@pytest.mark.parametrize("value", ["resume(1)", "1"])
def test_repro_a_user_effects_handler_has_no_verdict(value: str) -> None:
    """The checker refuses it, whether its clause resumes or not, so no check
    in such a clause is ever counted as proved."""
    source = _PRELUDE.format(text="", body=(
        "handle[Ask] { ask(@Unit) -> { let @Nat = 100 / z(3); " + value
        + " } } in { let @Int = ask(()); let @Nat = bound(z(3)); 7 }"))
    source = "effect Ask {\n  op ask(Unit -> Int);\n}\n\n" + source
    verified = pipeline.verify(source, file=FILE)
    assert not verified.ran
    assert "E340" in {d.error_code for d in verified.checked.errors}
