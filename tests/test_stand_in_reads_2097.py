"""The class instrument for #2097: a stand-in's key covers what its node reads.

`SmtContext._stand_in` gives a node the solver has no term for one constant,
so that every pass over the node reads one value.  A contract's node and a
refinement predicate's are read more than once, for two calls or two values,
and the constant is one only where the two readings are one value.
`SmtContext._reads_digest` says what tells two readings apart.  A read it
leaves out makes two values one constant, and the facts assumed over it then
prove what the program does not do, at Tier 1.

The class is every read a contract node can make.  The enumeration:

- a parameter, directly and under one or more binders inside the node (a
  quantifier's closure, a nested one, a `let`, a `match` arm), under its own
  name and under an alias, and one the environment does not resolve;
- the callee's result, under a binder;
- `old` and `new` of the state, alone, in a call's argument and inside a node
  that is itself a stand-in (a generic call, which also has no summary);
- the state a `handle` inside a contract was given;
- whose reading it is: two calls, a function's own `requires` beside its
  recursive call's, two evaluations of one call.

`CALLS` crosses a callee whose contract makes each read (:data:`FORMS`) with
where its two calls stand (:data:`PLACES`) and with the row that reads the two
results (:data:`READERS`).  `VALUES` does the same for a predicate read of two
values with no `ensures` between them: a refinement's, and a recursive
function's own `requires`.

The oracle is a run.  In a cell whose two readings differ, the callee's own
contract holds and the row that reads the results fails, so the run stops
there and the row may not be reported as proved.  In its control the two
readings are equal and the run completes, so the program may not be refused:
a claim the verifier can no longer prove is one it checks at run time.
"""
from __future__ import annotations

from collections.abc import Callable
from pathlib import Path

import pytest
import z3

from tests import pipeline
from tests.codegen_helpers import under_handler
from vera import ast, fold
from vera.smt import SlotEnv, SmtContext, Weak

pytestmark = pytest.mark.matrix(decides=["vera/smt.py", "vera/fold.py"])

STATE = "effects(<State<Nat>>)"
PURE = "effects(pure)"


def fn(signature: str, body: str, *, ensures: str = "true",
       requires: str = "true", effects: str = STATE, decreases: str = "",
       visibility: str = "private") -> str:
    measure = f"  decreases({decreases})\n" if decreases else ""
    return (f"{visibility} fn {signature}\n  requires({requires})\n"
            f"  ensures({ensures})\n{measure}  {effects}\n{{\n{body}\n}}\n\n")


def handling(state: str, body: str) -> str:
    """*body* under a `handle[State<Nat>]` whose cell starts at *state* and
    holds what was last put (`@Nat.1`, under the cell's own value)."""
    return (f"handle[State<Nat>](@Nat = {state}) {{\n"
            "    get(@Unit) -> { resume(@Nat.0) },\n"
            "    put(@Nat) -> { resume(()) } with @Nat = @Nat.1\n"
            f"  }} in {{\n{body}\n  }}")


def under(predicate: str, binder: str = "Nat", over: str = "1") -> str:
    """*predicate* under a quantifier whose binder is a *binder*."""
    return (f"forall(@Nat, {over}, fn(@{binder} -> @Bool) effects(pure) "
            f"{{ {predicate} }})")


# =====================================================================
# Two calls of one callee
# =====================================================================

#: `probe(@Nat -> @Nat)` by what its `ensures` reads.  Its result differs
#: between two calls whose argument, and the state before them, are 5 and 6.
GET = "  get(())"
IS_FIVE = "  if @Nat.0 == 5 then { 1 } else { 0 }"


def flag(claim: str, *, effects: str = PURE) -> str:
    return fn("probe(@Nat -> @Nat)", IS_FIVE, effects=effects,
              ensures=f"(@Nat.result == 1) == {claim} && @Nat.result <= 1")


FORMS: dict[str, str] = {
    "old": fn("probe(@Nat -> @Nat)", GET,
              ensures="@Nat.result == old(State<Nat>)"),
    "new": fn("probe(@Nat -> @Nat)", GET,
              ensures="@Nat.result == new(State<Nat>)"),
    "new_of_the_argument": fn(
        "probe(@Nat -> @Nat)", "  put(@Nat.0);\n  @Nat.0",
        ensures="new(State<Nat>) == @Nat.0 && @Nat.result <= @Nat.0"),
    "old_in_a_call": fn(
        "same_nat(@Nat, @Nat -> @Bool)", "  @Nat.0 == @Nat.1",
        ensures="@Bool.result == (@Nat.0 == @Nat.1)", effects=PURE)
    + fn("probe(@Nat -> @Nat)", GET,
         ensures="same_nat(@Nat.result, old(State<Nat>))"),
    "old_in_a_generic_call": (
        "private forall<T> fn itself(@T -> @T)\n  requires(true)\n"
        "  ensures(true)\n  effects(pure)\n{\n  @T.0\n}\n\n")
    + fn("probe(@Nat -> @Nat)", GET,
         ensures="@Nat.result == itself(old(State<Nat>))"),
    "new_in_a_generic_call": (
        "private forall<T> fn itself(@T -> @T)\n  requires(true)\n"
        "  ensures(true)\n  effects(pure)\n{\n  @T.0\n}\n\n")
    + fn("probe(@Nat -> @Nat)", GET,
         ensures="@Nat.result == itself(new(State<Nat>))"),
    "under_a_quantifier": flag(under("@Nat.1 == 5")),
    "under_exists": flag(
        "exists(@Nat, 6, fn(@Nat -> @Bool) effects(pure) "
        "{ @Nat.1 == 5 && @Nat.0 == @Nat.1 })"),
    "under_two_quantifiers": flag(under(under("@Nat.2 == 5"))),
    "under_a_let": flag(under("let @Nat = 5;\n @Nat.2 == @Nat.0")),
    "under_a_match": flag(under(
        "match Some(5) { Some(@Nat) -> @Nat.2 == @Nat.0, None -> false }")),
    "under_a_binder_of_another_type": flag(
        "array_all([true], fn(@Bool -> @Bool) effects(pure) "
        "{ @Bool.0 && @Nat.0 == 5 })"),
    "alias": "type Count = Nat;\n\n" + fn(
        "probe(@Count -> @Nat)", "  if @Count.0 == 5 then { 1 } else { 0 }",
        effects=PURE,
        ensures=f"(@Nat.result == 1) == {under('@Count.1 == 5', 'Count')}"
                " && @Nat.result <= 1"),
    "result_under_a_quantifier": fn(
        "probe(@Nat -> @Nat)", "  @Nat.0", effects=PURE,
        ensures="@Nat.result == array_fold([0], @Nat.0, fn(@Nat, @Nat -> "
                "@Nat) effects(pure) { @Nat.2 })"),
    "handle": fn("probe(@Nat -> @Nat)", "  @Nat.0", effects=PURE,
                 ensures="@Nat.result == " + handling("@Nat.0", GET)),
    "handle_calling": fn(
        "peek(@Unit -> @Nat)", GET, ensures="@Nat.result == old(State<Nat>)")
    + fn("probe(@Nat -> @Nat)", "  @Nat.0", effects=PURE,
         ensures="@Nat.result == " + handling("@Nat.0", "  peek(())")),
}


def calls(first: int, second: int) -> str:
    return (f"  put({first});\n  let @Nat = probe({first});\n"
            f"  put({second});\n  let @Nat = probe({second});\n")


#: The row that reads `@Nat.1` and `@Nat.0`: its kind, the statements that
#: hold it, a helper it calls.  Each fails where the two differ.
READERS: dict[str, tuple[str, str, str]] = {
    "ensures": ("ensures", "  @Nat.0 == @Nat.1", ""),
    "assert": ("assert", "  assert(@Nat.0 == @Nat.1);\n  true", ""),
    "call_pre": ("call_pre", "  need(@Nat.1, @Nat.0)", fn(
        "need(@Nat, @Nat -> @Bool)", "  true", requires="@Nat.0 == @Nat.1",
        effects=PURE)),
    "div_zero": (
        "div_zero",
        "  1 / (if @Nat.0 == @Nat.1 then { 1 } else { 0 }) == 1", ""),
    "refine_bind": (
        "refine_bind",
        "  let @Yes = @Nat.0 == @Nat.1;\n  @Yes.0",
        "type Yes = { @Bool | @Bool.0 };\n\n"),
}

THUNK = "type Thunk = fn(Unit -> Bool) effects(pure);\n\n"


def _caller(body: str, ensures: str, **kw: str) -> str:
    return fn("same(@Unit -> @Bool)", body, ensures=ensures,
              visibility="public", **kw)


def _place_body(probe: str, a: int, b: int, read: str, ens: str) -> str:
    return probe + _caller(calls(a, b) + read, ens)


def _place_branch(probe: str, a: int, b: int, read: str, ens: str) -> str:
    return probe + _caller(
        f"  put({a});\n  let @Nat = probe({a});\n  put({b});\n"
        f"  if get(()) == {b} then {{\n    let @Nat = probe({b});\n{read}\n"
        "  } else {\n    true\n  }", ens)


def _place_both_in_a_branch(
        probe: str, a: int, b: int, read: str, ens: str) -> str:
    return probe + _caller(
        f"  put(1);\n  if get(()) == 1 then {{\n{calls(a, b)}{read}\n"
        "  } else {\n    true\n  }", ens)


def _place_handler(probe: str, a: int, b: int, read: str, ens: str) -> str:
    return probe + _caller(
        "  " + handling("0", calls(a, b) + read), ens, effects=PURE)


def _place_two_handlers(
        probe: str, a: int, b: int, read: str, ens: str) -> str:
    return probe + _caller(
        f"  let @Nat = {handling(str(a), f'  probe({a})')};\n"
        f"  let @Nat = {handling(str(b), f'  probe({b})')};\n{read}",
        ens, effects=PURE)


def _place_loop(probe: str, a: int, b: int, read: str, ens: str) -> str:
    return probe + fn(
        "loop(@Nat -> @Bool)",
        f"  if @Nat.0 == 0 then {{\n    true\n  }} else {{\n{calls(a, b)}"
        f"    let @Bool = {{\n{read}\n    }};\n"
        "    if @Bool.0 then {\n      loop(@Nat.2 - 1)\n    } else {\n"
        "      false\n    }\n  }",
        ensures=ens, decreases="@Nat.0") + _caller("  loop(2)", "true")


def _place_closure(probe: str, a: int, b: int, read: str, ens: str) -> str:
    return THUNK + probe + _caller(
        "  let @Thunk = fn(@Unit -> @Bool) effects(pure) {\n  "
        + handling("0", calls(a, b) + read)
        + "\n  };\n  apply_fn(@Thunk.0, ())", ens, effects=PURE)


def _place_where_helper(
        probe: str, a: int, b: int, read: str, ens: str) -> str:
    head, _, tail = probe.rpartition("private fn probe")
    return head + _caller(calls(a, b) + read, ens).rstrip() + (
        "\nwhere {\n  fn probe" + tail.rstrip() + "\n}\n")


def _place_wrapped(probe: str, a: int, b: int, read: str, ens: str) -> str:
    # The wrapper promises what `probe` does, over its own call.
    head, _, tail = probe.rpartition("private fn probe")
    params, _, rest = tail.partition("\n")
    clauses = rest[:rest.index("\n{\n")]
    slot = "@Count.0" if "@Count" in params else "@Nat.0"
    return (probe + f"private fn wrapped{params}\n{clauses}\n{{\n"
            f"  probe({slot})\n}}\n\n") + _caller(
                calls(a, b).replace("probe", "wrapped") + read, ens)


PLACES: dict[str, Callable[[str, int, int, str, str], str]] = {
    "body": _place_body,
    "branch": _place_branch,
    "both_in_a_branch": _place_both_in_a_branch,
    "handler": _place_handler,
    "two_handlers": _place_two_handlers,
    "loop": _place_loop,
    "closure": _place_closure,
    "where_helper": _place_where_helper,
    "wrapped": _place_wrapped,
}

#: The places whose reader is not the function's `ensures`, which the closure
#: gives no name to.
_NO_ENSURES = {"closure"}

CALL_CELLS = [
    pytest.param(form, place, reader, id=f"{form}-{place}-{reader}")
    for form in FORMS for place in (*PLACES, "imported") for reader in READERS
    if not (reader == "ensures" and place in _NO_ENSURES)
]


#: `same` may leave its cell to a handler, which no host has (E914).
_RUNS_SAME = under_handler("same(())", cell="Nat", returns="Bool")


def _write(root: Path, form: str, place: str, reader: str,
           a: int, b: int) -> Path:
    kind, read, helper = READERS[reader]
    ens = "@Bool.result" if reader == "ensures" else "true"
    probe = FORMS[form]
    if place == "imported":
        return pipeline.write_tree(root, {
            "lib.vera": "module lib;\n\n" + probe.replace(
                "private fn probe", "public fn probe"),
            "main.vera": "import lib(probe);\n\n" + helper
            + _caller(calls(a, b) + read, ens) + _RUNS_SAME})
    return pipeline.write_tree(
        root, {"main.vera": helper + PLACES[place](probe, a, b, read, ens)
               + _RUNS_SAME})


def _rows(program: Path | str, kind: str,
          owners: frozenset[str]) -> list[tuple[str, str]]:
    """The (status, code) of every row of *kind* in the functions *owners*,
    bar the trivial ones."""
    verified = pipeline.verify(program)
    assert verified.ran, verified.checked.errors
    return [(o.status, o.error_code) for o in verified.obligations
            if o.kind == kind and o.fn_name in owners
            and o.expr_text not in ("requires(true)", "ensures(true)", "true")]


CALLERS = frozenset({"same", "loop"})


@pytest.mark.parametrize("form, place, reader", CALL_CELLS)
def test_no_proof_over_two_calls_is_broken_by_a_run(
    form: str, place: str, reader: str, tmp_path: Path,
) -> None:
    kind = READERS[reader][0]
    apart = _write(tmp_path / "apart", form, place, reader, 5, 6)
    ran = pipeline.run(apart, "main", [])
    assert ran.trap is not None, "the two readings must differ in the run"
    rows = _rows(apart, kind, CALLERS)
    assert rows, f"no {kind} row reads the two results"
    assert all(status != "verified" for status, _ in rows), rows

    equal = _write(tmp_path / "equal", form, place, reader, 5, 5)
    completed = pipeline.run(equal, "main", [])
    assert completed.ok, completed.trap or completed.diagnostics
    refused = [d.error_code for d in pipeline.verify(equal).errors]
    assert not refused, "a claim the run keeps was refused"


# =====================================================================
# Two values of one predicate
# =====================================================================

#: A predicate over `@Nat.0` that holds of 5 and not of 4 or 6, by how the
#: node the solver has no term for reads it.
PREDICATES: dict[str, str] = {
    "under_a_quantifier": under("@Nat.1 == 5"),
    "under_two_quantifiers": under(under("@Nat.2 == 5")),
    "in_the_domain": under(
        "false", over="if @Nat.0 == 5 then { 0 } else { 1 }"),
    "under_a_let": under("let @Nat = 5;\n @Nat.2 == @Nat.0"),
    "under_a_match": under(
        "match Some(5) { Some(@Nat) -> @Nat.2 == @Nat.0, None -> false }"),
    "handle": handling("@Nat.0", GET) + " == 5",
    "handle_after_a_put": handling(
        "0", "  put(@Nat.0);\n  get(())") + " == 5",
}

#: Where the predicate of `R`, known of the first parameter, is asked of the
#: second.
SITES: dict[str, str] = {
    "return": fn("keep(@R, @Nat -> @R)", "  @Nat.0", effects=PURE),
    "argument": fn("take(@R -> @Nat)", "  0", effects=PURE) + fn(
        "keep(@R, @Nat -> @Nat)", "  take(@Nat.0)", effects=PURE),
    "let": fn("keep(@R, @Nat -> @Nat)", "  let @R = @Nat.0;\n  @R.0",
              effects=PURE),
    "below_the_head": fn(
        "keep(@R, @Nat -> @Option<R>)", "  Some(@Nat.0)", effects=PURE),
}


def _value_program(predicate: str, site: str, first: int, second: int) -> str:
    result = {"return": "R", "below_the_head": "Option<R>"}.get(site, "Nat")
    return (f"type R = {{ @Nat | {PREDICATES[predicate]} }};\n\n"
            + SITES[site]) + fn(
        "same(@Unit -> @Nat)", f"  let @{result} = keep({first}, {second});\n"
        "  0", effects=PURE, visibility="public")


@pytest.mark.parametrize("site", SITES)
@pytest.mark.parametrize("predicate", PREDICATES)
def test_no_predicate_of_one_value_is_proved_of_another(
    predicate: str, site: str,
) -> None:
    apart = _value_program(predicate, site, 5, 6)
    assert pipeline.run(apart, "same", []).trap is not None
    asked = [o for o in pipeline.verify(apart).obligations
             if o.kind == "refine_bind" and o.fn_name == "keep"
             and not o.expr_text.startswith("@R")]
    assert asked, "no row asks the predicate of the second value"
    assert all(o.status != "verified" for o in asked), asked
    equal = _value_program(predicate, site, 5, 5)
    assert pipeline.run(equal, "same", []).ok
    assert not pipeline.verify(equal).errors


@pytest.mark.parametrize("predicate", PREDICATES)
def test_no_recursive_call_meets_its_requires_by_the_callers(
    predicate: str,
) -> None:
    """The function's own `requires`, assumed of its parameter, and the
    recursive call's, asked of another argument, are one node."""
    program = fn(
        "down(@Nat -> @Nat)",
        "  if @Nat.0 == 0 then { 0 } else { down(@Nat.0 - 1) }",
        requires=PREDICATES[predicate], decreases="@Nat.0", effects=PURE,
    ) + fn("same(@Unit -> @Nat)", "  down(5)", effects=PURE,
           visibility="public")
    assert pipeline.run(program, "same", []).trap is not None
    rows = _rows(program, "call_pre", frozenset({"down"}))
    assert rows and all(status != "verified" for status, _ in rows), rows


# =====================================================================
# The two programs of the issue
# =====================================================================


def _statuses(program: str, name: str, kind: str) -> list[str]:
    return [s for s, _ in _rows(program, kind, frozenset({name}))]


def test_repro_2097_two_arguments_are_not_proved_equal() -> None:
    program = """\
private fn set(@Nat -> @Unit)
  requires(true)
  ensures(new(State<Nat>) == @Nat.0)
  effects(<State<Nat>>)
{
  put(@Nat.0);
  ()
}

public fn same(@Nat, @Nat -> @Bool)
  requires(true)
  ensures(@Bool.result)
  effects(<State<Nat>>)
{
  set(@Nat.0);
  set(@Nat.1);
  @Nat.0 == @Nat.1
}
""" + under_handler(
        "same(@Nat.1, @Nat.0)", cell="Nat", params="@Nat, @Nat", returns="Bool")
    trap = pipeline.run(program, "main", [1, 2]).trap
    assert trap is not None and trap.kind == "contract_violation", trap
    assert _statuses(program, "same", "ensures") == ["violated"]


def test_repro_2097_a_parameter_under_a_binder_is_read() -> None:
    program = """\
private fn isfive(@Nat -> @Bool)
  requires(true)
  ensures(@Bool.result == forall(@Nat, 1, fn(@Nat -> @Bool) effects(pure) { @Nat.1 == 5 }))
  effects(pure)
{
  @Nat.0 == 5
}

public fn same(@Unit -> @Bool)
  requires(true)
  ensures(@Bool.result)
  effects(pure)
{
  let @Bool = isfive(5);
  let @Bool = isfive(6);
  @Bool.0 == @Bool.1
}
"""
    assert pipeline.run(program, "same", []).trap is not None
    assert _statuses(program, "same", "ensures") == ["tier3"]


# =====================================================================
# One test for each part
# =====================================================================

SET = fn("set(@Nat -> @Unit)", "  put(@Nat.0);\n  ()",
         ensures="new(State<Nat>) == @Nat.0")
READ = fn("read(@Unit -> @Nat)", GET, ensures="@Nat.result == old(State<Nat>)")


def test_a_contradiction_inside_a_branch_proves_nothing() -> None:
    """Two calls with two literal arguments: one constant for the state after
    both made the branch's premises false, and any `ensures` was proved."""
    program = SET + fn(
        "same(@Bool -> @Nat)",
        "  if @Bool.0 then {\n    set(1);\n    set(2);\n    3\n"
        "  } else {\n    7\n  }",
        ensures="@Nat.result == 7", visibility="public") + under_handler(
        "same(@Bool.0)", cell="Nat", params="@Bool", returns="Nat")
    assert pipeline.run(program, "main", [1]).trap is not None
    assert _statuses(program, "same", "ensures") == ["tier3"]


def test_a_true_claim_after_two_calls_is_proved_again() -> None:
    """The false contradiction withheld the proof of a claim that is true
    (E539).  With it gone, the claim is proved."""
    program = SET + fn("same(@Unit -> @Bool)", "  set(1);\n  set(2);\n  true",
                       ensures="@Bool.result", visibility="public")
    verified = pipeline.verify(program)
    assert "E539" not in [d.error_code for d in verified.warnings]
    assert _statuses(program, "same", "ensures") == ["verified"]


@pytest.mark.parametrize("body", [
    "  put(5);\n  let @Nat = read(());\n  @Nat.0 == 5",
    "  put(1);\n  let @Nat = read(());\n  let @Nat = read(());\n"
    "  @Nat.0 == @Nat.1",
], ids=["repro_put_then_read", "repro_two_reads"])
def test_a_true_claim_about_the_state_is_tier_3(body: str) -> None:
    """The verifier holds no fact of the state, so it neither proves the
    claim nor refuses it: no refutation rests on a result whose callee's
    `ensures` holds a stand-in."""
    program = READ + fn("same(@Unit -> @Bool)", body, ensures="@Bool.result",
                        visibility="public") + _RUNS_SAME
    assert pipeline.run(program, "main", []).ok
    verified = pipeline.verify(program)
    assert not verified.errors
    assert _statuses(program, "same", "ensures") == ["tier3"]


def test_two_evaluations_of_one_call_are_two_readings() -> None:
    """A measure is evaluated at entry and at each recursive call, so a call
    inside it is one node read for two states: the arguments tell them apart.
    Sharing the state after both made `n == n - 1`, which proved the
    measure's decrease whatever it was."""
    measure = handling("@Nat.0", "    set(@Nat.0);\n    7")
    program = SET + fn(
        "down(@Nat -> @Nat)",
        "  if @Nat.0 == 0 then { 0 } else { down(@Nat.0 - 1) }",
        decreases=measure, effects=PURE)
    assert _statuses(program, "down", "decreases") == ["tier3"]


def test_a_call_in_a_contract_is_told_apart_by_its_arguments() -> None:
    """The `ensures` of `probe` calls a pure helper, one node read for two
    calls of `probe` and so for two arguments of the helper."""
    program = fn(
        "five(@Nat -> @Bool)", "  @Nat.0 == 5", effects=PURE,
        ensures="@Bool.result == (@Nat.0 == 5)",
    ) + fn("probe(@Nat -> @Nat)", IS_FIVE, effects=PURE,
           ensures="(@Nat.result == 1) == five(@Nat.0) && @Nat.result <= 1",
    ) + fn("same(@Unit -> @Bool)",
           "  let @Nat = probe(5);\n  let @Nat = probe(6);\n"
           "  @Nat.0 == @Nat.1",
           ensures="@Bool.result", effects=PURE, visibility="public")
    assert pipeline.run(program, "same", []).trap is not None
    assert _statuses(program, "same", "ensures") == ["violated"]


def test_a_call_that_reads_state_in_a_contract_is_told_apart() -> None:
    """The `ensures` of `probe` calls a function that reads a `handle`'s
    state, with no argument to tell its two readings apart."""
    program = FORMS["handle_calling"] + fn(
        "same(@Unit -> @Bool)",
        "  let @Nat = probe(5);\n  let @Nat = probe(6);\n"
        "  @Nat.0 == @Nat.1",
        ensures="@Bool.result", effects=PURE, visibility="public")
    assert pipeline.run(program, "same", []).trap is not None
    assert _statuses(program, "same", "ensures") == ["tier3"]


def test_equal_readings_are_still_one_value() -> None:
    """The key splits by what a node reads and by nothing else: two calls
    with the same argument read one predicate, and what the caller's
    `requires` says of a value meets the same `requires` of its callee."""
    twice = FORMS["under_a_quantifier"] + fn(
        "same(@Nat -> @Bool)",
        "  let @Nat = probe(@Nat.0);\n  let @Nat = probe(@Nat.1);\n"
        "  (@Nat.0 == 1) == (@Nat.1 == 1)",
        ensures="@Bool.result", effects=PURE, visibility="public")
    assert _statuses(twice, "same", "ensures") == ["verified"]
    passed_on = fn(
        "small(@Nat -> @Bool)", "  @Nat.0 < 5", effects=PURE,
        ensures="@Bool.result == " + under("@Nat.1 < 5"),
    ) + fn("need(@Nat -> @Nat)", "  0", requires="small(@Nat.0)",
           effects=PURE) + fn(
        "same(@Nat -> @Nat)", "  need(@Nat.0)", requires="small(@Nat.0)",
        effects=PURE, visibility="public")
    assert _statuses(passed_on, "same", "call_pre") == ["verified"]


@pytest.mark.parametrize("owed", [
    "@Int.0 > 0", "@Int.0 > 0 && @Int.0 < 100",
], ids=["repro_one_part", "repro_two_parts"])
def test_a_tainted_argument_keeps_what_it_owes(owed: str) -> None:
    """A callee's facts hold under what its arguments owe its parameters.  A
    result no refutation may rest on is no stand-in, so what it owes is still
    asked of it, and the facts prove nothing in its absence."""
    program = f"type Pos = {{ @Int | {owed} }};\n\n" + READ.replace(
        "Nat", "Int") + fn(
        "up(@Pos -> @Int)", "  @Pos.0", ensures="@Int.result > 0",
        effects=PURE) + fn(
        "same(@Unit -> @Int)",
        "  put(0 - 5);\n  let @Int = read(());\n  up(@Int.0)",
        ensures="@Int.result > 0", effects="effects(<State<Int>>)",
        visibility="public") + under_handler("same(())", returns="Int")
    assert pipeline.run(program, "main", []).trap is not None
    assert _statuses(program, "same", "ensures") == ["tier3"]


def test_a_value_built_on_a_tainted_result_keeps_what_it_owes() -> None:
    """The same through a second call, tainted by its argument alone."""
    program = "type Pos = { @Int | @Int.0 > 0 };\n\n" + READ.replace(
        "Nat", "Int") + fn(
        "on(@Int -> @Int)", "  @Int.0", ensures="@Int.result == @Int.0",
        effects=PURE) + fn(
        "up(@Pos -> @Int)", "  @Pos.0", ensures="@Int.result > 0",
        effects=PURE) + fn(
        "same(@Unit -> @Int)",
        "  put(0 - 5);\n  let @Int = on(read(()));\n  up(@Int.0)",
        ensures="@Int.result > 0", effects="effects(<State<Int>>)",
        visibility="public") + under_handler("same(())", returns="Int")
    assert pipeline.run(program, "main", []).trap is not None
    assert _statuses(program, "same", "ensures") == ["tier3"]


def test_a_stand_in_outweighs_a_callees_ensures() -> None:
    """A value built on both is one a stand-in decides, in either order."""
    smt = SmtContext()
    opaque, promised = z3.Int("_opaque_get_1_1"), z3.Int("promised")
    smt._taint(promised, kind=Weak.PROMISED)
    for name, by, decided in (("one", (promised,), False),
                              ("two", (promised, opaque), True)):
        built = z3.Int(name)
        smt._taint(built, by)
        assert smt._mentions_stand_in(built)
        assert smt._mentions_stand_in(built, Weak.TIED) is decided
    smt._taint(promised, (opaque,))
    smt._taint(promised, kind=Weak.PROMISED)
    assert smt._mentions_stand_in(promised, Weak.UNREAD)


def test_a_reset_forgets_which_values_are_weak() -> None:
    """The record is by a term's id, which a later term may be given.  Read
    as a stand-in, that term would lose what it owes at a call's binding, and
    the callee's facts would be assumed without it."""
    smt = SmtContext()
    term = z3.Int("owing")
    for kind in Weak:
        smt._taint(term, kind=kind)
        assert smt._statable_part(term > 0) is None or kind is Weak.PROMISED
        smt.reset()
        assert not smt._mentions_stand_in(term)
        assert smt._statable_part(term > 0) is not None


def test_an_argument_a_stand_in_decides_is_left_to_its_check() -> None:
    """The other side of the test above: what a stand-in itself owes is no
    guard on the callee's facts (#1696).  The call checks it at run time, so
    a run past the call holds it."""
    program = """\
type Small = { @Int | @Int.0 <= 7 };

private fn near(@Small -> @Int)
  requires(true)
  ensures(@Small.0 <= 7)
  effects(pure)
{
  @Small.0
}

public fn same(@Unit -> @Bool)
  requires(true)
  ensures(true)
  effects(<Random>)
{
  let @Int = Random.random_int(5, 5);
  let @Nat = { near(@Int.0); 1 };
  assert(@Int.0 <= 7);
  true
}
"""
    assert pipeline.run(program, "same", []).ok
    assert _statuses(program, "same", "assert") == ["verified"]


# -- The key itself ----------------------------------------------------

BOOL_TYPE = ast.NamedType("Bool", None)
NAT_TYPE = ast.NamedType("Nat", None)


def _slot(name: str, index: int) -> ast.SlotRef:
    return ast.SlotRef(type_name=name, type_args=None, index=index)


def _closure(body: ast.Expr) -> ast.AnonFn:
    return ast.AnonFn(params=(NAT_TYPE,), return_type=BOOL_TYPE,
                      effect=ast.PureEffect(), body=ast.Block((), body))


def test_an_unresolved_reference_splits_and_never_joins() -> None:
    """A reference the environment does not hold is keyed by every binding it
    does hold: what the key cannot name, it may not call equal."""
    smt = SmtContext()
    node = _closure(_slot("Int", 0))
    one, two = z3.Int("one"), z3.Int("two")
    first = smt._reads_digest(node, SlotEnv().push("Nat", one))
    second = smt._reads_digest(node, SlotEnv().push("Nat", two))
    assert first != second
    assert first == smt._reads_digest(node, SlotEnv().push("Nat", one))


def test_a_reference_a_binder_holds_is_not_a_read() -> None:
    smt = SmtContext()
    env = SlotEnv().push("Nat", z3.Int("one")).push("Nat", z3.Int("two"))
    held = smt._reads_digest(_closure(_slot("Nat", 0)), env)
    assert held == ()
    nearest = smt._reads_digest(_closure(_slot("Nat", 1)), env)
    assert nearest == smt._reads_digest(_slot("Nat", 0), env)
    further = smt._reads_digest(_closure(_slot("Nat", 2)), env)
    assert further == smt._reads_digest(_slot("Nat", 1), env)


def test_the_result_in_force_is_a_read() -> None:
    smt = SmtContext()
    node = _closure(ast.ResultRef("Nat", None))
    smt.set_result_var(z3.Int("one"))
    first = smt._reads_digest(node, SlotEnv())
    smt.set_result_var(z3.Int("two"))
    assert smt._reads_digest(node, SlotEnv()) != first


def test_an_argument_a_clause_was_given_is_a_read() -> None:
    """A built-in's clause is read with the call's arguments in place of its
    parameters, so a literal argument is a read no slot reference shows."""
    smt = SmtContext()
    argument = ast.IntLit(5)
    node = _closure(ast.BinaryExpr(ast.BinOp.EQ, argument, ast.IntLit(5)))
    keys = []
    for value in (5, 6):
        smt._clause_arguments = {id(argument): z3.IntVal(value)}
        keys.append(smt._reads_digest(node, SlotEnv()))
    assert keys[0] != keys[1]


def test_all_there_is_to_read_is_every_part_of_it() -> None:
    """What a call that reads state is keyed by: every binding, the result in
    force and the call whose contract is being read, each on its own."""
    smt = SmtContext()
    env = SlotEnv().push("Nat", z3.Int("one"))
    get = ast.QualifiedCall("State", "get", (ast.UnitLit(),))
    first = smt._reads_digest(get, env)
    assert first == smt._reads_digest(get, env)
    assert first != smt._reads_digest(get, env.push("Int", z3.Int("two")))
    smt.set_result_var(z3.Int("result"))
    second = smt._reads_digest(get, env)
    assert second != first
    smt._contract_call = smt._call_key(get, [z3.Int("one")], env)
    assert smt._reads_digest(get, env) not in (first, second)


def test_a_key_holds_the_terms_it_names() -> None:
    """A key names a term by its id, and Z3 gives a collected term's id to
    the next term made: the second of two temporary arguments must not
    answer to the first one's key."""
    smt = SmtContext()
    x = z3.Int("x")
    keys = [smt._reads_digest(_slot("Int", 0), SlotEnv().push("Int", x + n))
            for n in range(1000, 1050)]
    assert len(set(keys)) == len(keys)
    smt.reset()
    assert not smt._key_terms


def test_a_scope_says_what_a_free_reference_names_outside() -> None:
    """`Scope.outer_index` is the one place a reference is counted past the
    binders between it and where it is bound."""
    node = _closure(ast.BinaryExpr(
        ast.BinOp.EQ, _slot("Nat", 0), _slot("Nat", 3)))
    found = [scope.outer_index(ref.type_name, ref.index)
             for ref, scope in fold.scoped(node, lambda te: "Nat")
             if isinstance(ref, ast.SlotRef)]
    assert found == [None, 2]
