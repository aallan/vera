"""Every refinement row below a value's head is named by a record (#1542's
remaining lines).

A refinement written below a composite's head (a tuple component, an
`Option` payload, a constructor's field, a carrier's element) is a row of
the obligation table wherever a value takes the type: the table lists it at
every expression position the hand-down reaches and, by rule 1, at every
binder (a destructure's, a `match` binder's, a sub-pattern's).  By rule 3
the verifier records each such row that no position discharged, by one
sweep once the function is done (`ContractVerifier._sweep_below_head`),
from the value the row takes, in the row's own evaluation (the body or a
handler clause's copy): a proof, a refusal (`E505`), or Tier 3, disclosed
(`E506`) where no check guards the row.  A slot bound to a construction
still counts as built at the position it is handed to, so that position
records nothing; the sweep records its component instead (the site its
diagnostic names is "a component position").

Each repro below was silent before: verify passed with no record of the
component, and the run returned the violating component (or trapped at a
check no record named: a Tier 1 the run refuted, or a `W004`).  Each now
asserts the whole outcome: whether verify passes, every diagnostic code,
every `refine_bind` and `nat_bind` record (status, code, text), and the
run at a violating argument.  `Small` is a refinement the solver decides
(so an opaque producer is refuted); `Short` is one it cannot (so the row is
disclosed, or Tier 3 where a check answers it).
"""

from __future__ import annotations

import pytest

from tests import pipeline

pytestmark = pytest.mark.matrix(
    decides=["vera/obligations/table.py", "vera/verifier.py"],
)

_PRELUDE = """\
type Small = { @Int | @Int.0 < 10 };
type Short = { @Int | string_length(int_to_string(@Int.0)) < 3 };

private fn sc(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Int.0
}

private fn mk(@Int -> @Tuple<Int, Int>)
  requires(true)
  ensures(true)
  effects(pure)
{
  Tuple(@Int.0, 0)
}

private fn mko(@Int -> @Option<Int>)
  requires(true)
  ensures(true)
  effects(pure)
{
  Some(@Int.0)
}

private fn rd(@Tuple<Int, Int> -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  let Tuple<@Int, @Int> = @Tuple<Int, Int>.0;
  @Int.1
}

"""


def _go(body: str) -> str:
    return _PRELUDE + (
        "public fn go(@Int -> @Int)\n"
        "  requires(true)\n"
        "  ensures(true)\n"
        "  effects(pure)\n"
        "{\n" + body + "}\n")


Outcome = tuple[bool, list[str], list[tuple[str, str, str]],
                tuple[str, object]]


def _outcome(src: str, arg: int) -> Outcome:
    """Whether `vera verify` passes, its diagnostic codes, the program's
    `refine_bind` and `nat_bind` records, and `go(arg)`'s run."""
    verified = pipeline.verify(src, reconcile=True)
    codes = sorted({d.error_code for d in verified.diagnostics})
    records = sorted(
        (o.status, o.error_code or "", o.expr_text)
        for o in verified.obligations
        if o.kind in ("refine_bind", "nat_bind"))
    ran = pipeline.run(src, fn="go", args=[arg])
    run: tuple[str, object] = (
        ("trap", str(ran.trap).splitlines()[0]) if ran.trap is not None
        else ("value", ran.value))
    return verified.ok, codes, records, run


def test_repro_a_destructure_binders_component_is_refuted() -> None:
    """Rule 1: a destructure's binder gives its component `Tuple<Small,
    Int>` below the head; an opaque producer is refuted there."""
    src = _go("  let Tuple<@Tuple<Small, Int>, @Int> = Tuple(mk(@Int.0), 1);\n"
              "  rd(@Tuple<Small, Int>.0)\n")
    assert _outcome(src, 50) == (
        False, ["E505"],
        [("violated", "E505", "@Tuple<Small, Int> [Tuple.0]")],
        ("value", 50))


def test_repro_a_destructure_binders_component_read_by_a_match_is_refuted() -> None:
    """Rule 3's query names the binder's own value: the destructure gives
    its component `Tuple<Small, Int>`, a `match` then reads it, and that
    narrowing publishes the declared type's fact over the component.  The
    fact is the row's own goal, so the sweep's query never reads it; read
    back, it "proved" the row from itself and the row was only disclosed
    (`E506`) where the same value at a `let` is refused."""
    src = _go("  let Tuple<@Tuple<Small, Int>, @Int> = Tuple(mk(@Int.0), 1);\n"
              "  match @Tuple<Small, Int>.0 {\n"
              "    Tuple(@Int, @Int) -> @Int.1\n"
              "  }\n")
    assert _outcome(src, 50) == (
        False, ["E505"],
        [("violated", "E505", "@Tuple<Small, Int> [Tuple.0]")],
        ("value", 50))


def test_repro_a_match_binders_payload_is_disclosed() -> None:
    """Rule 1: a `match` binder at `Option<Short>` below the head; the
    solver cannot decide `Short`, and no check reads the payload."""
    src = _go("  match mko(@Int.0) {\n"
              "    @Option<Short> -> match @Option<Short>.0 {\n"
              "      Some(@Int) -> @Int.0,\n"
              "      None -> 0\n"
              "    }\n"
              "  }\n")
    assert _outcome(src, 5000) == (
        True, ["E506"],
        [("tier3_unguarded", "E506", "@Option<Short> [Some.0]")],
        ("value", 5000))


def test_repro_a_sub_pattern_binders_component_is_refuted() -> None:
    """Rule 1: a sub-pattern binder at `Tuple<Small, Int>`."""
    src = _go("  match Some(mk(@Int.0)) {\n"
              "    Some(@Tuple<Small, Int>) -> rd(@Tuple<Small, Int>.0),\n"
              "    None -> 0\n"
              "  }\n")
    assert _outcome(src, 50) == (
        False, ["E505"],
        [("violated", "E505", "@Tuple<Small, Int> [Tuple.0]")],
        ("value", 50))


def test_repro_a_binder_over_a_block_that_constructs_is_refuted() -> None:
    """Rule 1's one exclusion is a construction written at the binder's
    component itself, which the hand-down takes apart.  A block that ends in
    a construction is not handed down at a binder, so the binder's own row
    stands for it."""
    src = _go("  let Tuple<@Tuple<Small, Int>, @Int> = Tuple({\n"
              "    let @Bool = @Int.0 > 100;\n"
              "    Tuple(@Int.0, 0)\n"
              "  }, 1);\n"
              "  rd(@Tuple<Small, Int>.0)\n")
    assert _outcome(src, 50) == (
        False, ["E505"],
        [("violated", "E505", "@Tuple<Small, Int> [Tuple.0]")],
        ("value", 50))


def test_repro_a_binder_over_a_match_whose_arms_construct_is_refuted() -> None:
    """The same at a sub-pattern binder, through a `match` with a
    construction in each arm: neither arm's component had a row."""
    src = _go("  match Some(match @Int.0 > 100 {\n"
              "    true -> Tuple(3, 0),\n"
              "    false -> Tuple(@Int.0, 0)\n"
              "  }) {\n"
              "    Some(@Tuple<Small, Int>) -> rd(@Tuple<Small, Int>.0),\n"
              "    None -> 0\n"
              "  }\n")
    assert _outcome(src, 50) == (
        False, ["E505"],
        [("violated", "E505", "@Tuple<Small, Int> [Tuple.0]")],
        ("value", 50))


def test_repro_an_array_literals_element_component_is_refuted() -> None:
    """Rule 3: an array literal's element at `Tuple<Small, Int>`: the
    table lists the row (no store decomposes the tuple) and the sweep
    records it."""
    src = _go("  let @Array<Tuple<Small, Int>> = [mk(@Int.0)];\n"
              "  array_length(@Array<Tuple<Small, Int>>.0)\n")
    assert _outcome(src, 50) == (
        False, ["E505"],
        [("violated", "E505", "mk(@Int.0) [Tuple.0]")],
        ("value", 1))


def test_repro_a_map_insert_values_component_is_disclosed() -> None:
    """Rule 3: a `map_insert` value at `Tuple<Short, Int>`, read back."""
    src = _go(
        "  let @Map<Int, Tuple<Short, Int>> = "
        "map_insert(map_new(), 1, mk(@Int.0));\n"
        "  match map_get(@Map<Int, Tuple<Short, Int>>.0, 1) {\n"
        "    Some(@Tuple<Short, Int>) -> rd(@Tuple<Short, Int>.0),\n"
        "    None -> 0\n"
        "  }\n")
    assert _outcome(src, 5000) == (
        True, ["E506"],
        [("tier3_unguarded", "E506", "mk(@Int.0) [Tuple.0]")],
        ("value", 5000))


def test_repro_a_map_insert_values_component_is_refuted() -> None:
    """Rule 3: a `map_insert` value at `Tuple<Small, Int>`.  A `Set`'s
    element and a `Map`'s key have no component: each is a primitive or a
    refinement of one (E135, #1732)."""
    src = _go("  let @Map<Int, Tuple<Small, Int>> = "
              "map_insert(map_new(), 1, mk(@Int.0));\n"
              "  map_size(@Map<Int, Tuple<Small, Int>>.0)\n")
    assert _outcome(src, 50) == (
        False, ["E505"],
        [("violated", "E505", "mk(@Int.0) [Tuple.0]")],
        ("value", 1))


def test_repro_a_let_bound_construction_at_a_let_is_refuted() -> None:
    """Rule 3: `Tuple(sc(x), 0)` bound at `Tuple<Int, Int>` and handed on
    at `Tuple<Small, Int>`: the `let` counts the slot as built there and
    records nothing, and the sweep refutes the component (its `E505` names
    a component position)."""
    src = _go("  let @Tuple<Int, Int> = Tuple(sc(@Int.0), 0);\n"
              "  let @Tuple<Small, Int> = @Tuple<Int, Int>.0;\n"
              "  rd(@Tuple<Small, Int>.0)\n")
    assert _outcome(src, 50) == (
        False, ["E505"],
        [("violated", "E505", "@Tuple<Int, Int>.0 [Tuple.0]")],
        ("value", 50))


def test_repro_a_let_bound_construction_through_apply_fn_is_refuted() -> None:
    """Rule 3, the design's FALSE1: the same slot applied to a function
    value at `Tuple<Small, Int>`.  Before, verify passed with no record and
    the closure argument's check trapped (a Tier 1 the run refuted); now
    the sweep refutes the component (its `E505` names a component
    position), and the check still traps.  (The closure's own entry row is
    proved: its parameter is the closure's.)"""
    src = ("type FT = fn(Tuple<Small, Int> -> Int) effects(pure);\n"
           + _go("  let @Tuple<Int, Int> = Tuple(sc(@Int.0), 0);\n"
                 "  let @FT = fn(@Tuple<Small, Int> -> @Int) effects(pure) {\n"
                 "    rd(@Tuple<Small, Int>.0)\n"
                 "  };\n"
                 "  apply_fn(@FT.0, @Tuple<Int, Int>.0)\n"))
    assert _outcome(src, 50) == (
        False, ["E505"],
        [("verified", "", "@Tuple<Small, Int> [Tuple.0]"),
         ("violated", "E505", "@Tuple<Int, Int>.0 [Tuple.0]")],
        ("trap", "Refinement violation in closure argument (tuple component)"))


#: A refined head over a composite with a refined component: the head's
#: predicate is trivially true, and `Small` stands below it.
_TAGGED = "type Tagged = { @Tuple<Small, Int> | true };\n"


def test_repro_a_refined_heads_component_at_a_destructure_binder_is_refuted(
) -> None:
    """A record claims only the rows its query decided.  The binder's head
    query decides `Tagged`'s own predicate (`true`) and nothing below it;
    keyed by the binder's component value, it also claimed the binder's
    `[Tuple.0]` row, so the row read `verified` though `mk` establishes no
    `Small`, the sweep, which had refuted it, skipped it, and the run
    delivered 50 at `Small`."""
    src = _TAGGED + _go(
        "  let Tuple<@Tagged, @Int> = Tuple(mk(@Int.0), 1);\n"
        "  rd(@Tagged.0)\n")
    assert _outcome(src, 50) == (
        False, ["E505"],
        [("verified", "", "@Tagged"),
         ("violated", "E505", "@Tagged [Tuple.0]")],
        ("value", 50))


def test_repro_a_refined_heads_component_at_a_match_binder_is_refuted(
) -> None:
    """The same at a `match` binder over an opaque value."""
    src = _TAGGED + _go(
        "  match mk(@Int.0) {\n"
        "    @Tagged -> rd(@Tagged.0)\n"
        "  }\n")
    assert _outcome(src, 50) == (
        False, ["E505"],
        [("verified", "", "@Tagged"),
         ("violated", "E505", "@Tagged [Tuple.0]")],
        ("value", 50))


def test_repro_a_refined_heads_component_at_a_sub_pattern_binder_is_refuted(
) -> None:
    """The same at a sub-pattern binder over a value no construction is
    written for: the head query is recorded at the value the pattern takes
    apart, and claimed the binder's component row from there."""
    src = _TAGGED + (
        "private fn wrap(@Tuple<Int, Int> -> @Option<Tuple<Int, Int>>)\n"
        "  requires(true)\n"
        "  ensures(true)\n"
        "  effects(pure)\n"
        "{\n"
        "  Some(@Tuple<Int, Int>.0)\n"
        "}\n\n") + _go(
        "  match wrap(mk(@Int.0)) {\n"
        "    Some(@Tagged) -> rd(@Tagged.0),\n"
        "    None -> 0\n"
        "  }\n")
    assert _outcome(src, 50) == (
        False, ["E505"],
        [("verified", "", "@Tagged"),
         ("violated", "E505", "@Tagged [Tuple.0]")],
        ("value", 50))


def test_repro_a_refined_heads_component_at_an_array_element_is_refuted(
) -> None:
    """The same at an array literal's element, where the head row and the
    component row stood together before #1542's binder rows: the element's
    head query claimed the component, which `main` recorded `verified`."""
    src = _TAGGED + _go(
        "  let @Array<Tagged> = [mk(@Int.0)];\n"
        "  array_length(@Array<Tagged>.0)\n")
    assert _outcome(src, 50) == (
        False, ["E505"],
        [("verified", "", "mk(@Int.0)"),
         ("violated", "E505", "mk(@Int.0) [Tuple.0]")],
        ("value", 1))


def test_a_refined_heads_row_alone_at_a_binder_is_its_head_querys() -> None:
    """A refined head over a composite with no refined component has a head
    row alone, and the head query's record is that row's, as before."""
    src = ("type Pair = { @Tuple<Int, Int> | true };\n" + _go(
        "  let Tuple<@Pair, @Int> = Tuple(mk(@Int.0), 1);\n"
        "  rd(@Pair.0)\n"))
    assert _outcome(src, 50) == (
        True, [], [("verified", "", "@Pair")], ("value", 50))


_WHERE_HELPER = """\
where {
  fn helper(@Int -> @Int)
    requires(true)
    ensures(true)
    effects(pure)
  {
    @Int.0
  }
}
"""


def _swept_in_a_callee(helper: bool) -> str:
    """`prod` narrows a closure's result at a destructure's binder, a row
    the sweep records (undecided over the closure's result, so disclosed),
    and `go` proves its postcondition from `prod`'s result.  `prod` has a
    `where` helper when *helper*."""
    return (
        "type Small = { @Int | @Int.0 < 10 };\n"
        "type Mk = fn(Int -> Tuple<Int, Int>) effects(pure);\n\n"
        "private fn prod(@Mk, @Int -> @Tuple<Small, Int>)\n"
        "  requires(true)\n"
        "  ensures(true)\n"
        "  effects(pure)\n"
        "{\n"
        "  let Tuple<@Tuple<Small, Int>, @Int> ="
        " Tuple(apply_fn(@Mk.0, @Int.0), 1);\n"
        "  @Tuple<Small, Int>.0\n"
        "}\n" + (_WHERE_HELPER if helper else "") + "\n"
        "public fn go(@Mk, @Int -> @Int)\n"
        "  requires(true)\n"
        "  ensures(@Int.result < 10)\n"
        "  effects(pure)\n"
        "{\n"
        "  match prod(@Mk.0, @Int.0) {\n"
        "    Tuple(@Small, @Int) -> @Small.0\n"
        "  }\n"
        "}\n")


def _scoped(src: str) -> list[tuple[str, str, str, str, str]]:
    """Each record that is not a proof, with the function and the owner it
    is filed under."""
    return sorted(
        (o.fn_name, o.owner, o.kind, o.status, o.error_code or "")
        for o in pipeline.verify(src, reconcile=True).obligations
        if o.status != "verified")


def test_repro_a_swept_row_is_filed_under_its_function_past_a_where_helper(
) -> None:
    """The sweep runs once the function's `where` helpers are verified, each
    of which bound its own scope.  Its record is the function's all the
    same: filed under `prod` with no owner, so `go`, which looks `prod` up
    by its own name, finds the disclosure and its postcondition is demoted
    (`E534`) as it is with no helper.  Filed under the helper's scope, the
    record was `prod`'s with `prod` as owner, a helper's key, and `go`'s
    postcondition was proved from the disclosed type."""
    expected = [
        ("go", "", "ensures", "tier3", "E534"),
        ("go", "", "refine_bind", "tier3", ""),
        ("prod", "", "refine_bind", "tier3", "E506"),
        ("prod", "", "refine_bind", "tier3_unguarded", "E506"),
    ]
    assert _scoped(_swept_in_a_callee(helper=False)) == expected
    assert _scoped(_swept_in_a_callee(helper=True)) == expected
    helpers = {(o.fn_name, o.owner) for o in pipeline.verify(
        _swept_in_a_callee(helper=True)).obligations
        if o.fn_name == "helper"}
    assert helpers == {("helper", "prod")}


def test_repro_a_hand_down_row_is_filed_under_its_function_past_a_where_helper(
) -> None:
    """A store's record is made after the helpers too, and is the
    function's: no owner, where the helper's scope gave it `s`.  The
    element is decided where `set_add` builds the set (#1943): `@Int.0` may
    be `0`, so it is refused."""
    src = (
        "type Pos = { @Int | @Int.0 > 0 };\n\n"
        "public fn s(@Int -> @Int)\n"
        "  requires(true)\n"
        "  ensures(true)\n"
        "  effects(pure)\n"
        "{\n"
        "  let @Set<Pos> = set_add(set_new(), @Int.0);\n"
        "  helper(set_size(@Set<Pos>.0))\n"
        "}\n" + _WHERE_HELPER)
    assert _scoped(src) == [("s", "", "refine_bind", "violated", "E505")]


def _arm(requires: str, scrutinee: str, value: str, arms: str) -> str:
    """`go(@Int, @Int)` under *requires*, binding *value* at *scrutinee*'s
    type and matching it with *arms*."""
    return (
        "type Small = { @Int | @Int.0 < 10 };\n\n"
        "public fn go(@Int, @Int -> @Int)\n"
        f"  requires({requires})\n"
        "  ensures(true)\n"
        "  effects(pure)\n"
        "{\n"
        f"  let @{scrutinee} = {value};\n"
        f"  match @{scrutinee}.0 {{\n{arms}  }}\n"
        "}\n")


def _outcome2(src: str, args: list[int]) -> Outcome:
    """`_outcome` for `go(@Int, @Int)`."""
    verified = pipeline.verify(src, reconcile=True)
    codes = sorted({d.error_code for d in verified.diagnostics})
    records = sorted(
        (o.status, o.error_code or "", o.expr_text)
        for o in verified.obligations
        if o.kind in ("refine_bind", "nat_bind"))
    ran = pipeline.run(src, fn="go", args=args)
    run: tuple[str, object] = (
        ("trap", str(ran.trap).splitlines()[0]) if ran.trap is not None
        else ("value", ran.value))
    return verified.ok, codes, records, run


_PAIR = "Tuple<Tuple<Int, Int>, Int>"
_PAIR_VALUE = "Tuple(Tuple(@Int.1, 0), @Int.0)"
_SIBLING_ARMS = "    Tuple(@Tuple<Small, Int>, 3) -> 1,\n    _ -> 0\n"
_EARLIER_ARMS = ("    Tuple(@Tuple<Int, Int>, 3) -> 0,\n"
                 "    @Tuple<Tuple<Small, Int>, Int> -> 1\n")


def test_repro_a_sub_pattern_binders_row_is_proved_from_a_sibling_literal(
) -> None:
    """A sub-pattern binder's row below its head is decided inside its arm:
    the arm is taken only when the sibling is `3`, and then the `requires`
    gives the component `Small`.  Decided at the scrutinee, with no arm's
    fact, the row was refused (`E505`) for a program that never binds a
    violating component."""
    src = _arm("@Int.0 != 3 || @Int.1 < 10", _PAIR, _PAIR_VALUE,
               _SIBLING_ARMS)
    assert _outcome2(src, [5, 3]) == (
        True, [], [("verified", "", "@Tuple<Small, Int> [Tuple.0]")],
        ("value", 1))


def test_repro_a_sub_pattern_binders_row_with_no_fact_is_still_refuted(
) -> None:
    """The twin: the arm's fact gives nothing about the component, so the
    row is refuted at a value the arm takes, as before."""
    src = _arm("true", _PAIR, _PAIR_VALUE, _SIBLING_ARMS)
    assert _outcome2(src, [50, 3]) == (
        False, ["E505"],
        [("violated", "E505", "@Tuple<Small, Int> [Tuple.0]")],
        ("value", 1))


def test_repro_a_match_binders_row_is_proved_from_an_earlier_arms_negation(
) -> None:
    """A `match` binder's row below its head is decided under the negation
    of the exact earlier arm: the second arm is taken only when the sibling
    is not `3`, and then the `requires` gives the component `Small`."""
    src = _arm("@Int.0 == 3 || @Int.1 < 10", _PAIR, _PAIR_VALUE,
               _EARLIER_ARMS)
    assert _outcome2(src, [50, 3]) == (
        True, [],
        [("verified", "", "@Tuple<Tuple<Small, Int>, Int> [Tuple.0.Tuple.0]")],
        ("value", 0))


def test_repro_a_match_binders_row_past_an_earlier_arm_is_still_refuted(
) -> None:
    """The twin: the earlier arm's negation gives nothing about the
    component, so the row is refuted at a value the second arm takes."""
    src = _arm("@Int.0 != 3 || @Int.1 < 10", _PAIR, _PAIR_VALUE,
               _EARLIER_ARMS)
    assert _outcome2(src, [50, 5]) == (
        False, ["E505"],
        [("violated", "E505",
          "@Tuple<Tuple<Small, Int>, Int> [Tuple.0.Tuple.0]")],
        ("value", 1))


_OPT = "Tuple<Tuple<Int, Int>, Option<Int>>"
_OPT_VALUE = ("Tuple(Tuple(@Int.1, 0), "
              "if @Int.0 == 0 then { None } else { Some(@Int.0) })")
_NONE_ARMS = "    Tuple(@Tuple<Small, Int>, None) -> 1,\n    _ -> 0\n"


def test_repro_a_sub_pattern_binders_row_is_proved_from_a_sibling_constructor(
) -> None:
    """The arm is taken only when the sibling is `None`, which the value is
    only when the second argument is `0`, and then the `requires` gives the
    component `Small`."""
    src = _arm("@Int.0 != 0 || @Int.1 < 10", _OPT, _OPT_VALUE, _NONE_ARMS)
    assert _outcome2(src, [50, 1]) == (
        True, [], [("verified", "", "@Tuple<Small, Int> [Tuple.0]")],
        ("value", 0))


def test_repro_a_sub_pattern_binders_row_past_a_sibling_constructor_is_refuted(
) -> None:
    """The twin: `None` gives nothing about the component."""
    src = _arm("@Int.0 == 0 || @Int.1 < 10", _OPT, _OPT_VALUE, _NONE_ARMS)
    assert _outcome2(src, [50, 0]) == (
        False, ["E505"],
        [("violated", "E505", "@Tuple<Small, Int> [Tuple.0]")],
        ("value", 1))


# ---------------------------------------------------------------------------
# A swept proof is screened with the function's other proofs
# ---------------------------------------------------------------------------


def _only_swept_proof(assume: str) -> str:
    """A function whose one provable row is below a `match` binder's head:
    its `ensures` is a run-time check, so no proof is on record when the
    premise screen runs."""
    return (
        "type Small = { @Int | @Int.0 < 10 };\n\n"
        "public fn go(@Tuple<Tuple<Int, Int>, Int>, @Int -> @Int)\n"
        "  ensures(sqrt(3.0) > 1.0)\n"
        "  effects(pure)\n"
        "{\n"
        f"{assume}"
        "  match @Tuple<Tuple<Int, Int>, Int>.0 {\n"
        "    Tuple(@Tuple<Small, Int>, 3) -> 1,\n"
        "    _ -> 0\n"
        "  }\n"
        "}\n")


def test_repro_a_swept_proof_under_contradictory_premises_is_refused() -> None:
    """The sweep records after the premise screen runs.  `assume(false)`
    entails every goal, so the row's proof is the contradiction's, and the
    screen counts a proof the walk decided and the sweep has yet to record:
    the function is refused (E538) and the row is demoted with the rest."""
    rows = [
        (o.kind, o.status, o.error_code or "")
        for o in pipeline.verify(
            _only_swept_proof("  assume(false);\n"), reconcile=True).obligations
    ]
    assert ("refine_bind", "tier3_unguarded", "E538") in rows, rows
    assert not any(status == "verified" for _, status, _ in rows), rows


def test_repro_a_swept_row_under_consistent_premises_is_still_refuted() -> None:
    """The twin: with no contradiction the screen changes nothing, and the
    component, any `Int`, is refuted."""
    rows = [
        (o.kind, o.status, o.error_code or "")
        for o in pipeline.verify(_only_swept_proof(""), reconcile=True).obligations
    ]
    assert ("refine_bind", "violated", "E505") in rows, rows
