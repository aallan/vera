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
handler clause's copy, line 4): a proof, a refusal (`E505`), or Tier 3,
disclosed (`E506`) where no check guards the row.  By rule 4 a slot bound to
a construction is not a construction: only a construction written at the
position is excluded, so a `let`-bound construction handed on at a refined
type is asked at the position.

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
type Short = { @Int | string_length(to_string(@Int.0)) < 3 };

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


def test_repro_a_set_add_elements_component_is_refuted() -> None:
    """Rule 3: a `set_add` element at `Tuple<Small, Int>`."""
    src = _go("  let @Set<Tuple<Small, Int>> = set_add(set_new(), mk(@Int.0));\n"
              "  set_size(@Set<Tuple<Small, Int>>.0)\n")
    assert _outcome(src, 50) == (
        False, ["E505"],
        [("violated", "E505", "mk(@Int.0) [Tuple.0]")],
        ("value", 1))


def test_repro_a_let_bound_construction_at_a_let_is_refuted() -> None:
    """Rule 4: a slot bound to a construction is no construction at the
    position: `Tuple(sc(x), 0)` bound at `Tuple<Int, Int>` and handed on at
    `Tuple<Small, Int>` is asked there, and refuted."""
    src = _go("  let @Tuple<Int, Int> = Tuple(sc(@Int.0), 0);\n"
              "  let @Tuple<Small, Int> = @Tuple<Int, Int>.0;\n"
              "  rd(@Tuple<Small, Int>.0)\n")
    assert _outcome(src, 50) == (
        False, ["E505"],
        [("violated", "E505", "@Tuple<Int, Int>.0 [Tuple.0]")],
        ("value", 50))


def test_repro_a_let_bound_construction_through_apply_fn_is_refuted() -> None:
    """Rule 4, the design's FALSE1: the same slot applied to a function
    value at `Tuple<Small, Int>`.  Before, verify passed with no record and
    the closure argument's check trapped (a Tier 1 the run refuted); now
    the argument is refuted, and the check still traps.  (The closure's
    own entry row is proved: its parameter is the closure's.)"""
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


_NAT_RESUME = """\
type NonzeroNat = { @Nat | @Nat.0 != 0 };

public fn go(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  handle[State<NonzeroNat>](@NonzeroNat = 1) {
    get(@Unit) -> { resume(@Int.0) },
    put(@NonzeroNat) -> { resume(()) }
  } in {
    nat_to_int(get(()))
  }
}
"""

_MAP_WITH = """\
type Pos = { @Int | @Int.0 > 0 };

private fn opq(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Int.0
}

public fn go(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  handle[State<Map<Int, Pos>>](@Map<Int, Pos> = map_new()) {
    get(@Unit) -> { resume(@Map<Int, Pos>.0) } with @Map<Int, Pos> = map_insert(map_new(), 1, opq(@Int.0)),
    put(@Map<Int, Pos>) -> { resume(()) }
  } in {
    let @Map<Int, Pos> = get(());
    0
  }
}
"""


def test_repro_a_clause_resumes_nat_row_has_its_record() -> None:
    """Line 4: a `get` clause's `resume(@Int.0)` at `State<NonzeroNat>` is
    evaluated in the clause's copy; its `nat_bind` row was left out of the
    hand-down (`W004`: a check no record named).  Now Tier 3 with its
    check, which traps at a negative argument."""
    assert _outcome(_NAT_RESUME, -5) == (
        True, ["E506"],
        [("tier3", "", "@Int.0"), ("tier3", "E506", "@Int.0"),
         ("verified", "", "1")],
        ("trap", "Refinement violation in State get resume"))


def test_repro_a_with_updates_map_value_row_has_its_record() -> None:
    """Line 4: a `with` update's `map_insert` value at `State<Map<Int,
    Pos>>`, in the clause's copy (`W004` before).  Now Tier 3 with its
    check, which traps."""
    assert _outcome(_MAP_WITH, -5) == (
        True, [], [("tier3", "", "opq(@Int.0)")],
        ("trap", "Refinement violation in map value insert"))
