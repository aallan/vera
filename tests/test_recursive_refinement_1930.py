"""A recursive data type's refinements are read at the values a program
binds (#1930, spec §2.6.4).

A value meets a recursive data type exactly when its own level meets what
the type states there and each recursive component meets the type.  The
verifier states the recursive position of a type as an opaque predicate,
`refines_K(v)` ("v meets K's refinements at every depth"), and before this
change it had no definition: a function holding `refines_K` of the tail it
bound out of its parameter could not read one level of it, so a call that
passed the tail on did not meet the callee's guard, which asks that level,
and a postcondition resting on the callee's was refused (`E500`) with a
counterexample (`Link(1, Link(0, End))`) that is no value of the type.

Where a `match` arm or a destructuring `let` binds a component of a
recursive data type, or a nested pattern takes it apart further, the
definition is instantiated at that term alone: `refines_K(binder) => <one
level of K at binder>`, the level the guard asks, term for term.  It is an
arm's fact, read through the one gate a reader's facts pass
(`_established_facts`), so a value whose narrowing was disclosed (`E506`)
licenses nothing.

Each `repro` test below is red at `main` 4468a627 for the reason it exists.
The class instrument is `tests/test_recursive_position_matrix_1930.py`.
"""

from __future__ import annotations

import pytest

from tests import pipeline

FILE = "recursive_refinement_1930.vera"

CHAIN = """\
type Pos = { @Int | @Int.0 > 0 };

private data Chain { End, Link(Pos, Chain) }

private fn first_pos(@Chain -> @Bool)
  requires(true)
  ensures(@Bool.result)
  effects(pure)
{
  match @Chain.0 {
    End -> true,
    Link(@Pos, @Chain) -> @Pos.0 > 0
  }
}

private fn all_pos(@Chain -> @Bool)
  requires(true)
  ensures(@Bool.result)
  decreases(@Chain.0)
  effects(pure)
{
  match @Chain.0 {
    End -> true,
    Link(@Pos, @Chain) -> @Pos.0 > 0 && all_pos(@Chain.0)
  }
}

private fn total(@Chain -> @Int)
  requires(true)
  ensures(@Int.result >= 0)
  decreases(@Chain.0)
  effects(pure)
{
  match @Chain.0 {
    End -> 0,
    Link(@Pos, @Chain) -> 1 + total(@Chain.0)
  }
}

private fn second_pos(@Chain -> @Bool)
  requires(true)
  ensures(@Bool.result)
  effects(pure)
{
  match @Chain.0 {
    End -> true,
    Link(@Pos, @Chain) -> first_pos(@Chain.0)
  }
}

private fn deep(@Chain -> @Bool)
  requires(true)
  ensures(@Bool.result)
  effects(pure)
{
  match @Chain.0 {
    Link(@Pos, Link(@Pos, Link(@Pos, @Chain))) -> first_pos(@Chain.0),
    _ -> true
  }
}

public fn go(@Int -> @Int)
  requires(@Int.0 > 0)
  ensures(true)
  effects(pure)
{
  let @Chain = Link(1, Link(2, Link(3, Link(@Int.0, End))));
  if all_pos(@Chain.0) && second_pos(@Chain.0) && deep(@Chain.0)
    && first_pos(@Chain.0) then { total(@Chain.0) } else { 0 - 1 }
}
"""

#: The tail bound by a destructuring `let` of a component of the arm's
#: binder, a `Tuple` the recursion runs through.
DESTRUCTURE = """\
type Pos = { @Int | @Int.0 > 0 };

private data Chain { End, Link(Tuple<Pos, Chain>) }

private fn first_pos(@Chain -> @Bool)
  requires(true)
  ensures(@Bool.result)
  effects(pure)
{
  match @Chain.0 {
    End -> true,
    Link(@Tuple<Pos, Chain>) -> {
      let Tuple<@Pos, @Chain> = @Tuple<Pos, Chain>.0;
      @Pos.0 > 0
    }
  }
}

private fn all_pos(@Chain -> @Bool)
  requires(true)
  ensures(@Bool.result)
  decreases(@Chain.0)
  effects(pure)
{
  match @Chain.0 {
    End -> true,
    Link(@Tuple<Pos, Chain>) -> {
      let Tuple<@Pos, @Chain> = @Tuple<Pos, Chain>.0;
      @Pos.0 > 0 && all_pos(@Chain.0)
    }
  }
}

private fn second_pos(@Chain -> @Bool)
  requires(true)
  ensures(@Bool.result)
  effects(pure)
{
  match @Chain.0 {
    End -> true,
    Link(@Tuple<Pos, Chain>) -> {
      let Tuple<@Pos, @Chain> = @Tuple<Pos, Chain>.0;
      first_pos(@Chain.0)
    }
  }
}

public fn go(@Int -> @Int)
  requires(@Int.0 > 0)
  ensures(true)
  effects(pure)
{
  let @Chain = Link(Tuple(1, Link(Tuple(@Int.0, End))));
  if all_pos(@Chain.0) && second_pos(@Chain.0) then { 1 } else { 0 }
}
"""

#: Two data types recursive through each other: a value of `A` holds
#: `refines_A` two levels down, and the binder there reads it.
MUTUAL = """\
type Pos = { @Int | @Int.0 > 0 };

private data A { AE, AL(Pos, B) }

private data B { BE, BL(Pos, A) }

private fn a_first(@A -> @Bool)
  requires(true)
  ensures(@Bool.result)
  effects(pure)
{
  match @A.0 {
    AE -> true,
    AL(@Pos, @B) -> @Pos.0 > 0
  }
}

private fn a_second(@A -> @Bool)
  requires(true)
  ensures(@Bool.result)
  effects(pure)
{
  match @A.0 {
    AE -> true,
    AL(@Pos, @B) -> match @B.0 {
      BE -> true,
      BL(@Pos, @A) -> a_first(@A.0)
    }
  }
}

private fn all_a(@A -> @Bool)
  requires(true)
  ensures(@Bool.result)
  decreases(@A.0)
  effects(pure)
{
  match @A.0 {
    AE -> true,
    AL(@Pos, @B) -> match @B.0 {
      BE -> true,
      BL(@Pos, @A) -> @Pos.0 > 0 && all_a(@A.0)
    }
  }
}

public fn go(@Int -> @Int)
  requires(@Int.0 > 0)
  ensures(true)
  effects(pure)
{
  let @A = AL(1, BL(2, AL(@Int.0, BE)));
  if a_second(@A.0) && all_a(@A.0) then { 1 } else { 0 }
}
"""


def _ensures(source: str) -> dict[str, str]:
    verified = pipeline.verify(source, file=FILE, reconcile=True)
    assert verified.ran, verified.diagnostics
    codes = {d.error_code for d in verified.diagnostics}
    assert not codes & {"E541", "W004"}, codes
    return {o.fn_name: o.status for o in verified.obligations
            if o.kind == "ensures"}


def test_first_pos_reads_its_own_binder_as_at_main() -> None:
    """The control: a function that reads the level its own arm binds is
    proved, before the change and after."""
    assert _ensures(CHAIN)["first_pos"] == "verified"


@pytest.mark.parametrize("fn", ["all_pos", "total", "second_pos", "deep"])
def test_repro_1930_a_tail_passed_on_meets_the_callees_guard(fn: str) -> None:
    """The issue's three members and the nested pattern (`deep`, the third
    tail): the caller's postcondition rests on the callee's, whose guard
    asks one level of the tail, which the binder of the tail now reads off
    its type.  Refused at main (`E500`, with `Link(1, Link(0, End))`)."""
    assert _ensures(CHAIN)[fn] == "verified"


def test_the_chain_runs() -> None:
    assert pipeline.run(CHAIN, "go", [4], file=FILE).value == 4


@pytest.mark.parametrize("fn", ["all_pos", "second_pos"])
def test_repro_1930_a_destructured_tail_meets_the_callees_guard(
        fn: str) -> None:
    """The tail bound by a destructuring `let` reads its level as an arm's
    binder does.  Refused at main (`E500`)."""
    assert _ensures(DESTRUCTURE)[fn] == "verified"
    assert pipeline.run(DESTRUCTURE, "go", [3], file=FILE).value == 1


@pytest.mark.parametrize("fn", ["a_second", "all_a"])
def test_repro_1930_a_mutually_recursive_tail_meets_the_callees_guard(
        fn: str) -> None:
    """`A`'s own position two levels down is read where its binder binds
    it.  Refused at main (`E500`)."""
    assert _ensures(MUTUAL)[fn] == "verified"
    assert pipeline.run(MUTUAL, "go", [3], file=FILE).value == 1


#: False postconditions over a recursive value: off by one, the wrong sign,
#: a bound the type does not give, the wrong instantiation, the wrong link.
FALSE_POSTCONDITIONS = """\
type Pos = { @Int | @Int.0 > 0 };

type Small = { @Int | @Int.0 < 10 };

private data Chain { End, Link(Pos, Chain) }

private data Gen<T> { GEnd, GLink(T, Gen<T>) }

private fn off_by_one(@Chain -> @Int)
  requires(true)
  ensures(@Int.result > 0)
  decreases(@Chain.0)
  effects(pure)
{
  match @Chain.0 {
    End -> 0,
    Link(@Pos, @Chain) -> 1 + off_by_one(@Chain.0)
  }
}

private fn wrong_sign(@Chain -> @Bool)
  requires(true)
  ensures(@Bool.result)
  effects(pure)
{
  match @Chain.0 {
    End -> true,
    Link(@Pos, @Chain) -> match @Chain.0 {
      End -> true,
      Link(@Pos, @Chain) -> @Pos.0 < 0
    }
  }
}

private fn too_strong(@Chain -> @Bool)
  requires(true)
  ensures(@Bool.result)
  effects(pure)
{
  match @Chain.0 {
    Link(@Pos, Link(@Pos, Link(@Pos, @Chain))) -> @Pos.0 > 1,
    _ -> true
  }
}

private fn wrong_type(@Gen<Int> -> @Bool)
  requires(true)
  ensures(@Bool.result)
  effects(pure)
{
  match @Gen<Int>.0 {
    GEnd -> true,
    GLink(@Int, @Gen<Int>) -> match @Gen<Int>.0 {
      GEnd -> true,
      GLink(@Int, @Gen<Int>) -> @Int.0 < 10
    }
  }
}

private fn wrong_link(@Gen<Small> -> @Bool)
  requires(true)
  ensures(@Bool.result)
  effects(pure)
{
  match @Gen<Small>.0 {
    GEnd -> true,
    GLink(@Int, @Gen<Small>) -> match @Gen<Small>.0 {
      GEnd -> true,
      GLink(@Int, @Gen<Small>) -> @Int.0 < 5
    }
  }
}
"""


@pytest.mark.parametrize("fn", [
    "off_by_one", "wrong_sign", "too_strong", "wrong_type", "wrong_link"])
def test_a_false_postcondition_over_a_recursive_value_stays_refused(
        fn: str) -> None:
    """What the rule forbids: a postcondition the type does not give is
    refuted (`E500`), however deep the binder that reads the level."""
    assert _ensures(FALSE_POSTCONDITIONS)[fn] == "violated"


#: A list `apply_fn` produced, narrowed at a `let` with no check below its
#: head (`E506`): its readers in `go` rest on that narrowing.
DISCLOSED = """\
type Small = { @Int | @Int.0 < 10 };

private data Gen<T> { GEnd, GLink(T, Gen<T>) }

type MkL = fn(Int -> Gen<Int>) effects(pure);

private fn first_small(@Gen<Small> -> @Int)
  requires(true)
  ensures(@Int.result < 10)
  effects(pure)
{
  match @Gen<Small>.0 {
    GEnd -> 0,
    GLink(@Int, @Gen<Small>) -> @Int.0
  }
}

private fn go(@MkL, @Int -> @Int)
  requires(true)
  ensures(@Int.result < 10)
  effects(pure)
{
  let @Gen<Small> = apply_fn(@MkL.0, @Int.0);
  match @Gen<Small>.0 {
    GLink(@Int, @Gen<Small>) -> match @Gen<Small>.0 {
      GLink(@Int, @Gen<Small>) -> @Int.0,
      GEnd -> 0
    },
    GEnd -> 0
  }
}

private fn go_call(@MkL, @Int -> @Int)
  requires(true)
  ensures(@Int.result < 10)
  effects(pure)
{
  let @Gen<Small> = apply_fn(@MkL.0, @Int.0);
  match @Gen<Small>.0 {
    GLink(@Int, @Gen<Small>) -> first_small(@Gen<Small>.0),
    GEnd -> 0
  }
}

public fn main(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  go(fn(@Int -> @Gen<Int>) effects(pure) { GLink(1, GLink(@Int.0, GEnd)) },
    @Int.0)
}

public fn main_call(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  go_call(
    fn(@Int -> @Gen<Int>) effects(pure) { GLink(1, GLink(@Int.0, GEnd)) },
    @Int.0)
}
"""


@pytest.mark.parametrize(("fn", "entry"), [
    ("go", "main"), ("go_call", "main_call")])
def test_a_disclosed_narrowing_licenses_no_reading(fn: str, entry: str) -> None:
    """A narrowing no check reads below the head (`E506`) establishes
    nothing for the readers after it: the binder's reading is an arm's
    fact behind the one gate, so a postcondition over the second link is
    Tier 3 (`E534`), never Tier 1, and the run at 50 stops.  With the gate
    bypassed (`_established_facts` returning every fact), `go`'s
    postcondition is `verified` through the reading."""
    ensures = _ensures(DISCLOSED)
    assert ensures[fn] == "tier3", ensures
    assert pipeline.run(DISCLOSED, entry, [50], file=FILE).trap is not None
    assert pipeline.run(DISCLOSED, entry, [5], file=FILE).value == 5


# ---------------------------------------------------------------------------
# Earning: a value built by constructors meets the type where each level
# written meets it.
# ---------------------------------------------------------------------------

EARN_HEAD = """\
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

#: The find: a valid construction bound at `Chain<Int>` and returned at
#: `Chain<Small>`.
RETURNED = EARN_HEAD + """
private fn mk(@Int -> @Chain<Small>)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Chain<Int> = Link(1, Link(5, End));
  @Chain<Int>.0
}

public fn go(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  second(mk(@Int.0))
}
"""


def _bound(elements: list[str]) -> str:
    value = "End"
    for e in reversed(elements):
        value = f"Link({e}, {value})"
    return EARN_HEAD + f"""
public fn go(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{{
  let @Chain<Int> = {value};
  let @Chain<Small> = @Chain<Int>.0;
  second(@Chain<Small>.0)
}}
"""


def _refine_binds(source: str, fn: str) -> list[tuple[str, str]]:
    verified = pipeline.verify(source, file=FILE, reconcile=True)
    assert verified.ran, verified.diagnostics
    codes = {d.error_code for d in verified.diagnostics}
    assert not codes & {"E541", "W004"}, codes
    return sorted((o.status, o.error_code or "") for o in verified.obligations
                  if o.kind == "refine_bind" and o.fn_name == fn)


def test_repro_1930_a_valid_construction_returned_earns_its_type() -> None:
    """The find: `mk`'s return is proved (refused, `E505`, at main), its
    first link and its tail each by its own row, and the run returns the
    second link."""
    assert _refine_binds(RETURNED, "mk") == [("verified", "")] * 2
    assert pipeline.run(RETURNED, "go", [50], file=FILE).value == 5


def test_repro_1930_a_valid_construction_bound_earns_its_type() -> None:
    """The same value bound by a `let` at `Chain<Small>`: both rows, the
    first link and the tail, proved (the tail disclosed, `E506`, at
    main)."""
    source = _bound(["1", "5", "7"])
    assert _refine_binds(source, "go") == [("verified", ""), ("verified", "")]
    assert pipeline.run(source, "go", [0], file=FILE).value == 5


@pytest.mark.parametrize("depth", [1, 2, 3])
def test_an_offending_construction_earns_nothing(depth: int) -> None:
    """What the rule forbids: an element out of `Small` at depth 1, 2 or 3
    (past the one level `_RECURSIVE_UNFOLDING` adds) leaves a row at the
    `let` refused or disclosed, never all proved; the links above it are
    earned no further than they hold."""
    elements = ["1", "5", "7"]
    elements[depth - 1] = "50"
    rows = _refine_binds(_bound(elements), "go")
    assert any(s != "verified" for s, _ in rows), rows


@pytest.mark.parametrize("depth", [1, 2, 3])
def test_an_unknown_element_earns_nothing(depth: int) -> None:
    """An element the solver does not know (the argument) at depth 1, 2 or
    3 concludes nothing at its level, so the tail above it keeps the
    outcome it has at main, and the run at 50 stops where `second` reads
    the element (depth 2)."""
    elements = ["1", "5", "7"]
    elements[depth - 1] = "@Int.0"
    source = _bound(elements)
    rows = _refine_binds(source, "go")
    assert any(s != "verified" for s, _ in rows), rows
    ran = pipeline.run(source, "go", [50], file=FILE)
    assert (ran.trap is not None) == (depth == 2), ran.value
