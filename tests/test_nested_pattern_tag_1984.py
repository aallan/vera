"""A nested constructor pattern reads its inner tag only where the outer
constructor matched (#1984).

A match arm `Add(_, Num(@Int))` tests the outer tag and the inner tag joined
with `i32.and`, which evaluates both sides, so a scrutinee of another
constructor (`Num(-1)`) has its payload word dereferenced as a pointer and
the run traps `out_of_bounds`.  No eager GC is needed: the payload is a
plain integer here.  `ch04_match_nested`'s fuller run hit the same defect
under `VERA_EAGER_GC=1`, where `Nil`'s unwritten word held a stale pointer.

The workarounds `KNOWN_ISSUES.md` and `SKILL.md` give are pinned beside the
reproduction: an arm for the constructor without the nested field ahead of
the nested one, or a second `match` on the inner value.
"""

from __future__ import annotations

import pytest

from tests import pipeline

_DATA = """\
private data Expr {
  Num(Int),
  Add(Expr, Expr)
}

"""

_MAIN = """
public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  IO.print("small \\(right_literal(Num(7)))\\n");
  IO.print("add \\(right_literal(Add(Num(1), Num(2))))\\n");
  IO.print("large \\(right_literal(Num(100000)))\\n");
  IO.print("negative \\(right_literal(Num(0 - 1)))\\n")
}
"""

_HEAD = """\
private fn right_literal(@Expr -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @Expr.0 {
"""

#: The reduction #1984 names: the nested arm first.
_NESTED_FIRST = _DATA + _HEAD + """\
    Add(_, Num(@Int)) -> @Int.0,
    _ -> 0
  }
}
""" + _MAIN

#: Workaround: the constructor without the nested field gets its arm first.
_PLAIN_ARM_FIRST = _DATA + _HEAD + """\
    Num(@Int) -> 0,
    Add(_, Num(@Int)) -> @Int.0,
    _ -> 0
  }
}
""" + _MAIN

#: Workaround: match the outer constructor, then the inner in a second match.
_TWO_MATCHES = _DATA + _HEAD + """\
    Add(_, @Expr) -> match @Expr.0 {
      Num(@Int) -> @Int.0,
      _ -> 0
    },
    _ -> 0
  }
}
""" + _MAIN

_EXPECTED = "small 0\nadd 2\nlarge 0\nnegative 0\n"


def _assert_runs_clean(source: str) -> None:
    assert pipeline.verify(source).ok
    ran = pipeline.run(source)
    assert ran.trap is None, (
        f"trapped {ran.trap.kind} after printing {ran.stdout!r}")
    assert ran.returncode == 0
    assert ran.stdout == _EXPECTED


@pytest.mark.xfail(
    strict=True, raises=AssertionError,
    reason="#1984: the inner tag of `Add(_, Num(@Int))` is read from a `Num` "
           "scrutinee's payload, and the run traps out_of_bounds")
def test_repro_1984_a_nested_arm_reads_no_tag_of_another_constructor() -> None:
    _assert_runs_clean(_NESTED_FIRST)


def test_repro_1984_today_the_nested_arm_traps_out_of_bounds() -> None:
    """The reason the xfail above names, held: the first three prints run and
    the fourth traps `out_of_bounds`.  When #1984 is fixed this fails beside
    the xfail's unexpected pass, and both go."""
    ran = pipeline.run(_NESTED_FIRST)
    assert ran.trap is not None and ran.trap.kind == "out_of_bounds", ran.trap
    assert ran.stdout == "small 0\nadd 2\nlarge 0\n"


def test_the_plain_arm_first_workaround_runs() -> None:
    _assert_runs_clean(_PLAIN_ARM_FIRST)


def test_the_two_matches_workaround_runs() -> None:
    _assert_runs_clean(_TWO_MATCHES)
