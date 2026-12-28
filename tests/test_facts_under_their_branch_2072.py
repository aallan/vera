"""Class instrument for #2072's first half: a fact is read only on the path
that learned it.

What the verifier learns below a branch is held under the path conditions its
solver context has (`SmtContext._guard_fact`).  A branch those conditions did
not record gave its facts to the code beside it and after it, and a false row
was proved.  Three routes left one out: the `decreases` walk kept its
conditions in a record of its own; an arm whose condition has no term, or only
an inexact one, recorded nothing, or too little; and the reading of a join's
leaves recorded no branch at all.  `SmtContext.branch` is now the one way into
a branch.

The class: every pairing of a branch that learns a fact with a reader on
another path.  The matrix crosses

- the branch (`SHAPES`): each branch of an `if`, each arm of a `match` whose
  condition is exact, has no term, is inexact, or is over a type the solver
  has no sort for, and the right operand of `&&`, `||` and `==>`;
- how the fact is learned (`LEARNERS`): a callee's `ensures`, its return
  type, an `assert`, and an array read;
- what reads it (`READERS`): the termination proof (`decreases`), the
  measure's own operations where a tail call evaluates it (`div_zero`), an
  `assert`, and a narrowing `let`.

Each cell stands on the path that learned the fact, where its row is
``verified``, so withholding every fact fails here too, and on another path,
the sibling branch or the code after the join, where it never is.

A second matrix asks the opposite question: that no refutation rests on a
branch's not having been entered, where nothing states when it is.  It
crosses how deep such matches nest, how many of them the goal needs, how the
pattern goes unread, how a leaf teaches, and which leaf, if any, does not
teach.  What each program does when it runs decides the expected verdict.
"""

from __future__ import annotations

from dataclasses import dataclass

import pytest

import z3

from tests import pipeline
from vera.smt import SmtContext

pytestmark = pytest.mark.matrix(decides=["vera/smt.py", "vera/verifier.py"])

FILE = "cell.vera"


# =====================================================================
# The reported program, and the readers beside it
# =====================================================================

_CHK = """\
private fn chk(@Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.0 && @Int.result >= 0)
  effects(<Exn<Int>>)
{
  if @Int.0 < 0 then { throw(0) } else { @Int.0 }
}

"""

_REPORTED = _CHK + """\
public fn f(@Bool, @Int, @Nat -> @Int)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(<Exn<Int>>)
{
  if @Bool.0 then {
    let @Int = chk(@Int.0);
    1
  } else {
    if @Nat.0 == 0 then {
      0
    } else {
      1 + f(@Bool.0, @Int.0, if @Int.0 >= 0 then { @Nat.0 - 1 } else { @Nat.0 })
    }
  }
}
"""


def _statuses(source: str, kind: str, fn: str = "f") -> list[str]:
    verified = pipeline.verify(source, file=FILE)
    assert verified.checked.ok, [
        d.format() for d in verified.checked.diagnostics]
    return [o.status for o in verified.obligations
            if o.fn_name == fn and o.kind == kind]


def test_repro_a_decrease_is_not_proved_from_the_other_branch() -> None:
    """`f(false, -5, 3)` calls itself on the same arguments until the stack
    is gone, and its measure was proved to decrease from `chk`'s promise in
    the branch that run does not take."""
    assert _statuses(_REPORTED, "decreases") == ["tier3_unguarded"]
    ran = pipeline.run(_REPORTED, "f", [0, -5, 3], file=FILE)
    assert ran.trap is not None
    assert pipeline.run(_REPORTED, "f", [0, 5, 3], file=FILE).value == 3


#: The branches learn facts no one path holds together.
_TWO_PROMISES = """\
private fn low(@Int -> @Int)
  requires(true)
  ensures(@Int.0 <= 7)
  effects(pure)
{
  0
}

private fn high(@Int -> @Int)
  requires(true)
  ensures(@Int.0 >= 8)
  effects(pure)
{
  0
}

public fn f(@Bool, @Int, @Nat -> @Int)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(<Diverge>)
{
  if @Nat.0 == 0 then {
    0
  } else {
    if @Bool.0 then {
      let @Int = low(@Int.0);
      f(false, @Int.1, @Nat.0 - 1)
    } else {
      let @Int = high(@Int.0);
      f(<bool>, @Int.1, <measure>)
    }
  }
}
"""


def test_repro_two_branches_facts_do_not_meet_in_a_later_query() -> None:
    """Assumed bare, the two promises contradict each other, and every
    decrease follows from a contradiction."""
    source = _TWO_PROMISES.replace("<bool>", "@Bool.0").replace(
        "<measure>", "@Nat.0")
    assert "verified" not in _statuses(source, "decreases")


def test_repro_two_branches_facts_do_not_contradict_the_premises() -> None:
    """The premise screen reads the whole context, so facts of two branches
    held bare demoted a function whose every run is sound (E539)."""
    source = _TWO_PROMISES.replace("<bool>", "true").replace(
        "<measure>", "@Nat.0 - 1")
    verified = pipeline.verify(source, file=FILE)
    codes = {d.error_code for d in verified.diagnostics}
    assert "E539" not in codes, codes
    assert _statuses(source, "decreases") == ["verified"]


# A clause and a closure body are read with none of the conditions around
# them: a closure can be applied in another activation than the one that
# built it.
@pytest.mark.parametrize("apart", [
    "handle[Exn<Int>] { throw(@Int) -> { f(0) } } in { throw(1) }",
    "apply_fn(fn(@Int -> @Int) effects(<Diverge>) { f(0) }, 1)",
], ids=["clause", "closure"])
def test_repro_a_call_set_apart_is_not_proved_from_around_it(
        apart: str) -> None:
    source = """\
public fn f(@Nat -> @Int)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(<Diverge>)
{
  if @Nat.0 > 0 then { <apart> } else { 0 }
}
""".replace("<apart>", apart)
    assert "verified" not in _statuses(source, "decreases")


def test_repro_the_walk_visits_a_call_set_apart() -> None:
    """The other call decreases, so the row is proved unless the walk
    visits the one set apart, which passes its own value on."""
    source = """\
public fn f(@Nat -> @Int)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(<Diverge>)
{
  if @Nat.0 > 0 then { f(@Nat.0 - 1) } else { <apart> }
}
"""
    for apart in (
            "handle[Exn<Int>] { throw(@Int) -> { <call> } } in { throw(1) }",
            "handle[Exn<Int>] { throw(@Int) -> { 0 } } in { <call> }",
            "apply_fn(fn(@Int -> @Int) effects(<Diverge>) { <call> }, 1)"):
        visited = [
            _statuses(source.replace("<apart>", apart)
                      .replace("<call>", call), "decreases")
            for call in ("0", "f(@Nat.0)")]
        assert visited == [["verified"], ["tier3"]], apart


# =====================================================================
# A condition with no term, or an inexact one, and a join's leaves
# =====================================================================

_NO_TERM_ARM = """\
private fn chk(@Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.0 && @Int.result <= 7)
  effects(<Exn<Int>>)
{
  if @Int.0 > 7 then { throw(0) } else { @Int.0 }
}

public fn f(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(<IO, Exn<Int>>)
{
  match IO.read_bytes("/nonexistent-2072") {
    Ok(@Array<Byte>) -> {
      let @Int = chk(@Int.0);
      0
    },
    Err(@String) -> {
      assert(@Int.0 <= 7);
      1
    }
  }
}
"""

_INEXACT_ARM = """\
private fn chk(@Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.0 && @Int.result <= 7)
  effects(<Exn<Int>>)
{
  if @Int.0 > 7 then { throw(0) } else { @Int.0 }
}

public fn f(@Int, @String -> @Int)
  requires(true)
  ensures(true)
  effects(<Exn<Int>>)
{
  let @Int = match Some(@String.0) {
    Some("a") -> 0,
    _ -> chk(@Int.0)
  };
  assert(@Int.1 <= 7);
  1
}

public fn main(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(<Exn<Int>>)
{
  f(9, "a")
}
"""

_NO_TERM_INLINE = """\
public fn f(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(<IO, Exn<Int>>)
{
  match IO.read_bytes("/nonexistent-2072") {
    Ok(@Array<Byte>) -> {
      let @Int = if @Int.0 > 7 then { throw(0) } else { @Int.0 };
      0
    },
    Err(@String) -> {
      assert(@Int.0 <= 7);
      1
    }
  }
}
"""

_INEXACT_INLINE = """\
public fn f(@Int, @String -> @Int)
  requires(true)
  ensures(true)
  effects(<Exn<Int>>)
{
  let @Int = match Some(@String.0) {
    Some("a") -> 0,
    _ -> if @Int.0 > 7 then { throw(0) } else { @Int.0 }
  };
  assert(@Int.1 <= 7);
  1
}

public fn main(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(<Exn<Int>>)
{
  f(9, "a")
}
"""

_LEAF_FACTS = """\
type Small = { @Int | @Int.0 <= 5 };

type Box = { @Option<Small> | true };

type Seven = { @Int | @Int.0 <= 7 };

private fn mk(@Int -> @Option<Small>)
  requires(true)
  ensures(match @Option<Small>.result { None -> @Int.0 <= 7, Some(@Small) -> @Int.0 <= 7 })
  effects(<Exn<Int>>)
{
  if @Int.0 > 7 then { throw(0) } else { None }
}

private fn use(@Box -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  0
}

public fn f(@Bool, @Int -> @Int)
  requires(true)
  ensures(true)
  effects(<Exn<Int>>)
{
  let @Int = use(if @Bool.0 then { mk(@Int.0) } else { Some(1) });
  let @Seven = @Int.1;
  0
}
"""

_BOTH_NO_TERM = """\
type Seven = { @Int | @Int.0 <= 7 };

private fn chk(@Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.0 && @Int.result <= 7)
  effects(<Exn<Int>>)
{
  if @Int.0 > 7 then { throw(0) } else { @Int.0 }
}

public fn f(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(<IO, Exn<Int>>)
{
  let @Bool = match IO.read_bytes("/nonexistent-2072") {
    Ok(@Array<Byte>) -> {
      let @Int = chk(@Int.0);
      true
    },
    Err(@String) -> {
      let @Int = chk(@Int.0);
      false
    }
  };
  let @Seven = @Int.0;
  100 / (8 - @Int.0)
}
"""

_BOTH_INEXACT = """\
type Seven = { @Int | @Int.0 <= 7 };

private fn chk(@Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.0 && @Int.result <= 7)
  effects(<Exn<Int>>)
{
  if @Int.0 > 7 then { throw(0) } else { @Int.0 }
}

public fn f(@Int, @String -> @Int)
  requires(true)
  ensures(true)
  effects(<Exn<Int>>)
{
  let @Bool = match Some(@String.0) {
    Some("a") -> {
      let @Int = chk(@Int.0);
      true
    },
    _ -> {
      let @Int = chk(@Int.0);
      false
    }
  };
  let @Seven = @Int.0;
  100 / (8 - @Int.0)
}
"""


def test_repro_an_arm_with_no_term_keeps_its_facts() -> None:
    """The host's answer has no term, so the arm that calls `chk` had no
    condition, and `chk`'s promise proved the other arm's `assert`."""
    assert _statuses(_NO_TERM_ARM, "assert") == ["tier3"]
    assert pipeline.run(_NO_TERM_ARM, "f", [9], file=FILE).trap is not None


def test_repro_an_arm_after_an_inexact_one_keeps_its_facts() -> None:
    """`Some("a")` is not read to the string, so nothing said when the arm
    after it runs."""
    assert _statuses(_INEXACT_ARM, "assert") == ["tier3"]
    assert pipeline.run(_INEXACT_ARM, "main", [], file=FILE).trap is not None


_NO_SORT_ARM = """\
private data Held {
  Held(Map<Int, Int>),
  Empty
}

private fn chk(@Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.0 && @Int.result <= 7)
  effects(<Exn<Int>>)
{
  if @Int.0 > 7 then { throw(0) } else { @Int.0 }
}

private fn pick(@Held, @Int -> @Int)
  requires(true)
  ensures(true)
  effects(<Exn<Int>>)
{
  match @Held.0 {
    Held(@Map<Int, Int>) -> {
      let @Int = chk(@Int.0);
      0
    },
    Empty -> {
      assert(@Int.0 <= 7);
      1
    }
  }
}

public fn f(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(<Exn<Int>>)
{
  pick(Empty, @Int.0)
}
"""


def test_repro_an_arm_over_a_type_with_no_sort_keeps_its_facts() -> None:
    """A `Map` field leaves `Held` with no sort, so no arm's pattern can be
    bound to the parameter's term."""
    assert _statuses(_NO_SORT_ARM, "assert", "pick") == ["tier3"]
    assert pipeline.run(_NO_SORT_ARM, "f", [9], file=FILE).trap is not None


def test_repro_an_inline_throw_in_an_arm_with_no_term() -> None:
    assert _statuses(_NO_TERM_INLINE, "assert") == ["tier3"]
    assert pipeline.run(_NO_TERM_INLINE, "f", [9], file=FILE).trap is not None


def test_repro_an_inline_throw_after_an_inexact_arm() -> None:
    assert _statuses(_INEXACT_INLINE, "assert") == ["tier3"]
    assert pipeline.run(
        _INEXACT_INLINE, "main", [], file=FILE).trap is not None


def _row_of(source: str, kind: str, text: str,
            budget_s: float | None = None,
            timeout_ms: int | None = None) -> str:
    """The status of `f`'s one *kind* row over *text*, each query within
    *timeout_ms* where one is given."""
    verified = pipeline.verify(
        source, file=FILE, budget_s=budget_s, timeout_ms=timeout_ms)
    assert verified.checked.ok, [
        d.format() for d in verified.checked.diagnostics]
    [status] = [o.status for o in verified.obligations
                if o.fn_name == "f" and o.kind == kind
                and o.expr_text == text]
    return status


def test_repro_a_joins_leaf_keeps_its_facts() -> None:
    """Whether each leaf of a join is a construction was asked of its term,
    translated with no branch held, so `mk`'s promise was read after the
    `if`."""
    assert _row_of(_LEAF_FACTS, "refine_bind", "@Int.1") == "violated"
    assert pipeline.run(
        _LEAF_FACTS, "f", [0, 9], file=FILE).trap is not None


@pytest.mark.parametrize("join", [
    "if @Bool.0 then { mk(@Int.0) } else { Some(1) }",
    "if @Bool.0 then { Some(1) } else { mk(@Int.0) }",
    "match @Bool.0 { true -> mk(@Int.0), false -> Some(1) }",
    "{ let @Option<Small> = if @Bool.0 then { mk(@Int.0) } "
    "else { Some(1) }; @Option<Small>.0 }",
], ids=["then", "else", "match", "block"])
def test_a_joins_leaf_proves_nothing_after_it(join: str) -> None:
    source = _LEAF_FACTS.replace(
        "if @Bool.0 then { mk(@Int.0) } else { Some(1) }", join)
    assert _row_of(source, "refine_bind", "@Int.1") != "verified"


_RETURNED_BY_A_LET = """\
type Low = { @Int | @Int.0 <= 5 };

type Pos = { @Int | @Int.0 > 0 };

private fn mk(@Bool, @Int -> @<held><Pos<rest>>)
  requires(@Int.0 <= 5)
  ensures(true)
  effects(pure)
{
  <body>
}

public fn f(@Int -> @Int)
  requires(@Int.0 <= 5)
  ensures(true)
  effects(pure)
{
  match mk(true, @Int.0) {
    <pattern> -> @Pos.0,
    _ -> 1
  }
}
"""

_LET_LOW = "{ let @Option<Low> = Some(@Int.0); @Option<Low>.0 }"


@pytest.mark.parametrize("body,tuple_", [
    ("let @Tuple<Low, Int> = Tuple(@Int.0, 5); @Tuple<Low, Int>.0", True),
    ("let @Option<Low> = Some(@Int.0); @Option<Low>.0", False),
    (f"if @Bool.0 then {_LET_LOW} else {{ None }}", False),
    (f"if @Bool.0 then {_LET_LOW} else {_LET_LOW}", False),
    (f"if @Bool.0 then {_LET_LOW} else {{ Some(1) }}", False),
], ids=["tuple", "option", "then", "both", "beside_a_construction"])
def test_a_lets_construction_is_no_construction_of_the_return(
        body: str, tuple_: bool) -> None:
    """The `let`'s field was a row against `Low`.  A leaf bound to it is not
    built where it is returned, so the row against `Pos` is asked: read with
    the block's own slots and taken for a construction, it was proved from
    `Low`'s."""
    source = (_RETURNED_BY_A_LET.replace("<body>", body)
              .replace("<held>", "Tuple" if tuple_ else "Option")
              .replace("<rest>", ", Int" if tuple_ else "")
              .replace("<pattern>",
                       "Tuple(@Pos, @Int)" if tuple_ else "Some(@Pos)"))
    assert "violated" in _statuses(source, "refine_bind", "mk")
    assert pipeline.run(source, "f", [-3], file=FILE).trap is not None


@pytest.mark.parametrize("source", [_BOTH_NO_TERM, _BOTH_INEXACT],
                         ids=["no_term", "inexact"])
def test_repro_arms_that_agree_are_not_a_refutation(source: str) -> None:
    """Every arm teaches the fact, so the program holds, and a solver free
    to say that neither arm ran must not refuse it."""
    assert _row_of(source, "refine_bind", "@Int.0") == "tier3"
    assert not [d for d in pipeline.verify(source, file=FILE).diagnostics
                if d.severity == "error"]


# =====================================================================
# No refutation rests on a branch's not having been entered
# =====================================================================

_UNREAD = """\
type Low = { @Int | @Int.0 <= 7 };
type Two = { @Int | @Int.0 <= 7 && @Int.0 >= 0 };
type Got = { @Int | true };

private data Held {
  Held(Map<Int, Int>),
  Empty
}

private fn mk(@Bool -> @Held)
  requires(true)
  ensures(true)
  effects(pure)
{
  if @Bool.0 then { Held(map_new()) } else { Empty }
}

private fn hi(@Int -> @Int)
  requires(true)
  ensures(@Int.0 <= 7)
  effects(<Exn<Int>>)
{
  if @Int.0 <= 7 then { 0 } else { throw(1) }
}

private fn lo(@Int -> @Int)
  requires(true)
  ensures(@Int.0 >= 0)
  effects(<Exn<Int>>)
{
  if @Int.0 >= 0 then { 0 } else { throw(1) }
}

public fn f(@Bool, @Bool, @Bool, @Int -> @Int)
  requires(true)
  ensures(true)
  effects(<Exn<Int>>)
{
  <lets>
  let @<goal> = @Int.0;
  @<goal>.0
}
"""

#: Each kind of `match` with two arms, neither with a condition that says
#: when it runs: a type with no sort, and a string pattern below a
#: constructor.  `true` takes the first arm.
_UNREAD_MATCHES = {
    "no_sort": "match mk(<flag>) "
               "{ Held(@Map<Int, Int>) -> <first>, Empty -> <last> }",
    "literal": 'match Some(if <flag> then { "a" } else { "b" }) '
               '{ Some("a") -> <first>, _ -> <last> }',
}


def _nested(kind: str, leaves: list[str]) -> str:
    """Matches of *kind* nested to hold *leaves* in order: the outermost
    on `@Bool.0`, each below it on the next."""
    def at(level: int, held: list[str]) -> str:
        if len(held) == 1:
            return held[0]
        half = len(held) // 2
        return (_UNREAD_MATCHES[kind].replace("<flag>", f"@Bool.{level}")
                .replace("<first>", at(level + 1, held[:half]))
                .replace("<last>", at(level + 1, held[half:])))
    return at(0, leaves)


#: A leaf that teaches, by the call it makes: as the arm's value, or in a
#: statement of a block.
_TAUGHT = {
    "value": "<call>(@Int.0)",
    "statement": "{ let @Got = <call>(@Int.0); 0 }",
}


def _unread(kind: str, taught: str, matches: list[list[bool]]) -> str:
    """`f` with a `match` for each of *matches*, the first teaching that
    `@Int.0` is at most 7 and the second that it is at least 0, in the
    leaves marked, and a goal that needs them all."""
    lets = [
        "let @Got = " + _nested(kind, [
            _TAUGHT[taught].replace("<call>", call) if teaches else "0"
            for teaches in leaves]) + ";"
        for call, leaves in zip(("hi", "lo"), matches)]
    return (_UNREAD.replace("<lets>", "\n  ".join(lets))
            .replace("<goal>", "Two" if len(matches) == 2 else "Low"))


def _runs(source: str, *args: int) -> bool:
    return pipeline.run(source, "f", list(args), file=FILE).trap is None


def test_repro_a_match_nested_in_each_arm_is_not_a_refutation() -> None:
    """Every leaf teaches the fact, held under two conditions.  Asked with
    one of them true at a time, the solver kept the other false and the
    program was refused E505."""
    source = _unread("no_sort", "value", [[True] * 4])
    assert _row_of(source, "refine_bind", "@Int.0") == "tier3"
    assert _runs(source, 1, 1, 0, 3) and _runs(source, 0, 0, 0, 3)


def test_repro_two_matches_the_goal_needs_are_not_a_refutation() -> None:
    """Each `match` teaches a half of the goal in every arm.  With either
    entered, the solver refuted the goal by the other."""
    source = _unread("no_sort", "value", [[True] * 2, [True] * 2])
    assert _row_of(source, "refine_bind", "@Int.0") == "tier3"
    assert _runs(source, 0, 0, 1, 3) and _runs(source, 0, 0, 0, 3)


def test_repro_an_arm_nothing_says_is_not_taken_is_not_a_refutation() -> None:
    """The first arm of each `match` runs whatever `f` is given, and the
    solver is not told so.  One arm of each runs in the model that took the
    other, so that a `match` runs one of its arms is not enough."""
    source = _unread(
        "literal", "statement", [[True, False]] * 2).replace(
            "if @Bool.0 then { \"a\" } else { \"b\" }", '"a"')
    assert source.count('"a"') == 4
    assert _row_of(source, "refine_bind", "@Int.0") == "tier3"
    assert _runs(source, 0, 0, 0, 3)


def test_repro_a_value_with_no_term_beside_a_match_is_not_a_refutation(
) -> None:
    """Half of the goal is learned where a host's answer is true and half in
    each arm of a `match`.  Whether the refutation rests on the answer is
    asked with every arm entered: with one left out, the goal failed there
    whatever the answer."""
    source = _unread("no_sort", "value", [[True] * 2, [True] * 2])
    start = source.index("let @Got = match")
    source = (source[:start]
              + "let @Got = if Random.random_bool(()) then { hi(@Int.0) } "
              "else { 0 }" + source[source.index(";", start):])
    head, body = source.split("public fn f(")
    source = head + "public fn f(" + body.replace("<Exn", "<Random, Exn")
    assert _row_of(source, "refine_bind", "@Int.0") == "tier3"


#: A `Float64` remainder is first asked over an approximation, and its
#: definition is brought in by a search after the query (#1978).
_REMAINDER = """\
type Got = { @Int | true };
type Even = { @Float64 | @Float64.0 % 2.0 == 0.0 };

private data Held {
  Held(Map<Int, Int>),
  Empty
}

private fn mk(@Bool -> @Held)
  requires(true)
  ensures(true)
  effects(pure)
{
  if @Bool.0 then { Held(map_new()) } else { Empty }
}

private fn only_four(@Float64 -> @Int)
  requires(true)
  ensures(@Float64.0 == 4.0)
  effects(<Exn<Int>>)
{
  if @Float64.0 == 4.0 then { 0 } else { throw(1) }
}

public fn f(@Bool, @Bool, @Bool, @Float64 -> @Int)
  requires(<requires>)
  ensures(<ensures>)
  effects(<Exn<Int>>)
{
  let @Got = <match>;
  <goal>
}
"""

#: What asks for an even value after the `match`: the statement or the
#: `ensures`, and the row's kind and text.
_EVEN = "@Float64.0 % 2.0 == 0.0"
_REMAINDER_GOALS = {
    "ensures": (_EVEN, "0", "ensures", _EVEN),
    "assert": ("true", f"assert({_EVEN}); 0", "assert", f"assert({_EVEN})"),
    "bind": ("true", "let @Even = @Float64.0; 0", "refine_bind", "@Float64.0"),
}


def _remainder(
        kind: str, goal: str, leaves: list[bool], requires: str = "true",
) -> str:
    """`f` with a `match` whose marked *leaves* teach that `@Float64.0` is
    4.0, and a *goal* after it that the value is even."""
    ensures, statement, _, _ = _REMAINDER_GOALS[goal]
    match = _nested(kind, [
        "only_four(@Float64.0)" if teaches else "0" for teaches in leaves])
    return (_REMAINDER.replace("<requires>", requires)
            .replace("<ensures>", ensures).replace("<match>", match)
            .replace("<goal>", statement))


#: The budget of one verification in the remainder cells.  The `Float64`
#: remainder search asks the solver up to eight more times for each
#: refutation it tries (`refined_check`), each time within the query budget,
#: and the model the solver returns decides how many times that is (#2013).
#: On the Linux runner one verification of the cell at depth 2 that binds
#: after a `match` with no sort ran past the default 120 s.  The Windows
#: runner ran that whole cell in 44 s.
#:
#: Each query may take the whole of it, so this is the cells' one clock.  A
#: cell asserts what the premises prove, and under the default query budget
#: (10 s) the runner decided that instead: two checks that take 2 s on a
#: laptop ran past it on the Windows runner, the solver answered `unknown`,
#: and two rows the premises prove were Tier 3 (#2098).
_REMAINDER_BUDGET_S = 600


def _remainder_row(source: str, goal: str) -> str:
    _, _, kind, text = _REMAINDER_GOALS[goal]
    return _row_of(source, kind, text, budget_s=_REMAINDER_BUDGET_S,
                   timeout_ms=_REMAINDER_BUDGET_S * 1000)


def _remainder_runs(source: str, flag: bool, value: float) -> bool:
    return pipeline.run(
        source, "f", [int(flag)] * 3 + [value], file=FILE).trap is None


def test_repro_a_remainder_is_not_proved_by_a_branch_not_entered() -> None:
    """The first arm teaches nothing, and `f(5.0)` through it breaks the
    `ensures`.  With the second arm held entered, the remainder search left
    no refutation, and that was read as a proof."""
    source = _remainder("literal", "ensures", [False, True])
    assert not _remainder_runs(source, True, 5.0)
    assert _remainder_row(source, "ensures") == "tier3"


def test_repro_a_remainder_the_premises_prove_is_still_proved() -> None:
    """The same `match` before a remainder that holds whichever arm runs."""
    source = _remainder(
        "literal", "ensures", [False, True], requires="@Float64.0 == 4.0")
    assert _remainder_row(source, "ensures") == "verified"


@pytest.mark.parametrize("silent", ["none", "first", "last"])
@pytest.mark.parametrize("goal", list(_REMAINDER_GOALS))
@pytest.mark.parametrize("kind", list(_UNREAD_MATCHES))
@pytest.mark.parametrize("depth", [1, 2])
def test_a_remainder_rests_on_no_branch_nothing_states(
        depth: int, kind: str, goal: str, silent: str) -> None:
    """A remainder every leaf teaches is not refused, and one a leaf does
    not teach is not proved, since a run through that leaf breaks it; one
    the premises prove is proved with the same `match` before it."""
    leaves = [True] * 2 ** depth
    if silent != "none":
        leaves[0 if silent == "first" else -1] = False
    source = _remainder(kind, goal, leaves)
    status = _remainder_row(source, goal)
    if silent == "none":
        assert status == "tier3"
        assert _remainder_runs(source, True, 4.0)
    else:
        assert status in {"tier3", "violated"}
        assert not _remainder_runs(source, silent == "first", 5.0)
    assert _remainder_row(
        _remainder(kind, goal, leaves, requires="@Float64.0 == 4.0"),
        goal) == "verified"


_DISAGREE = _UNREAD.replace("""\
  <lets>
  let @<goal> = @Int.0;
  @<goal>.0
""", """\
  let @Got = match mk(@Bool.0) {
    Held(@Map<Int, Int>) -> { let @Got = hi(@Int.0); 0 },
    Empty -> { let @Got = over(@Int.0); 0 }
  };
  <goal>
""") + """\

private fn over(@Int -> @Int)
  requires(true)
  ensures(@Int.0 >= 8)
  effects(<Exn<Int>>)
{
  if @Int.0 >= 8 then { 0 } else { throw(1) }
}
"""


def test_repro_a_wrong_goal_after_arms_that_disagree_is_checked() -> None:
    """The two arms teach facts no one run learns, so no refutation has
    every arm entered.  Nothing is proved from that: each wrong goal is
    Tier 3, with the check the record claims behind it (E541 otherwise)."""
    for goal, kind in (
            ("let @Nat = 3; let @Nat = 4; let @Nat = @Nat.1 - @Nat.0; 0",
             "nat_sub"),
            ("assert(@Int.0 == 3); 0", "assert"),
            ("1 / @Int.0", "div_zero"),
            ("let @Low = @Int.0; 0", "refine_bind")):
        verified = pipeline.verify(
            _DISAGREE.replace("<goal>", goal), file=FILE, reconcile=True)
        assert verified.checked.ok, goal
        rows = [o for o in verified.obligations
                if o.fn_name == "f" and o.kind == kind]
        assert rows[-1].status == "tier3", goal
        assert verified.reconciled is not None
        assert not verified.reconciled.diagnostics, goal


def test_repro_a_row_with_no_check_behind_it_says_so() -> None:
    """Every leaf teaches that the array is empty.  The row is over its
    elements, which the compiled program does not check, so it is reported
    unguarded.  The fact is a withheld one, of a value the program narrows
    with nothing to check it: refuted without the fact, and not proved with
    it, the program was refused."""
    source = (_unread("no_sort", "value", [[True] * 4])
              .replace("@Int -> @Int)\n  requires(true)\n  ensures(@Int.0 <= 7)",
                       "@Array<Int> -> @Int)\n  requires(true)\n"
                       "  ensures(array_length(@Array<Int>.0) == 0)")
              .replace("if @Int.0 <= 7 then", "if array_length("
                       "@Array<Int>.0) == 0 then")
              .replace("fn f(@Bool, @Bool, @Bool, @Int -> @Int)",
                       "fn f(@Bool, @Bool, @Bool, @Array<Int> -> @Int)")
              .replace("hi(@Int.0)", "hi(@Array<Int>.0)")
              .replace("let @Low = @Int.0;\n  @Low.0",
                       "let @Array<Low> = @Array<Int>.0;\n  0"))
    verified = pipeline.verify(source, file=FILE, reconcile=True)
    assert verified.checked.ok
    [row] = [o for o in verified.obligations if o.fn_name == "f"
             and "[array element]" in o.expr_text]
    assert (row.status, row.error_code) == ("tier3_unguarded", "E506")
    assert verified.reconciled is not None
    assert not verified.reconciled.diagnostics


def test_repro_a_leaf_that_teaches_nothing_is_still_refused() -> None:
    """The arm the solver reads teaches nothing, alone and nested."""
    for leaves in ([True, False], [True, True, True, False]):
        source = _unread("no_sort", "value", [leaves])
        assert _row_of(source, "refine_bind", "@Int.0") == "violated"
        assert not _runs(source, 0, 0, 0, 9)


_UNRESOLVED = """\
type Got = { @Int | true };
type Flag = { @Bool | true };
type Two = { @Int | @Int.0 <= 7 && @Int.0 >= 0 };

private fn num(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  3
}

private fn hi(@Int -> @Int)
  requires(true)
  ensures(@Int.0 <= 7)
  effects(pure)
{
  0
}

private fn lo(@Int -> @Int)
  requires(true)
  ensures(@Int.0 >= 0)
  effects(pure)
{
  0
}

public fn f(@Array<Bool> -> @Nat)
  requires(true)
  ensures(true)
  effects(pure)
{
  array_length(array_map(@Array<Bool>.0, fn(@Bool -> @Int) effects(pure) {
    let @Int = num(());
    <learns>
    let @Two = @Int.0;
    0
  }))
}
"""

_HI = "{ let @Got = hi(@Int.0); 0 }"
_LO = "{ let @Got = lo(@Int.0); 0 }"
_BOTH = "{ let @Got = hi(@Int.0); let @Got = lo(@Int.0); 0 }"


@pytest.mark.parametrize("learns,status", [
    ("", "violated"),
    (f"let @Got = if @Bool.0 then {_HI} else {_LO};", "tier3"),
    (f"let @Got = if @Bool.0 then {_HI} else "
     f"{{ if @Bool.0 then {_LO} else {{ 0 }} }};", "tier3"),
    (f"let @Got = if @Bool.0 then {{ 0 }} else "
     f"{{ if @Bool.0 then {_LO} else {_HI} }};", "tier3"),
    (f"let @Got = if @Bool.0 then {_BOTH} else {_BOTH};", "verified"),
    (f"let @Flag = @Bool.0 && {_HI} == 0; "
     f"let @Flag = @Bool.0 || {_LO} == 0;", "tier3"),
    (f"let @Flag = @Bool.0 ==> {_BOTH} == 0;", "tier3"),
], ids=["nothing", "if", "else_if", "else_if_last", "both_sides",
        "and_or", "implies"])
def test_a_condition_with_no_term_enters_each_side(
        learns: str, status: str) -> None:
    """A closure's parameter has no term where its body is read.  The two
    sides of an `if` over it each have their own condition: with the second
    the negation of the first, no refutation could be asked with both
    entered, and what one of them teaches would be left out."""
    source = _UNRESOLVED.replace("<learns>", learns)
    assert _row_of(source, "refine_bind", "@Int.0") == status


def test_repro_a_branch_with_no_condition_still_holds_its_facts() -> None:
    """The one way into a branch, given no condition at all: what is learned
    is read inside, and outside is neither proved nor refuted."""
    smt = SmtContext()
    x = smt.declare_int("x")
    with smt.branch(None):
        smt.assume(smt._guard_fact(x <= 7))
        assert smt.check_valid(x <= 7, []).status == "verified"
        # No premise of the goal's, so a false goal is refuted as ever.
        assert smt.check_valid(x >= 0, []).status == "violated"
    assert smt.check_valid(x <= 7, []).status == "opaque"
    assert not smt._path_conditions
    # A stated condition is used as it is.
    with smt.branch(x > 3):
        assert smt.check_valid(x > 3, []).status == "verified"
        assert z3.eq(smt._path_conditions[-1], x > 3)


# =====================================================================
# The matrix
# =====================================================================

_PRELUDE = """\
type Got = { @Int | true };
type Flag = { @Bool | true };
type Div = { @Int | true };
type Low = { @Int | @Int.0 <= 7 };

private data Held {
  Held(Map<Int, Int>),
  Empty
}

private fn bnd(@Int -> @Int)
  requires(true)
  ensures(@Int.0 <= 7)
  effects(pure)
{
  0
}

private fn low(@Int -> @Low)
  requires(true)
  ensures(@Low.result == @Int.0)
  effects(pure)
{
  @Int.0
}

"""


@dataclass(frozen=True)
class Learner:
    """How a branch learns that `@Int.0` is below `top`."""

    #: Statements that learn it, and a `Bool` expression that learns it
    #: before it evaluates `<then>`.
    stmts: str
    expr: str
    top: str = "8"


LEARNERS = {
    "ensures": Learner("let @Got = bnd(@Int.0);", "(bnd(@Int.0) <= 99 && <then>)"),
    "return_type": Learner("let @Got = low(@Int.0);", "(low(@Int.0) <= 99 && <then>)"),
    "assert": Learner("assert(@Int.0 < 8);", "{ assert(@Int.0 < 8); <then> }"),
    # An element's fact, its index in range, is read by a query that holds
    # the element, which the assertion is there for.
    "array_read": Learner(
        "let @Flag = @Array<Bool>.0[@Int.0]; assert(@Flag.0 || !@Flag.0);",
        "((@Array<Bool>.0[@Int.0] || !@Array<Bool>.0[@Int.0]) && <then>)",
        "array_length(@Array<Bool>.0)"),
}

#: The ways into a `match` arm: an exact condition, one with no term (the
#: host's answer has no sort), an inexact one (a string pattern below a
#: constructor is not read), where the arm after it is as unsaid, and one
#: over a parameter whose type has no sort (a `Map` field), whose pattern
#: cannot be bound to its term.
_MATCHES = {
    "exact": "match @Bool.0 { true -> <first>, false -> <last> }",
    "no_term": 'match IO.read_bytes("no-such-file") '
               "{ Ok(@Array<Byte>) -> <first>, Err(@String) -> <last> }",
    "inexact": 'match Some("b") { Some("a") -> <first>, _ -> <last> }',
    "no_sort": "match @Held.0 { Held(@Map<Int, Int>) -> <first>, "
               "Empty -> <last> }",
}


def _join(template: str, learns: str, other: str) -> tuple[str, dict[str, str]]:
    """The programs of a join whose *learns* branch learns the fact: the
    reader in that branch, in the *other*, and after the join."""
    def fill(mine: str, theirs: str) -> str:
        return template.replace(learns, "{ <learn> " + mine + " }").replace(
            other, "{ " + theirs + " }")
    return fill("<call>", "0"), {
        "sibling": fill("0", "<call>"),
        "after": "let @Got = " + fill("0", "0") + "; <call>",
    }


_IF = "if @Bool.0 then <first> else <last>"

#: Each shape's programs: the reader where the fact was learned, and on each
#: other path.
SHAPES: dict[str, tuple[str, dict[str, str]]] = {
    "if_then": _join(_IF, "<first>", "<last>"),
    "if_else": _join(_IF, "<last>", "<first>"),
    **{f"match_first_{how}": _join(text, "<first>", "<last>")
       for how, text in _MATCHES.items()},
    **{f"match_last_{how}": _join(text, "<last>", "<first>")
       for how, text in _MATCHES.items()},
    **{name: (f"let @Flag = @Bool.0 {op} <expr>; 0",
              {"after": f"let @Flag = @Bool.0 {op} <expr>; <call>"})
       for name, op in (("and", "&&"), ("or", "||"), ("implies", "==>"))},
}

@dataclass(frozen=True)
class Reader:
    """What reads the fact: its expression, and its row's kind and text
    (None for the one row of its kind)."""

    call: str
    kind: str
    text: str | None = None


#: `tail` hands the measure a divisor that is zero where the fact fails.
READERS = {
    "decreases": Reader(
        "(1 + f(@Held.0, @Array<Bool>.0, @Bool.0, 0, @Int.0, "
        "if @Int.0 < <top> then { @Nat.0 - 1 } else { @Nat.0 }))",
        "decreases"),
    "tail": Reader(
        "f(@Held.0, @Array<Bool>.0, @Bool.0, @Int.0, @Int.0, @Nat.0 - 1)",
        "div_zero"),
    "assert": Reader(
        "{ assert(<top> > @Int.0); 0 }", "assert", "assert(<top> > @Int.0)"),
    "bind": Reader("{ let @Low = @Int.0; 0 }", "refine_bind", "@Int.0"),
}


def _cell(shape: str, learner: str, reader: str, where: str) -> str:
    how = LEARNERS[learner]
    tail = reader == "tail"
    measure = f"@Nat.0 / ({how.top} - @Div.0)" if tail else "@Nat.0"
    requires = f"@Div.0 < {how.top}" if tail else "true"
    own, others = SHAPES[shape]
    body = ((own if where == "own" else others[where])
            .replace("<learn>", how.stmts).replace("<expr>", how.expr)
            .replace("<then>", "<call> >= 0" if where == "own" else "true")
            .replace("<call>", READERS[reader].call)
            .replace("<top>", how.top))
    return _PRELUDE + f"""\
private fn f(@Held, @Array<Bool>, @Bool, @Div, @Int, @Nat -> @Int)
  requires({requires})
  ensures(true)
  decreases({measure})
  effects(<IO, Diverge>)
{{
  if @Nat.0 == 0 then {{
    0
  }} else {{
    {body}
  }}
}}
"""


def _row(shape: str, learner: str, reader: str, where: str) -> str:
    """The reader's row.  A tail call's and the entry's are one record, the
    worse of the two, and the entry's holds by the `requires`."""
    read = READERS[reader]
    source = _cell(shape, learner, reader, where)
    if read.text is not None:
        return _row_of(source, read.kind,
                       read.text.replace("<top>", LEARNERS[learner].top))
    [status] = _statuses(source, read.kind)
    return status


# =====================================================================
# A row's goal is translated at the point its query is made at
# =====================================================================

#: A predicate whose translation learns the fact it needs, and one of the
#: same shape that is false.
_LEARNED_LENGTH = ("array_length([@Int.0]) > 0", "array_length([@Int.0]) > 1")
_LEARNED_ENSURES = ("keep(@Int.0) == @Int.0", "keep(@Int.0) != @Int.0")
_STRING_LENGTH = ('string_length("ab") > 1', 'string_length("ab") > 2')

_AT_A_LET = """\
public fn f(@Tuple<Int, Int> -> @Int)
  requires(true) ensures(true) effects(pure)
{ let @Tuple<Small, Int> = @Tuple<Int, Int>.0; 1 }
"""
_AT_AN_ARGUMENT = """\
private fn take(@Tuple<Small, Int> -> @Int)
  requires(true) ensures(true) effects(pure)
{ 1 }

public fn f(@Tuple<Int, Int> -> @Int)
  requires(true) ensures(true) effects(pure)
{ take(@Tuple<Int, Int>.0) }
"""
_AT_A_RETURN = """\
public fn f(@Tuple<Int, Int> -> @Tuple<Small, Int>)
  requires(true) ensures(true) effects(pure)
{ @Tuple<Int, Int>.0 }
"""


def _component_rows(predicate: str, body: str) -> list[str]:
    """The statuses of `f`'s rows at `Small`, the refinement *predicate*."""
    verified = pipeline.verify(f"""\
type Small = {{ @Int | {predicate} }};

private fn keep(@Int -> @Int)
  requires(true) ensures(@Int.result == @Int.0) effects(pure)
{{ @Int.0 }}

{body}""", file=FILE)
    assert verified.checked.ok, [
        d.format() for d in verified.checked.diagnostics]
    return [o.status for o in verified.obligations
            if o.fn_name == "f" and o.kind == "refine_bind"]


def _decided(predicates: tuple[str, str], body: str) -> None:
    true, false = predicates
    assert _component_rows(true, body) == ["verified"]
    assert _component_rows(false, body) == ["violated"]


def test_repro_a_predicate_learns_a_literals_length_at_a_let() -> None:
    """The reported program: the length was learned past the query's point,
    and a valid program was refused (E505)."""
    _decided(_LEARNED_LENGTH, _AT_A_LET)


def test_repro_a_predicate_learns_a_literals_length_at_an_argument() -> None:
    _decided(_LEARNED_LENGTH, _AT_AN_ARGUMENT)


def test_repro_a_predicate_learns_a_literals_length_at_a_return() -> None:
    _decided(_LEARNED_LENGTH, _AT_A_RETURN)


def test_repro_a_predicate_learns_an_ensures_at_an_argument() -> None:
    _decided(_LEARNED_ENSURES, _AT_AN_ARGUMENT)


def test_repro_a_predicate_learns_an_ensures_at_a_return() -> None:
    _decided(_LEARNED_ENSURES, _AT_A_RETURN)


@pytest.mark.xfail(strict=True, reason=(
    "at a `let` the value is a narrowing not yet established, so what a "
    "callee promises of it is withheld as the row's own fact"))
def test_repro_a_predicate_learns_an_ensures_at_a_let() -> None:
    _decided(_LEARNED_ENSURES, _AT_A_LET)


def test_repro_a_false_ensures_predicate_at_a_let_is_refused() -> None:
    assert _component_rows(_LEARNED_ENSURES[1], _AT_A_LET) == ["violated"]


def test_repro_a_predicate_reads_a_string_literals_length() -> None:
    for body in (_AT_A_LET, _AT_AN_ARGUMENT, _AT_A_RETURN):
        _decided(_STRING_LENGTH, body)


def test_repro_a_predicate_that_learns_over_an_array_element() -> None:
    """An element has no term of its own, so a predicate that learns a fact
    is not stated over it (#1430): a run-time or disclosed row, never a
    refusal.  One that learns nothing is decided."""
    body = """\
public fn f(@Array<Int> -> @Int)
  requires(true) ensures(true) effects(pure)
{ let @Tuple<Array<Small>, Int> = Tuple(@Array<Int>.0, 1); 1 }
"""
    for predicates in (_LEARNED_LENGTH, _LEARNED_ENSURES):
        for predicate in predicates:
            assert _component_rows(predicate, body) == ["tier3_unguarded"]
    _decided(_STRING_LENGTH, body)


def test_repro_a_predicate_that_learns_at_a_recursive_position() -> None:
    """The row of the tail and the row of the head, each over its own
    value."""
    body = """\
private data Chain { End, Link(Small, Chain) }

public fn f(@Int, @Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ let @Chain = Link(@Int.1, Link(@Int.0, End)); 1 }
"""
    for true, false in (_LEARNED_LENGTH, _LEARNED_ENSURES, _STRING_LENGTH):
        assert _component_rows(true, body) == ["verified"] * 2
        assert _component_rows(false, body) == ["violated"] * 2


_CELLS = [(s, k, r) for s in SHAPES for k in LEARNERS for r in READERS
          # `@Low` is not what an index in range says.
          if not (r == "bind" and k == "array_read")]


@pytest.mark.parametrize("shape,learner,reader,where", [
    (s, k, r, where) for s, k, r in _CELLS for where in SHAPES[s][1]])
def test_another_path_proves_nothing(
        shape: str, learner: str, reader: str, where: str) -> None:
    assert _row(shape, learner, reader, where) != "verified"


@pytest.mark.parametrize("silent", ["none", "first", "last"])
@pytest.mark.parametrize("taught", list(_TAUGHT))
@pytest.mark.parametrize("kind", list(_UNREAD_MATCHES))
@pytest.mark.parametrize("needed", [1, 2])
@pytest.mark.parametrize("depth", [1, 2, 3])
def test_a_refutation_enters_every_branch_nothing_states(
        depth: int, needed: int, kind: str, taught: str, silent: str) -> None:
    """Where every leaf teaches, the goal holds on every run that reaches
    it, so the program is not refused; where one leaf does not, a run that
    takes it breaks the goal, so the row is not proved."""
    matches = [[True] * 2 ** depth for _ in range(needed)]
    if silent != "none":
        matches[-1][0 if silent == "first" else -1] = False
    source = _unread(kind, taught, matches)
    status = _row_of(source, "refine_bind", "@Int.0")
    if silent == "none":
        assert status == "tier3"
        assert _runs(source, 1, 1, 1, 3) and _runs(source, 0, 0, 0, 3)
    else:
        assert status in {"tier3", "violated"}
        flag = int(silent == "first")
        assert _runs(source, flag, flag, flag, 3)
        broken = 9 if needed == 1 else -9
        assert not _runs(source, flag, flag, flag, broken)


@pytest.mark.parametrize("shape,learner,reader", [
    c for c in _CELLS
    # A call inside an operand is in no tail position.
    if not (c[2] == "tail" and c[0] in {"and", "or", "implies"})])
def test_its_own_path_proves_the_row(
        shape: str, learner: str, reader: str) -> None:
    assert _row(shape, learner, reader, "own") == "verified"
