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
    held bare refused a program whose every run is sound (E539)."""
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


def _row_of(source: str, kind: str, text: str) -> str:
    """The status of `f`'s one *kind* row over *text*."""
    verified = pipeline.verify(source, file=FILE)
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


_CELLS = [(s, k, r) for s in SHAPES for k in LEARNERS for r in READERS
          # `@Low` is not what an index in range says.
          if not (r == "bind" and k == "array_read")]


@pytest.mark.parametrize("shape,learner,reader,where", [
    (s, k, r, where) for s, k, r in _CELLS for where in SHAPES[s][1]])
def test_another_path_proves_nothing(
        shape: str, learner: str, reader: str, where: str) -> None:
    assert _row(shape, learner, reader, where) != "verified"


@pytest.mark.parametrize("shape,learner,reader", [
    c for c in _CELLS
    # A call inside an operand is in no tail position.
    if not (c[2] == "tail" and c[0] in {"and", "or", "implies"})])
def test_its_own_path_proves_the_row(
        shape: str, learner: str, reader: str) -> None:
    assert _row(shape, learner, reader, "own") == "verified"
