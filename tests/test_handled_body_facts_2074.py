"""Class instrument for #2074: a fact is read only where it still holds.

#1925 records the point a fact was learned at, and a row reads the facts
learned before its own point.  That says nothing of where a fact stops
holding.  A handled body that a `throw` leaves for the clause has not
learned what stands after the `throw`, and a promise a function's `ensures`
learned from the function it calls is no fact of the body.  Before #2074 a
row read both.

The class: every pairing of a fact learned in a part of the program with a
reader outside that part.  The first matrix crosses three dimensions:

- the fact's source (`SOURCES`): the ones of the #1925 matrix, plus a
  callee that throws where its promise does not hold (`throwing`) and an
  array access (`index`);
- how the body that learned it is left (`WAYS`): it runs to its end, it
  throws before the fact or after it, a handler inside it catches, a
  handler around it catches, a clause throws again, and a `State` body with
  `get` or `put`, on its own and left by a `throw` to an `Exn` handler
  around it;
- the reader (`READERS`): the same body, the clause, the code after the
  `handle`, an array access's own bounds there, the function's `ensures`
  and its `decreases`.

Each source states `@Subj.0 <= 7`, which is false at 8.  The expected cell
is read off a run at 8, never off the verdict: a row the run stops at is
not `verified`.  Where the body cannot be left early the row must be
`verified`, so withholding every fact fails here too, and where it can the
row is Tier 3, never refused: the fact has ended, and no run was shown to
break the row.

Every kind of obligation is then asked once after a handled body, with its
runtime check or the disclosure in its place (`KINDS`).

The second matrix is a stand-in's type facts, met in a handled body and
again after it: the value exists at both, so its type is stated at both.
Below it are the two paths that translate a generic's body, and the order
the points are read off.
"""

from __future__ import annotations

import ast as pyast
import functools
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import pytest
import z3

from tests import pipeline
from tests.test_per_point_facts_matrix_1925 import (
    _PRELUDE,
    SOURCES as _SOURCES_1925,
)
from vera import ast, fold, tester, verifier
from vera.naming import EMPTY_ALIAS_ENV
from vera.smt import (
    AFTER_BODY,
    ENTRY,
    Offered,
    Point,
    SlotEnv,
    SmtContext,
    Span,
    evaluation_order,
)
from vera.types import INT, NAT

pytestmark = pytest.mark.matrix(
    decides=["vera/lowering.py", "vera/smt.py", "vera/verifier.py"])

FILE = "cell.vera"
S = "@Subj.0"


# =====================================================================
# The reported programs, and three more of the mechanism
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

#: `chk`'s promise, of a function that never throws: the verifier cannot
#: read its body, so the promise is its own runtime check.
_BOUND = """\
private fn bound(@Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.0 && @Int.result >= 0)
  effects(pure)
{
  apply_fn(fn(@Int -> @Int) effects(pure) { @Int.0 }, @Int.0)
}

"""

_AFTER = _CHK + """\
public fn f(@Int -> @Nat)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Int = handle[Exn<Int>] {
    throw(@Int) -> { 7 }
  } in {
    let @Int = chk(@Int.0);
    1
  };
  let @Nat = @Int.1;
  @Nat.0
}
"""

_ENSURES = _CHK + """\
public fn f(@Int -> @Int)
  requires(true)
  ensures(@Int.0 >= 0)
  effects(pure)
{
  handle[Exn<Int>] {
    throw(@Int) -> { 7 }
  } in {
    let @Int = chk(@Int.0);
    1
  }
}
"""

_INDEX_ENSURES = """\
public fn f(@Bool, @Array<Int>, @Int -> @Int)
  requires(true)
  ensures(if @Bool.0 then { @Int.0 >= 0 } else { @Array<Int>.0[@Int.0] == @Array<Int>.0[@Int.0] })
  effects(pure)
{
  handle[Exn<Int>] {
    throw(@Int) -> { 7 }
  } in {
    let @Int = if @Bool.0 then { throw(0) } else { 1 };
    let @Int = @Array<Int>.0[@Int.1];
    1
  }
}

public fn main_f(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  f(true, [1], 0 - 5)
}
"""

_OWN_BOUNDS = """\
public fn f(@Array<Int>, @Int -> @Int)
  requires(array_length(@Array<Int>.0) == 2)
  ensures(true)
  effects(pure)
{
  assert(@Int.0 == 9 || @Array<Int>.0[@Int.0] >= 0);
  @Array<Int>.0[@Int.0]
}

public fn main_f(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  f([1, 2], 9)
}
"""

_DECREASES = _BOUND + """\
public fn rec(@Int -> @Int)
  requires(true)
  ensures(bound(@Int.0) == @Int.0)
  decreases(@Int.0)
  effects(pure)
{
  if @Int.0 == 0 then { 0 } else { rec(@Int.0 - 1) }
}
"""


def _statuses(source: str, fn: str, kind: str) -> list[str]:
    verified = pipeline.verify(source, file=FILE)
    assert verified.ran, [d.format() for d in verified.checked.errors]
    return [str(o.status) for o in verified.obligations
            if o.fn_name == fn and o.kind == kind]


def _trap(source: str, fn: str, args: list[int]) -> str:
    """What stopped the run of *fn*, which something must."""
    ran = pipeline.run(source, fn, args, file=FILE)
    assert ran.trap is not None, "the run was to stop"
    return str(ran.trap).lower()


def test_repro_a_handled_bodys_fact_does_not_prove_a_binding_after_it() -> None:
    """`chk(-5)` throws, so its promise of a non-negative result is no fact
    after the `handle`, where `@Int.1` is bound to a `@Nat`."""
    assert "nat" in _trap(_AFTER, "f", [-5])
    assert _statuses(_AFTER, "f", "nat_bind") == ["tier3"]


def test_repro_a_handled_bodys_fact_does_not_prove_the_ensures() -> None:
    assert "postcondition" in _trap(_ENSURES, "f", [-5])
    assert _statuses(_ENSURES, "f", "ensures") == ["tier3"]


def test_repro_a_handled_access_does_not_prove_the_ensures() -> None:
    """The access stands after a `throw`, so on that path nothing says its
    index is in range."""
    assert "postcondition" in _trap(_INDEX_ENSURES, "main_f", [])
    assert "verified" not in _statuses(_INDEX_ENSURES, "f", "ensures")


def test_repro_an_access_does_not_prove_its_own_bounds() -> None:
    """The first access runs only where the index is not 9.  The second is
    the same value, and its own fact, that its index is in range, was read
    by the row asking whether it is."""
    assert "out of bounds" in _trap(_OWN_BOUNDS, "main_f", [])
    verified = pipeline.verify(_OWN_BOUNDS, file=FILE)
    last = [o.status for o in verified.obligations
            if o.fn_name == "f" and o.kind == "index_bounds" and o.line == 7]
    assert len(last) == 1 and last != ["verified"]


def test_repro_an_ensures_callee_does_not_prove_the_decreases() -> None:
    """`bound`'s promise is learned where the `ensures` calls it, after the
    body, and says the measure is not negative.  At -2 it is."""
    assert "decreases" in _trap(_DECREASES, "rec", [-2])
    status = _statuses(_DECREASES, "rec", "decreases")
    assert status and "verified" not in status


def _binds_after(body: str, clause: str = "7", effects: str = "pure") -> str:
    """`f` binds its parameter to a `@Nat` after a handled *body* that
    promised it is not negative."""
    return _CHK + _BOUND + (
        f"public fn f(@Int -> @Nat)\n  requires(true)\n  ensures(true)\n"
        f"  effects({effects})\n{{\n  let @Int = handle[Exn<Int>] {{\n"
        f"    throw(@Int) -> {{ {clause} }}\n  }} in {{\n    {body}\n  }};\n"
        "  let @Nat = @Int.1;\n  @Nat.0\n}\n")


#: Programs no run of which breaks the binding: the body cannot throw before
#: the promise, or the clause never comes back.  The verifier reads neither
#: off the program, so the binding is a runtime check, and never refused.
VALID = {
    "the_clause_exits": _binds_after(
        "let @Int = chk(@Int.0); 1", "IO.exit(1)", "<IO>"),
    "the_clause_throws_on": _binds_after(
        "let @Int = chk(@Int.0); 1", 'throw("negative")', "<Exn<String>>"),
    "nothing_throws": _binds_after("let @Int = bound(@Int.0); 1"),
    "it_throws_after_the_promise": _binds_after(
        "let @Int = bound(@Int.0); throw(3)"),
}


def test_repro_a_valid_program_is_not_refused() -> None:
    for name, source in VALID.items():
        verified = pipeline.verify(source, file=FILE, reconcile=True)
        assert verified.ok, (name, [d.format() for d in verified.errors])
        assert [(o.status, o.error_code) for o in verified.obligations
                if o.fn_name == "f" and o.kind == "nat_bind"] == [
                    ("tier3", "E544")], name


def test_repro_what_the_diagnostic_says_to_write_proves_the_row() -> None:
    """Each of the fixes E544 names, in the program it is given for."""
    [told] = [d for d in pipeline.verify(_AFTER, file=FILE).diagnostics
              if d.error_code == "E544"]
    fixes = {
        "`if`": _AFTER.replace(
            "let @Nat = @Int.1;",
            "let @Nat = if @Int.1 >= 0 then { @Int.1 } else { 0 };"),
        "`requires`": _AFTER.replace(
            "@Nat)\n  requires(true)", "@Nat)\n  requires(@Int.0 >= 0)"),
        "outside the handled body": _AFTER.replace("effects(pure)", "effects(<Exn<Int>>)")
        .replace("  let @Nat = @Int.1;",
                 "  let @Int = chk(@Int.1);\n  let @Nat = @Int.2;"),
    }
    for says, source in fixes.items():
        assert says in told.fix
        assert source != _AFTER
        assert _statuses(source, "f", "nat_bind") == ["verified"], says


def test_repro_a_recursive_call_in_the_handled_body_reads_its_facts() -> None:
    """A `decreases` is discharged where the recursive call is: inside the
    body the fact still holds, and without the fact nothing proves the row."""
    def program(learned: str) -> str:
        return _KIND_PRELUDE + f"""\
private fn t(@Int -> @Int)
  requires(true)
  ensures(true)
  decreases(5 - @Int.0)
  effects(pure)
{{
  handle[Exn<Int>] {{
    throw(@Int) -> {{ 0 }}
  }} in {{
    let @Int = {learned};
    if @Int.1 == 5 then {{ 0 }} else {{ t(@Int.1 + 1) }}
  }}
}}
"""
    assert _statuses(program("few(@Int.0)"), "t", "decreases") == ["verified"]
    assert _statuses(program("1"), "t", "decreases") == ["tier3"]


# =====================================================================
# Every kind of obligation, over a fact that has ended
# =====================================================================

_KIND_PRELUDE = """\
type Small = { @Int | @Int.0 <= 5 };

type Tiny = { @Small | @Small.0 >= 1 };

private fn need(@Int -> @Int)
  requires(@Int.0 >= 1)
  ensures(true)
  effects(pure)
{
  @Int.0
}

private fn few(@Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.0 && @Int.0 >= 1 && @Int.0 <= 5)
  effects(<Exn<Int>>)
{
  if @Int.0 < 1 || @Int.0 > 5 then { throw(0) } else { @Int.0 }
}

private fn small(@Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.0 && @Int.0 >= 1 && @Int.0 <= 5)
  effects(pure)
{
  apply_fn(fn(@Int -> @Int) effects(pure) { @Int.0 }, @Int.0)
}

"""


def _after_few(
        tail: str, *, contracts: str = "ensures(true)", effects: str = "pure",
        returns: str = "@Int", requires: str = "true", of: str = "@Int.0",
        body: str = "let @Int = few({of}); true", before: str = "") -> str:
    """`t`, whose handled body learned `1 <= @Int.0 <= 5` before *tail*."""
    return _KIND_PRELUDE + (
        f"private fn t(@Int, @Nat, @Nat, @Int -> {returns})\n"
        f"  requires({requires})\n"
        f"  {contracts}\n  effects({effects})\n{{\n"
        f"  {before}let @Bool = handle[Exn<Int>] {{\n"
        "    throw(@Int) -> { false }\n"
        f"  }} in {{\n    {body.replace('{of}', of)}\n  }};\n  {tail}\n}}\n")


#: A call is checked where its body is first translated, and a handled body
#: is first translated after the statements that follow it, so the row that
#: reads the ended fact is a call's inside another handled body.
_NESTED = ("handle[Exn<Int>] { throw(@Int) -> { 0 } } in { "
           "let @Int = handle[Exn<Int>] { throw(@Int) -> { 0 } } in "
           "{ few(@Int.0) }; <call> }")
_COUNT_UP = "if @Int.0 == 5 then { <end> } else { t(@Int.1, @Nat.1, @Nat.0, @Int.0 + 1) }"

#: Each kind of row over the ended fact: its kind, what it is recorded as,
#: and the program.
KINDS: dict[str, tuple[str, tuple[str, str], str]] = {
    "nat_bind": ("nat_bind", ("tier3", "E544"),
                 _after_few("let @Nat = @Int.0; 1")),
    "nat_return": ("nat_bind", ("tier3", "E544"),
                   _after_few("@Int.0", returns="@Nat")),
    "nat_component": ("nat_bind", ("tier3", "E544"),
                      _after_few("let @Option<Nat> = Some(@Int.0); 1")),
    "nat_sub": ("nat_sub", ("tier3", "E544"),
                _after_few("nat_to_int(@Nat.1 - @Nat.0)",
                           of="nat_to_int(@Nat.1) - nat_to_int(@Nat.0)")),
    "div_zero": ("div_zero", ("tier3", "E544"),
                 _after_few("100 / @Int.0")),
    "overflow": ("int_overflow", ("tier3", "E544"),
                 _after_few("@Int.0 + 9223372036854775800")),
    "quotient": ("int_overflow", ("tier3", "E544"),
                 _after_few("(0 - 9223372036854775807 - 1) / @Int.0")),
    "index_bounds": ("index_bounds", ("tier3", "E544"),
                     _after_few("[1, 2, 3, 4, 5, 6][@Int.0]")),
    "assert": ("assert", ("tier3", "E544"),
               _after_few("assert(@Int.0 >= 1); 1")),
    "call_pre": ("call_pre", ("tier3", "E544"),
                 _after_few(_NESTED.replace("<call>", "need(@Int.1)"))),
    "builtin_domain": ("call_pre", ("tier3", "E544"), _after_few(
        _NESTED.replace("<call>", "clamp(0, 1, @Int.1)"))),
    "ensures": ("ensures", ("tier3", "E544"),
                _after_few("1", contracts="ensures(@Int.0 >= 1)")),
    "decreases": ("decreases", ("tier3", "E544"), _after_few(
        _COUNT_UP.replace("<end>", "0"),
        contracts="ensures(true)\n  decreases(5 - @Int.0)")),
    # A component taken apart has a term and no expression of its own.
    "nat_projection": ("nat_bind", ("tier3", "E544"), _after_few(
        "let Tuple<@Nat, @Int> = @Tuple<Int, Int>.0; 1",
        before="let @Tuple<Int, Int> = Tuple(@Int.0, 1); ")),
    # A refinement narrowing left to its check has a code of its own, whose
    # rationale is the reason it was not proved.
    "refine_bind": ("refine_bind", ("tier3", "E506"),
                    _after_few("let @Small = @Int.0; 1")),
    "refine_return": ("refine_bind", ("tier3", "E506"),
                      _after_few("@Int.0", returns="@Small")),
    "refine_component": ("refine_bind", ("tier3", "E506"),
                         _after_few("let @Option<Small> = Some(@Int.0); 1")),
    # Rows no check can answer: disclosed, and claimed by no tier.
    # A narrowing with no check withholds, in its function, the promises of
    # a callee with effects and those about the value it takes (#1897): so
    # the callee is pure, and its promise bounds another value.
    "nat_unguarded": ("nat_bind", ("tier3_unguarded", "E504"), _after_few(
        'string_length(string_slice("abcdefg", @Int.1, 6))',
        requires="@Int.1 == @Int.0", body="let @Int = small({of}); true")),
    "refine_unguarded": ("refine_bind", ("tier3_unguarded", "E506"),
                         _after_few("let @Tiny = @Int.1; 1",
                                    requires="@Int.1 == @Int.0",
                                    body="let @Int = small({of}); true")),
    "ensures_unguarded": ("ensures", ("tier3_unguarded", "E543"), _after_few(
        '"a"', returns="@String", contracts="ensures(@Int.0 >= 1)")),
    "decreases_unguarded": (
        "decreases", ("tier3_unguarded", "E543"), _after_few(
            _COUNT_UP.replace("<end>", "throw(1)"), effects="<Exn<Int>>",
            contracts="ensures(true)\n  decreases(5 - @Int.0)")),
}


@pytest.mark.parametrize("name", list(KINDS))
def test_each_kind_is_a_runtime_check_or_is_disclosed(name: str) -> None:
    kind, recorded, source = KINDS[name]
    verified = pipeline.verify(source, file=FILE, reconcile=True)
    # Accepted, with a check in the module for each one claimed (E541), and
    # a claim for each check (W004).
    assert verified.ok, [d.format() for d in verified.errors]
    assert not [d.format() for d in verified.warnings
                if d.error_code == "W004"]
    rows = [o for o in verified.obligations if o.fn_name == "t"
            and o.kind == kind and o.status != "verified"]
    assert recorded in {(o.status, o.error_code) for o in rows}
    [row] = [o for o in rows if (o.status, o.error_code) == recorded]
    said = [d for d in verified.warnings
            if (d.location.line, d.location.column) == (row.line, row.column)
            and d.error_code in {"E504", "E506", "E522", "E525", "E532",
                                 "E534", "E535", "E543", "E544"}]
    # Two rows can stand at one place: a quotient's range and its divisor.
    assert {d.error_code for d in said} == {recorded[1]}
    # It says why, and nothing untrue of this fact.
    assert "a handled body, a handler's clause or a closure" in said[0].rationale
    text = said[0].format()
    assert "disclosed as neither proved" not in text
    assert "within timeout" not in text and "translated to Z3" not in text
    assert ("no runtime check" in text) == (recorded[0] == "tier3_unguarded")


def test_the_kinds_cover_every_kind_a_solver_query_decides() -> None:
    """`requires` is assumed, and a float conversion's domain is decided
    from a literal: neither asks the solver what a body's facts prove."""
    assert {kind for kind, _recorded, _source in KINDS.values()} == (
        verifier._TABLE_KINDS - {"requires", "float_to_int_domain"})


# =====================================================================
# Withheld facts together: disclosed ones, and ones that contradict
# =====================================================================

_DISCLOSED = """\
type PosInt = { @Int | @Int.0 > 0 };

private fn mk(@Int -> @Option<PosInt>)
  requires(true)
  ensures(true)
  effects(pure)
{
  Some(@Int.0)
}

"""


@pytest.mark.parametrize(("divisor", "code"), [
    pytest.param("@PosInt.0", "E534", id="disclosed"),
    pytest.param("@Int.0", "E544", id="ended"),
    # Not zero because one is positive and the other is not negative.
    pytest.param("(@PosInt.0 + @Int.0)", "E534", id="both"),
])
def test_repro_a_row_needing_withheld_facts_is_a_runtime_check(
        divisor: str, code: str) -> None:
    """One second attempt, over both kinds of withheld fact: a row that
    needs a disclosed fact names it, with an ended one or without."""
    source = _DISCLOSED + _after_few(
        "match mk(@Int.0) { Some(@PosInt) -> 100 / <by>, None -> 1 }".replace(
            "<by>", divisor))
    verified = pipeline.verify(source, file=FILE)
    assert [(o.status, o.error_code) for o in verified.obligations
            if o.fn_name == "t" and o.kind == "div_zero"] == [("tier3", code)]


#: Two promises no value keeps both of, so the body throws on every run.
_IMPOSSIBLE = """\
private fn neg(@Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.0 && @Int.0 < 0)
  effects(<Exn<Int>>)
{
  if @Int.0 >= 0 then { throw(0) } else { @Int.0 }
}

"""
_CONTRADICTORY = {
    "the_facts": _IMPOSSIBLE + _after_few(
        "<row>", body="let @Int = few(@Int.0); let @Int = neg(@Int.1); true"),
    # ... and a fact the branch it is read in contradicts.
    "the_path": _after_few("if @Int.0 < 1 then { <row> } else { 0 }"),
}


@pytest.mark.parametrize("contradicts", list(_CONTRADICTORY))
@pytest.mark.parametrize(("row", "kind", "stops"), [
    ("assert(false); 0", "assert", "assert"),
    ("100 / (@Int.0 - @Int.0)", "div_zero", "divi"),
    ("let @Nat = 0 - 5; 0", "nat_bind", "nat"),
    ("[1, 2][7]", "index_bounds", "bounds"),
    ("@Int.0 - 1 - 9223372036854775807 - 1", "int_overflow", "overflow"),
    ("let @Small = 9; 0", "refine_bind", "refinement"),
])
def test_repro_facts_that_contradict_prove_nothing(
        contradicts: str, row: str, kind: str, stops: str) -> None:
    """From facts no value meets, every goal follows, so a row read under
    them is never `verified`, and its run stops there.

    Under the branch's own contradiction it is a runtime check.  Of the two
    calls the second never returns past the first (#2083): nothing is learned
    of it, no contradiction is left, and each false row is refused."""
    source = _CONTRADICTORY[contradicts].replace("<row>", row)
    assert stops in _trap(source + (
        "\npublic fn main_t(@Int -> @Int)\n  requires(true)\n"
        "  ensures(true)\n  effects(pure)\n{\n  t(0, 0, 0, @Int.0)\n}\n"),
        "main_t", [-5])
    verified = pipeline.verify(source, file=FILE)
    assert verified.ran, [d.format() for d in verified.checked.errors]
    rows = [str(o.status) for o in verified.obligations
            if o.fn_name == "t" and o.kind == kind]
    refused = contradicts == "the_facts" and kind != "int_overflow"
    assert ("violated" in rows) == refused, rows
    assert refused or "tier3" in rows, rows
    if kind != "int_overflow":  # its other subtractions are in range
        assert "verified" not in rows


# =====================================================================
# The matrix: source x way x reader
# =====================================================================

_THROWING = """\
private fn thr(@Int -> @Int)
  requires(true)
  ensures(@Int.0 <= 7)
  effects(<Exn<Int>>)
{
  if @Int.0 > 7 then { throw(0) } else { 0 }
}

"""


@dataclass(frozen=True)
class Source:
    #: An `Int` expression that learns `@Subj.0 <= 7`.
    fact: str
    prologue: str = ""
    effects: str = "pure"
    #: Whether it can be written only where `Exn<Int>` is handled.
    throws: bool = False


SOURCES = {
    **{name: Source(s.fact, s.prologue, s.effects)
       for name, s in _SOURCES_1925.items()},
    "throwing": Source(f"thr({S})", throws=True),
    # A guarded binder of a stand-in: its fact is stated of a fresh value
    # that only the binder's scope names.
    "guarded_binder": Source(
        _SOURCES_1925["narrowed"].fact, _SOURCES_1925["stand_in"].prologue,
        "<Random>"),
    # Of an array of 8.  A query reads this fact only if it reads the
    # element, so the readers' goal does (`_GOAL`).
    "index": Source(f"@Array<Int>.0[{S}]"),
}

_THROW = f"let @Int = if {S} > 7 then {{ throw(0) }} else {{ 1 }}; "
_BODY = "let @Int = <fact>; <same> 1"
_GET = "get(@Unit) -> { resume(@Int.0) }"
_PUT = "put(@Int) -> { resume(()) }"


def _exn(body: str) -> str:
    return "handle[Exn<Int>] { throw(@Int) -> { <clause> 7 } } in { " + body + " }"


def _state(body: str, get: str = _GET, put: str = _PUT) -> str:
    return f"handle[State<Int>](@Int = 0) {{ {get}, {put} }} in {{ {body} }}"


@dataclass(frozen=True)
class Way:
    #: The `handle`, over the fact `<fact>`, the same body's reader
    #: `<same>` and the clause's `<clause>`.
    text: str
    #: Whether the run at 8 leaves the body before the fact and goes on
    #: after the `handle`: every reader there must stop it.
    left_early: bool = False
    #: Whether the code after it runs only once the fact was learned.
    completes: bool = False


WAYS = {
    "block": Way("{ " + _BODY + " }", completes=True),
    "runs_to_its_end": Way(_exn(_BODY)),
    "throws_before": Way(_exn(_THROW + _BODY), left_early=True),
    "throws_after": Way(_exn("let @Int = <fact>; <same> throw(0)")),
    # The reader of the "same" body stands in the outer one, after the
    # inner `handle`: it is a reader after the body the fact is in.
    "inner_catches": Way(
        _exn("let @Int = handle[Exn<Int>] { throw(@Int) -> { 7 } } in { "
             + _THROW + "let @Int = <fact>; 1 }; <same> throw(0)"),
        left_early=True),
    "clause_throws_again": Way(
        _exn("handle[Exn<Int>] { throw(@Int) -> { throw(@Int.0) } } in { "
             + _THROW + _BODY + " }"), left_early=True),
    # `State`: the compiled body runs to its end, each operation returning
    # into it, so what it learned holds after it.
    "state_get": Way(_state("let @Int = get(()); " + _BODY), completes=True),
    "state_put": Way(_state("put(1); " + _BODY), completes=True),
    # ... unless a `throw` leaves it for an `Exn` handler around it, from
    # the body or from the clause of either operation.
    "state_get_outer_exn": Way(
        _exn(_state("let @Int = get(()); " + _THROW + _BODY)),
        left_early=True),
    "state_put_outer_exn": Way(
        _exn(_state("put(1); " + _THROW + _BODY)), left_early=True),
    "state_get_clause_throws": Way(
        _exn(_state("let @Int = get(()); " + _BODY,
                    get="get(@Unit) -> { " + _THROW + "resume(@Int.1) }")),
        left_early=True),
    "state_put_clause_throws": Way(
        _exn(_state("put(1); " + _BODY,
                    put="put(@Int) -> { " + _THROW + "resume(()) }")),
        left_early=True),
}

#: `@Subj.0 <= 7`, over the element the `index` source reads.
_GOAL = (f"if {S} > 7 then {{ false }} else "
         f"{{ @Array<Int>.0[{S}] == @Array<Int>.0[{S}] }}")
_ASSERT = f"assert({_GOAL});"
_ACCESS = f"let @Int = @Array<Int>.0[{S}];"


@dataclass(frozen=True)
class Reader:
    kind: str
    #: Where it stands: `same`, `clause`, `after` or a contract.
    place: str
    text: str = ""


READERS = {
    "same_body": Reader("assert", "same", _ASSERT),
    "clause": Reader("assert", "clause", _ASSERT),
    "after": Reader("assert", "after", _ASSERT),
    "index_after": Reader("index_bounds", "after", _ACCESS),
    "ensures": Reader("ensures", "ensures"),
    "decreases": Reader("decreases", "decreases"),
}


def _program(source: Source, way: Way, reader: Reader) -> tuple[str, int]:
    """The cell's program, `main_t(8)` calling `t` at 8, and where its reader's
    text starts in it (-1 for a contract)."""
    mark = "\0"
    put = {place: mark if reader.place == place else ""
           for place in ("same", "clause", "after")}
    handled = way.text.replace("<fact>", source.fact)
    for place in ("same", "clause"):
        handled = handled.replace(f"<{place}>", put[place])
    last = (f"if {S} == 7 then {{ 0 }} else {{ t(@Array<Int>.0, {S} + 1) }}"
            if reader.kind == "decreases" else "0")
    contracts = (f"  requires({S} >= 0 && {S} <= 100)\n"
                 "  requires(array_length(@Array<Int>.0) == 8)\n")
    contracts += (f"  ensures({_GOAL})\n" if reader.kind == "ensures"
                  else "  ensures(true)\n")
    if reader.kind == "decreases":
        contracts += f"  decreases(7 - {S})\n"
    program = (
        _PRELUDE + _THROWING + "private fn t(@Array<Int>, @Subj -> @Int)\n" + contracts
        + f"  effects({source.effects})\n{{\n"
        # A line for the prologue, empty or not: a trap names its line.
        f"{source.prologue.rstrip()}\n  let @Int = {handled};\n  {put['after']}\n"
        f"  {last}\n}}\n\n"
        f"public fn main_t(@Subj -> @Int)\n  requires({S} == 8)\n"
        f"  ensures(true)\n  effects({source.effects})\n{{\n"
        f"  t([1, 2, 3, 4, 5, 6, 7, 8], {S})\n}}\n")
    offset = program.find(mark)
    if offset >= 0:
        lead = "let @Int = " if reader.kind == "index_bounds" else ""
        program = program.replace(mark, reader.text)
        offset += len(lead)
    return program, offset


def _applies(source: Source, way: Way, reader: Reader) -> bool:
    """A cell the language can write: a throwing callee needs its handler,
    and only an `Exn` handler's clause is a reader (a `State` clause runs
    inside the body, at each operation)."""
    handles = "<clause>" in way.text
    return handles or not (source.throws or reader.place == "clause")


CELLS = [(s, w, r) for s in SOURCES for w in WAYS for r in READERS
         if _applies(SOURCES[s], WAYS[w], READERS[r])]


def _reader_status(program: str, offset: int, reader: Reader) -> str:
    verified = pipeline.verify(program, file=FILE)
    assert verified.ran, [d.format() for d in verified.checked.errors]
    rows = [o for o in verified.obligations
            if o.fn_name == "t" and o.kind == reader.kind]
    if offset >= 0:
        before = program[:offset]
        at = (before.count("\n") + 1, offset - (before.rfind("\n") + 1) + 1)
        rows = [o for o in rows if (o.line, o.column) == at]
    assert len(rows) == 1, [(o.line, o.column, o.status) for o in rows]
    return str(rows[0].status)


def _stop(program: str) -> tuple[str, str, str] | None:
    """Where the run at 8 stops: the trap's kind, function and message."""
    ran = pipeline.run(program, "main_t", [8], file=FILE)
    assert ran.ok or ran.trap is not None, [
        d.format() for d in ran._refusal()]
    if ran.trap is None:
        return None
    frames = ran.trap.frames
    return (str(ran.trap.kind), frames[0].func if frames else "",
            str(ran.trap))


@functools.cache
def _reader_alone(way: str, reader: str) -> tuple[str, str, str] | None:
    """Where the reader itself stops the run at 8: the cell with no fact."""
    program, _ = _program(Source("0"), WAYS[way], READERS[reader])
    return _stop(program)


@pytest.mark.parametrize(("source", "way", "reader"), [
    pytest.param(*cell, id="-".join(cell)) for cell in CELLS])
def test_a_fact_is_read_only_where_it_still_holds(
        source: str, way: str, reader: str) -> None:
    src, left, read = SOURCES[source], WAYS[way], READERS[reader]
    program, offset = _program(src, left, read)
    status = _reader_status(program, offset, read)
    stopped = _stop(program)
    alone = _reader_alone(way, reader)
    at_the_reader = alone is not None and stopped == alone
    if left.left_early and read.place != "same":
        # The cell means something: the run gets past the body it left and
        # stops at the reader.
        assert at_the_reader, (stopped, alone)
    if at_the_reader:
        assert status != "verified"
    holds = left.completes or (
        read.place == "same" and way != "inner_catches")
    if reader in PROVES.get(source, ()):
        assert status == ("verified" if holds else "tier3")


#: The readers a source proves where its fact holds.  The sources that are
#: absent (a narrowing, an `assert`, an array literal's elements, an arm's
#: component, an access, a guarded binder) rest on a check made at run time, so what they
#: state is offered to no row as established, in the same body either.  The
#: stand-in rebinds `@Subj`, so no contract reads the value it is about, and
#: an index over it is disclosed.
PROVES: dict[str, frozenset[str]] = {
    "ensures": frozenset(READERS) - {"clause"},
    "refined_return": frozenset(READERS) - {"clause"},
    "throwing": frozenset(READERS) - {"clause"},
    "stand_in": frozenset({"same_body", "after"}),
}


def test_the_matrix_covers_every_source_way_and_reader() -> None:
    assert {s for s, _w, _r in CELLS} == set(SOURCES)
    assert {w for _s, w, _r in CELLS} == set(WAYS)
    assert {r for _s, _w, r in CELLS} == set(READERS)


# =====================================================================
# A stand-in met in a handled body and again after it
# =====================================================================
#
# A construct the solver has no term for is one constant wherever a
# callee's contract is read under the same arguments, and what its type
# states of it is stated where it is first met.  Met first in a handled
# body, those facts end with the body, and the value the later call
# evaluates exists there too: its type is stated again.  Each kind states
# what the type alone says, so it holds of the value whenever there is one.

_FN = "apply_fn(fn(@Int -> @{ty}) effects(pure) {{ {value} }}, @Int.0)"

#: Each kind of fact a stand-in's type states: (the callee's `ensures`
#: over the stand-in, the statements after the call, the row that reads
#: the fact, its status where the callee is called once).
RESTATED = {
    # `Nat`: at least 0, and at most 2^63 - 1.
    "nat_floor": (
        "@Int.result == nat_to_int("
        + _FN.format(ty="Nat", value="abs(@Int.0)") + ")",
        "let @Nat = @Int.0; 1", "nat_bind", "verified"),
    "nat_ceiling": (
        "@Int.result == nat_to_int("
        + _FN.format(ty="Nat", value="abs(@Int.0)") + ") / 2",
        "@Int.0 + @Int.0", "int_overflow", "verified"),
    # `Int`: the range of an i64.
    "int_range": (
        "@Int.result == " + _FN.format(ty="Int", value="@Int.0") + " / 2",
        "@Int.0 + @Int.0", "int_overflow", "verified"),
    "refinement": (
        "@Int.result == " + _FN.format(ty="Small", value="1"),
        "let @Nat = 7 - @Int.0; 1", "nat_bind", "verified"),
    # A component's type inside the stand-in's.
    "component": (
        "match " + _FN.format(ty="Tuple<Nat, Int>", value="Tuple(1, 2)")
        + " { Tuple(@Nat, @Int) -> @Int.result == nat_to_int(@Nat.0) }",
        "let @Nat = @Int.0; 1", "nat_bind", "verified"),
}


def _restating(kind: str, *, handled: bool) -> tuple[str, str, int, int]:
    """The program that calls `mk` in a handled body, after another handled
    body, which calls it as well where *handled*; and the reading row's
    kind and place.  Both calls are in handled bodies because a call after a
    `handle[Exn]` is translated before the handled body is, so the first
    scope a constant is met in would be the one that does not end."""
    ensures, after, row, _status = RESTATED[kind]
    body = _exn(_THROW.replace(S, "@Int.0") + "let @Int = mk(@Int.1); 1"
                ).replace("<clause>", "")
    program = (
        "type Small = { @Int | @Int.0 <= 7 };\n\n"
        "private fn mk(@Int -> @Int)\n  requires(true)\n"
        f"  ensures({ensures})\n  effects(pure)\n{{\n  @Int.0\n}}\n\n"
        "private fn t(@Int -> @Int)\n  requires(true)\n  ensures(true)\n"
        f"  effects(pure)\n{{\n  let @Int = {body if handled else '1'};\n"
        "  handle[Exn<Int>] {\n    throw(@Int) -> { 0 }\n  } in {\n"
        f"    let @Int = mk(@Int.1);\n    {after}\n  }}\n}}\n")
    line = program.count("\n") - 2
    text = after.split(";")[0].removeprefix("let @Nat = ")
    return program, row, line, 5 + after.index(text)


@pytest.mark.parametrize("kind", list(RESTATED))
@pytest.mark.parametrize("handled", [
    pytest.param(False, id="called_once"),
    pytest.param(True, id="called_in_an_earlier_body_too")])
def test_a_stand_ins_type_is_stated_where_its_first_scope_ended(
        kind: str, handled: bool) -> None:
    program, row, line, column = _restating(kind, handled=handled)
    verified = pipeline.verify(program, file=FILE)
    assert verified.ran, [d.format() for d in verified.checked.errors]
    status = [str(o.status) for o in verified.obligations
              if o.fn_name == "t" and o.kind == row
              and (o.line, o.column) == (line, column)]
    assert status == [RESTATED[kind][3]]


def test_a_withheld_fact_of_a_stand_in_is_withheld_again_after_the_body(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """A stand-in for a value a disclosed call produced holds its refinement
    apart, offered on the second attempt only, and so it is where the value
    is met again: the row is a runtime check in both programs, neither
    proved nor refuted."""
    monkeypatch.setattr(SmtContext, "_inherit_disclosure",
                        lambda self, node, const: True)
    for handled in (False, True):
        program, row, line, column = _restating("refinement", handled=handled)
        status = [str(o.status)
                  for o in pipeline.verify(program, file=FILE).obligations
                  if o.fn_name == "t" and o.kind == row
                  and (o.line, o.column) == (line, column)]
        assert status == ["tier3"], handled


# =====================================================================
# The other bodies verified, and the order itself
# =====================================================================

_GENERIC = _CHK + """\
type NonNeg = { @Int | @Int.0 >= 0 };

private forall<T> fn g(@T, @Int -> @NonNeg)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Int = handle[Exn<Int>] {
    throw(@Int) -> { 7 }
  } in {
    let @Int = chk(@Int.0);
    1
  };
  @Int.1
}
"""

_INSTANCE = _GENERIC + """\

public fn main_g(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  g(true, @Int.0)
}
"""


def test_repro_a_generics_return_is_not_proved_by_a_handled_bodys_fact(
) -> None:
    """The instance's refined return, and the still-generic function's own
    check of it (`_check_generic_refined_return`)."""
    assert "refinement" in _trap(_INSTANCE, "main_g", [-5])
    for source in (_INSTANCE, _GENERIC):
        verified = pipeline.verify(source, file=FILE)
        assert verified.ran, [d.format() for d in verified.checked.errors]
        returned = [str(o.status) for o in verified.obligations
                    if o.fn_name.startswith("g") and o.kind == "refine_bind"]
        assert returned and "verified" not in returned, source


def test_every_driver_that_translates_a_body_sets_its_order() -> None:
    """A body translated with no order has every fact read everywhere, so a
    driver added later without one fails here."""
    tree = pyast.parse((Path(verifier.__file__)).read_text(encoding="utf-8"))
    drivers = {}
    for fn in pyast.walk(tree):
        if not isinstance(fn, pyast.FunctionDef):
            continue
        calls = [pyast.unparse(c) for c in pyast.walk(fn)
                 if isinstance(c, pyast.Call)]
        if any(c.startswith("smt.translate_expr(decl.body") for c in calls):
            drivers[fn.name] = (
                "smt.open_entry()" in calls
                and "smt.set_point_order(evaluation_order(decl.body))" in calls)
    assert drivers == {"_verify_fn_contracts": True,
                       "_check_generic_refined_return": True}


def _handle(effect: str) -> ast.HandleExpr:
    source = (_THROWING + "public fn t(@Int -> @Int)\n  requires(true)\n"
              "  ensures(true)\n  effects(pure)\n{\n  1 + "
              + {"Exn": _exn("thr(@Int.0)").replace("<clause>", ""),
                 "State": _state("get(())")}[effect] + "\n}\n")
    checked = pipeline.check(source, file=FILE)
    assert not checked.errors, [d.format() for d in checked.errors]
    [body] = [d.decl.body for d in checked.program.declarations
              if isinstance(d.decl, ast.FnDecl) and d.decl.name == "t"]
    [handle] = [n for n in fold.walk(body) if isinstance(n, ast.HandleExpr)]
    return handle


def test_repro_a_node_is_read_up_to_the_end_of_what_may_stop_early(
) -> None:
    """An `Exn` body and every clause end their facts at their own exit;
    a `State` body's hold on, as the `handle`'s own do."""
    end = AFTER_BODY.until
    for effect in ("Exn", "State"):
        handle = _handle(effect)
        order = evaluation_order(handle)
        assert order[id(handle)].until == end
        inside = {order[id(n)].until for n in fold.walk(handle.body)}
        assert inside == {
            order[id(handle.body)].exit if effect == "Exn" else end}, effect
        for clause in handle.clauses:
            assert {order[id(n)].until for n in fold.walk(clause)} == {
                order[id(clause)].exit}, effect


def test_repro_a_closures_body_is_read_up_to_its_own_end() -> None:
    closure = ast.AnonFn(
        params=(), return_type=ast.NamedType("Int", None),
        effect=ast.PureEffect(), body=ast.Block((), ast.IntLit(1)))
    order = evaluation_order(closure)
    assert order[id(closure)].until == AFTER_BODY.until
    assert order[id(closure.body.expr)].until == order[id(closure.body)].exit


def test_repro_a_query_reads_a_fact_between_its_two_points() -> None:
    stamp = Point(3, 6)
    read = {(at, inclusive) for at in range(1, 9) for inclusive in (True, False)
            if SmtContext._enabled(stamp, (Point(at, 8), inclusive))}
    assert read == {(3, True), (4, True), (4, False), (5, True), (5, False),
                    (6, True), (6, False)}
    # The attempt offered the ended facts reads them past the last point,
    # and still none learned later than the query's own.
    ended = {(at, inclusive) for at in range(1, 9) for inclusive in (True, False)
             if SmtContext._enabled(
                 stamp, (Point(at, 8), inclusive), Offered.ENDED)}
    assert ended == read | {(at, i) for at in (7, 8) for i in (True, False)}
    assert SmtContext._enabled(ENTRY, (Point(1, 8), False))
    assert not SmtContext._enabled(AFTER_BODY, (Point(8, 8), True))


def _two_nodes(until: int) -> tuple[SmtContext, ast.Expr, ast.Expr]:
    """A context whose order holds two nodes, one after the other, of a
    region that ends at *until*."""
    smt = SmtContext()
    first, second = ast.IntLit(1), ast.IntLit(2)
    smt.set_point_order({id(first): Span(1, 2, until),
                         id(second): Span(3, 4, until)})
    return smt, first, second


def test_repro_a_fact_held_twice_in_a_handled_body_ends_with_it() -> None:
    """A fact held again is read from its later point alone, in every entry,
    and each entry keeps its own last point."""
    smt, first, second = _two_nodes(6)
    fact = z3.Int("held") <= 7
    for node in (first, second):
        smt._node_stack.append(id(node))
        smt.assume_narrowed([fact], {1})
        smt._node_stack.pop()
    for held, _owners, stamp in smt._narrowed_facts:
        assert [at for at in range(1, 9) if smt._held_enabled(
            held, stamp, (Point(at, 9), True), Offered.ESTABLISHED)
        ] == [4, 5, 6]


@pytest.mark.parametrize("held", ["narrowed", "withheld", "of_a_value"])
def test_a_query_reads_a_held_fact_only_in_its_scope(held: str) -> None:
    """A fact held apart from the base context is a premise of the queries
    its two points admit: none before it was learned, on either attempt,
    and past its last point only on the attempt offered the ended facts."""
    smt, first, second = _two_nodes(6)
    later = ast.IntLit(3)
    assert smt._point_order is not None
    smt.set_point_order({**smt._point_order, id(later): Span(7, 8, 9)})
    x = z3.Int("x")
    smt._node_stack.append(id(second))
    if held == "narrowed":
        smt.assume_narrowed([x <= 7], {1})
    elif held == "of_a_value":
        smt.assume_of_value(x, x <= 7)
    else:
        smt.withhold(x <= 7)
    smt._node_stack.pop()
    read = []
    for node in (first, second, later):
        with smt.at_row(node, inclusive=True):
            read.append(smt.check_valid(x <= 7, []).status)
    assert read == (["violated", "disclosed", "disclosed"]
                    if held == "withheld"
                    else ["violated", "verified", "ended"])


def test_a_stand_ins_facts_are_stated_once_in_a_scope(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """Every pass over a body meets its stand-ins again: the facts are
    stated the first time, and again only past their last point."""
    monkeypatch.setattr(SmtContext, "_type_facts",
                        lambda self, const, ty: [const <= 7])
    smt, first, second = _two_nodes(4)  # the second node's own exit
    third = ast.IntLit(3)
    assert smt._point_order is not None
    smt.set_point_order({**smt._point_order, id(third): Span(7, 8, 9)})
    opaque, env = ast.StringLit("value"), SlotEnv()
    stated = []
    for node in (first, first, second, third, third):
        smt._node_stack.append(id(node))
        assert smt._stand_in(opaque, env, ty=INT) is not None
        smt._node_stack.pop()
        stated.append(len(smt.solver.assertions()))
    assert stated == [1, 1, 1, 2, 2]


def test_a_stand_ins_facts_are_stated_once_at_a_point_it_was_met_at() -> None:
    """A callee's contract is read at its call and again, at an earlier
    point, for the row of the call's argument.  The facts are stated at the
    earlier point too, and every point is remembered: back at the later one
    they are not stated a third time."""
    smt = SmtContext()
    early, late, after = (ast.IntLit(n) for n in (1, 2, 3))
    smt.set_point_order({id(early): Span(1, 2, 3), id(late): Span(4, 5, 9),
                         id(after): Span(6, 7, 9)})
    opaque, env = ast.StringLit("value"), SlotEnv()
    stated = []
    for node in (late, late, early, early, late, early, after):
        smt._node_stack.append(id(node))
        assert smt._stand_in(opaque, env, ty=NAT) is not None
        smt._node_stack.pop()
        stated.append(len(smt.solver.assertions()))
    assert stated == [1, 1, 2, 2, 2, 2, 2]


#: A call whose argument is held to a predicate that calls `width`, whose
#: `ensures` holds a value with no term.
_ARGUMENT = """\
private data Pairish {{
  MkPairish(String, Int)
}}

type R = {{ @Pairish | width(@Pairish.0) > {bound} }};

private fn width(@Pairish -> @Int)
  requires(true)
  ensures({ensures})
  effects(pure)
{{
  match @Pairish.0 {{
    MkPairish(@String, @Int) -> string_length(@String.0) + @Int.0
  }}
}}

private fn take(@{param} -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{{
  1
}}

public fn f(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{{
  take({argument})
}}
"""


def _argument_rows(source: str) -> list[tuple[str, str]]:
    """The status and code of each refinement row of `f`."""
    verified = pipeline.verify(source, file=FILE)
    assert verified.ran, [d.format() for d in verified.checked.errors]
    return [(str(o.status), o.error_code) for o in verified.obligations
            if o.fn_name == "f" and o.kind == "refine_bind"]


def test_repro_an_argument_reads_what_the_callees_ensures_says() -> None:
    """The row of an argument is asked at an earlier point than the call's
    own reading of the callee's contract, so the type of a value with no
    term in it was not stated there, and a call that meets its predicate was
    refused: as a component of a `Tuple` and as the argument itself.

    The `ensures` that says what the width is holds a value with no term, the
    string's length, so no refutation rests on the result: a width over the
    bound of 50 and one under it are both undecided (#2097): checked at run
    time as the argument itself, and disclosed as a component of a `Tuple`,
    which has no check.  A width over the bound is a program that runs to its
    end, and was refused."""
    says = ("match @Pairish.0 { MkPairish(@String, @Int) -> @Int.result == "
            "string_length(@String.0) + @Int.0 }")
    for param, argument, undecided in (
            ("R", 'MkPairish("x", 1)', "tier3"),
            ("Tuple<String, R>", 'Tuple("a", MkPairish("x", 1))',
             "tier3_unguarded")):
        for bound, ensures, row in ((0, says, ("verified", "")),
                                    (50, says, (undecided, "E506")),
                                    (0, "true", ("violated", "E505"))):
            assert _argument_rows(_ARGUMENT.format(
                bound=bound, ensures=ensures, param=param, argument=argument)
            ) == [row], (param, bound, ensures)
    wide = _ARGUMENT.format(bound=50, ensures=says, param="R",
                            argument=f'MkPairish("{"x" * 60}", 1)')
    assert pipeline.run(wide, "f", []).ok
    assert _argument_rows(wide) == [("tier3", "E506")]


#: `plus` states its result through a value with no term, of type `Pos`,
#: which `{made}` makes: `mk`'s own refinement has no check (E506).
_PRODUCED = """\
type Pos = {{ @Int | @Int.0 > 0 }};

type Wide = {{ @Int | plus(@Int.0) > 0 }};

private fn mk(@String -> @Option<Pos>)
  requires(true)
  ensures(true)
  effects(pure)
{{
  let @Option<Int> = Some(string_length(@String.0) - 3);
  @Option<Int>.0
}}

private fn plus(@Int -> @Int)
  requires(true)
  ensures(@Int.result == apply_fn(fn(@Int -> @Pos) effects(pure) {{ {made} }}, 1) + @Int.0)
  effects(pure)
{{
  @Int.0 + 1
}}

private fn take(@Wide -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{{
  1
}}

public fn f(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{{
  {body}
}}
"""


def test_a_disclosed_value_is_withheld_alike_in_either_order() -> None:
    """What a disclosed callee states is withheld at every point it is met
    at, whichever came first: the argument's row is a runtime check where
    the contract was read at the call first (`take(0)` alone) and where it
    was read at an earlier call first, and never a proof or a refusal.  The
    same value from a producer with no unchecked row proves it."""
    made = {"tier3": 'match mk("abcde") { Some(@Pos) -> @Pos.0, None -> 1 }',
            "verified": "1"}
    bodies = {"take(0)": 1, "let @Int = plus(0);\n  take(0)": 1,
              "let @Int = take(0);\n  take(0)": 2}
    for status, value in made.items():
        for body, rows in bodies.items():
            found = _argument_rows(_PRODUCED.format(made=value, body=body))
            assert [s for s, _code in found] == [status] * rows, (value, body)


def test_a_value_the_body_makes_is_met_at_one_point(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """A node of the body, an effect operation's call among them, is
    translated at its own exit wherever it is read, so its stand-in is
    stated at one point and never at one its value does not exist at.  Only
    a contract's node, read at each call, is met at several."""
    met: dict[tuple[str, int], set[Point]] = {}
    made = SmtContext._stand_in

    def recording(self: SmtContext, node: ast.Node, *args: Any,
                  **kwargs: Any) -> Any:
        if self._point_order is not None and id(node) in self._point_order:
            name = getattr(node, "name", type(node).__name__)
            met.setdefault((name, id(node)), set()).add(
                self._current_stamp())
            kept.append(node)
        return made(self, node, *args, **kwargs)

    kept: list[ast.Node] = []  # so no node's id is used again
    monkeypatch.setattr(SmtContext, "_stand_in", recording)
    for value, effect in (("get(())", "State<Int>"),
                          ("Random.random_int(1, 5)", "Random"),
                          ("nat_to_int(IO.time(()))", "IO")):
        source = (
            "type Pos = { @Int | @Int.0 > 0 };\n\n"
            "private fn take(@Tuple<Int, Pos> -> @Int)\n  requires(true)\n"
            "  ensures(true)\n  effects(pure)\n{\n  1\n}\n\n"
            "public fn f(@Unit -> @Int)\n  requires(true)\n  ensures(true)\n"
            f"  effects(<{effect}>)\n{{\n"
            f"  let @Int = {value};\n"
            f"  if {value} > 3 then {{ take(Tuple({value}, 2)) }} "
            f"else {{ take(Tuple(1, {value})) }}\n}}\n")
        verified = pipeline.verify(source, file=FILE)
        assert verified.ran, [d.format() for d in verified.checked.errors]
    names = [name for name, _node in met]
    assert {"random_int", "time"} <= set(names), names
    assert all(len(points) == 1 for points in met.values()), met


def test_every_way_to_give_a_point_gives_its_last_one() -> None:
    """Each block that says where a fact is learned takes the node's last
    point with it: one that did not would let the fact outlive the body."""
    smt = SmtContext()
    node = ast.IntLit(1)
    smt.set_point_order({id(node): Span(1, 5, 6)})
    blocks = {
        "at_row": smt.at_row(node, inclusive=True),
        "stamped_at_entry": smt.stamped_at(node, entry=True),
        "stamped_at_exit": smt.stamped_at(node, entry=False),
        "at_run_point": smt.at_run_point(node),
        "at_measure": smt.at_measure(node),
    }
    given = {}
    for name, block in blocks.items():
        with block:
            given[name] = smt._current_stamp()
    smt._node_stack.append(id(node))
    given["under_translation"] = smt._current_stamp()
    assert given == {
        "at_row": Point(5, 6),
        "stamped_at_entry": Point(1, 6),
        "stamped_at_exit": Point(5, 6),
        "at_run_point": Point(4, 6),
        "at_measure": Point(3, 6),
        "under_translation": Point(5, 6),
    }


def test_vera_tests_input_search_holds_every_fact_it_learns() -> None:
    """`vera test` asks its solver directly, with no query that enables a
    tracker, so what the translation of a `requires` learns is asserted
    bare: behind one, the search would return inputs the clause forbids."""
    parsed = pipeline.check(
        "private fn f(@Int -> @Int)\n  requires(true)\n  ensures(true)\n"
        "  effects(pure)\n{\n  @Int.0\n}\n", file=FILE)
    [decl] = [top.decl for top in parsed.program.declarations
              if isinstance(top.decl, ast.FnDecl)]
    env = tester._declare_param_vars(decl, [INT], EMPTY_ALIAS_ENV)
    assert env is not None
    [param] = env.z3_vars
    env.smt.assume(param > 3)
    assert env.smt.solver.check(param == 3) == z3.unsat
    assert env.smt.solver.check(param == 4) == z3.sat


def test_a_walks_binder_keeps_its_base_fact_at_every_row() -> None:
    """A walk binds a stand-in between two rows, at no point of the body.
    Its base's fact holds wherever the walk can name it; the fact of a
    value met for a row is read from that row to the end of its scope."""
    smt, first, second = _two_nodes(6)
    later = ast.IntLit(3)
    assert smt._point_order is not None
    smt.set_point_order({**smt._point_order, id(later): Span(7, 8, 9)})
    bound = smt.bound_stand_in(NAT)
    with smt.at_row(second, inclusive=True):
        value = smt.fresh_stand_in(NAT, "arg")
    assert bound is not None and value is not None
    for const, statuses in ((bound, ["verified", "verified", "verified"]),
                            (value, ["opaque", "verified", "ended"])):
        read = []
        for node in (first, second, later):
            with smt.at_row(node, inclusive=True):
                read.append(smt.check_valid(const >= 0, []).status)
        assert read == statuses


def test_repro_a_fact_learned_for_a_walked_row_is_read_by_that_row() -> None:
    """A refinement's predicate is translated for the row that asks it, not
    at a node of the body: what its value's type states is learned at the
    row, and proves it."""
    program = (
        "type Seen = { @Int | nat_to_int(apply_fn(fn(@Int -> @Nat) "
        "effects(pure) { 1 }, @Int.0)) >= 0 };\n\n"
        "private fn f(@Int -> @Int)\n  requires(true)\n  ensures(true)\n"
        "  effects(pure)\n{\n  let @Seen = @Int.0;\n  1\n}\n")
    verified = pipeline.verify(program, file=FILE)
    assert verified.ran, [d.format() for d in verified.checked.errors]
    assert [(o.kind, str(o.status)) for o in verified.obligations
            if o.kind == "refine_bind"] == [("refine_bind", "verified")]
