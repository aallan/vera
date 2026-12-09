"""No obligation row of a settled function is left without a record (#1542's
remaining lines, by mechanism).

THE MECHANISM.  `ContractVerifier._settle_rows` discharges each function's
rows from the records the verification made for them.  A site no step of
the verification decided had no record, and the settle passed over it: no
outcome at all, so `vera verify` was clean and the program could deliver the
violating value (a row with no run-time check), or carry a check the stream
never claimed (`W004`, a row with one).  The positions known to reach it: a
refinement binder in a measure (`decreases`), a handler clause binder whose
payload mixes `@Nat` with a refined component, a clause's `resume` at a
`Nat` row, and a `with` update's `Map` value.

THE FIX.  Such a site's rows get one record of status `tier3`, which the
row's guard turns into what it is: `tier3` where a run-time check answers the
row (and the join finds the claim for its check), disclosed (`E506`,
`tier3_unguarded`) where none does.  Nothing a step decided changes.

THE INSTRUMENT.  `_unrecorded` verifies a program as `vera verify` does and
lists, per verifier (one per module of a program that imports), every row of
a function the verifier settled that no record of its final stream names.
It runs over the probe programs below, each of which had such a row, and
over every program in `examples/` and `tests/conformance/` (none of which
has one): the invariant holds wherever a program meets the settle.
"""

from __future__ import annotations

from collections.abc import Iterator
from contextlib import contextmanager
from pathlib import Path
from typing import Any

import pytest

from tests import pipeline
from vera import verifier as V
from tests.corpus_helpers import parseable

pytestmark = pytest.mark.matrix(
    decides=["vera/verifier.py", "vera/obligations/table.py"],
)

ROOT = Path(__file__).resolve().parent.parent


# =====================================================================
# The instrument
# =====================================================================


@contextmanager
def _settled_rows() -> Iterator[dict[int, tuple[Any, set[int]]]]:
    """Record, per verifier, the rows of each function `_settle_rows`
    settled.  A generic with no record of its own is left to its clones'
    settling (the settle returns before it lists anything), so its rows are
    not counted as settled here."""
    seen: dict[int, tuple[Any, set[int]]] = {}
    original = V.ContractVerifier._settle_rows

    def settle(self: Any, decl: Any, start: int, made_here: list[Any],
               *, premise: str | None = None) -> None:
        rows = self._table.rows_of_function(decl)
        made = {id(o) for o in made_here}
        own = any(id(o) in made for o in self.obligations[start:])
        original(self, decl, start, made_here, premise=premise)
        if rows is not None and (own or not decl.forall_vars):
            seen.setdefault(id(self), (self, set()))[1].update(
                r.id for r in rows)

    V.ContractVerifier._settle_rows = settle  # type: ignore[method-assign]
    try:
        yield seen
    finally:
        V.ContractVerifier._settle_rows = original  # type: ignore[method-assign]


def _unrecorded(source: str | Path,
                ) -> tuple[pipeline.Verified, list[tuple[str, str, int, str]]]:
    """Verify *source* (a path's imports resolve beside it) as `vera verify`
    does; the rows of settled functions no final record names, as
    (function, kind, line, text)."""
    with _settled_rows() as seen:
        verified = pipeline.verify(source, reconcile=True)
    missing = []
    for verifier, settled in seen.values():
        named = {rid for o in verifier.obligations for rid in (o.rows or ())}
        missing.extend(
            (r.fn, str(r.kind), r.content_key[3], r.content_key[2])
            for r in verifier._table.rows
            if r.id in settled and r.id not in named)
    return verified, missing


# =====================================================================
# The probe programs: each had a row no step decided
# =====================================================================

_SMALL = "type Small = { @Int | @Int.0 < 10 };\n\n"

_GO_HEAD = """\
public fn go(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
"""

#: A `match` binder in a measure: `@Option<Small>` at an opaque
#: `Option<Int>`.  Code generation evaluates no measure, so no check.
MEASURE_MATCH = _SMALL + """\
private fn mko(@Int -> @Option<Int>)
  requires(true)
  ensures(true)
  effects(pure)
{
  Some(@Int.0)
}

private fn f(@Option<Int>, @Nat -> @Int)
  requires(true)
  ensures(true)
  decreases(match @Option<Int>.0 {
    @Option<Small> -> @Nat.0
  })
  effects(pure)
{
  if @Nat.0 == 0 then {
    0
  } else {
    f(@Option<Int>.0, @Nat.0 - 1)
  }
}

""" + _GO_HEAD + """\
{
  f(mko(@Int.0), 3)
}
"""

#: A destructure's binder in a measure: `Tuple<Small, Int>` at a component
#: of an opaque `Tuple<Int, Int>`.
MEASURE_DESTRUCTURE = _SMALL + """\
private fn mk(@Int -> @Tuple<Int, Int>)
  requires(true)
  ensures(true)
  effects(pure)
{
  Tuple(@Int.0, 0)
}

private fn f(@Tuple<Int, Int>, @Nat -> @Int)
  requires(true)
  ensures(true)
  decreases({
    let Tuple<@Tuple<Small, Int>, @Int> = Tuple(@Tuple<Int, Int>.0, 0);
    @Nat.0
  })
  effects(pure)
{
  if @Nat.0 == 0 then {
    0
  } else {
    f(@Tuple<Int, Int>.0, @Nat.0 - 1)
  }
}

""" + _GO_HEAD + """\
{
  f(mk(@Int.0), 3)
}
"""

#: A measure whose binder's value is read again in the measure, at the
#: self tail call's evaluation too (`measure_call`).
MEASURE_DIFFERENTIAL = _SMALL + """\
private fn mko(@Int -> @Option<Int>)
  requires(true)
  ensures(true)
  effects(pure)
{
  Some(@Int.0)
}

private fn f(@Option<Int>, @Nat -> @Int)
  requires(true)
  ensures(true)
  decreases(match @Option<Int>.0 {
    @Option<Small> -> match @Option<Small>.0 {
      Some(@Int) -> @Nat.0 + 10 - @Int.0,
      None -> @Nat.0
    }
  })
  effects(pure)
{
  if @Nat.0 == 0 then {
    match @Option<Int>.0 {
      Some(@Int) -> @Nat.0 + 10 - @Int.0,
      None -> 0
    }
  } else {
    f(@Option<Int>.0, @Nat.0 - 1)
  }
}

""" + _GO_HEAD + """\
{
  f(mko(@Int.0), 3)
}
"""

#: A `put` clause's binder at `Tuple<Nat, Small>` over `State<Tuple<Int,
#: Int>>`: the binder's `Nat` component takes the clause's one arm, and the
#: `Small` component's row is decided by no step.
CLAUSE_NAT_SMALL = _SMALL + _GO_HEAD + """\
{
  handle[State<Tuple<Int, Int>>](@Tuple<Int, Int> = Tuple(0, 0)) {
    get(@Unit) -> { resume(@Tuple<Int, Int>.0) },
    put(@Tuple<Nat, Small>) -> { resume(()) }
  } in {
    put(Tuple(@Int.0, @Int.0));
    0
  }
}
"""

#: The same binder at a `throw` clause of `Exn<Tuple<Int, Int>>`.
EXN_NAT_SMALL = _SMALL + _GO_HEAD + """\
{
  handle[Exn<Tuple<Int, Int>>] {
    throw(@Tuple<Nat, Small>) -> {
      match @Tuple<Nat, Small>.0 {
        Tuple(@Nat, @Small) -> @Small.0
      }
    }
  } in {
    throw(Tuple(@Int.0, @Int.0))
  }
}
"""

#: The `throw` clause's binder handed to a callee that relies on it.
EXN_NAT_SMALL_CALLEE = _SMALL + """\
private fn second(@Tuple<Nat, Small> -> @Int)
  requires(true)
  ensures(@Int.result < 10)
  effects(pure)
{
  match @Tuple<Nat, Small>.0 {
    Tuple(@Nat, @Small) -> @Small.0
  }
}

""" + _GO_HEAD + """\
{
  handle[Exn<Tuple<Int, Int>>] {
    throw(@Tuple<Nat, Small>) -> { second(@Tuple<Nat, Small>.0) }
  } in {
    throw(Tuple(@Int.0, @Int.0))
  }
}
"""

#: A `get` clause's `resume(@Int.0)` at `State<NonzeroNat>`: a `nat_bind`
#: row in the clause's copy, which code generation checks.
CLAUSE_RESUMES_NAT = """\
type NonzeroNat = { @Nat | @Nat.0 != 0 };

""" + _GO_HEAD + """\
{
  handle[State<NonzeroNat>](@NonzeroNat = 1) {
    get(@Unit) -> { resume(@Int.0) },
    put(@NonzeroNat) -> { resume(()) }
  } in {
    nat_to_int(get(()))
  }
}
"""

#: A `with` update's `map_insert` value at `State<Map<Int, Pos>>`, in the
#: clause's copy, which code generation checks.
WITH_UPDATES_MAP_VALUE = """\
type Pos = { @Int | @Int.0 > 0 };

private fn opq(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Int.0
}

""" + _GO_HEAD + """\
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

PROBES = {
    "measure_match": MEASURE_MATCH,
    "measure_destructure": MEASURE_DESTRUCTURE,
    "measure_differential": MEASURE_DIFFERENTIAL,
    "clause_nat_small": CLAUSE_NAT_SMALL,
    "exn_nat_small": EXN_NAT_SMALL,
    "exn_nat_small_callee": EXN_NAT_SMALL_CALLEE,
    "clause_resumes_nat": CLAUSE_RESUMES_NAT,
    "with_updates_map_value": WITH_UPDATES_MAP_VALUE,
}


def _line_of(source: str, text: str) -> int:
    lines = [n for n, ln in enumerate(source.splitlines(), 1) if text in ln]
    assert len(lines) == 1, (text, lines)
    return lines[0]


def _records_at(verified: pipeline.Verified, line: int) -> list[tuple[str, str, str]]:
    return sorted((o.kind, o.status, o.error_code or "")
                  for o in verified.obligations if o.line == line
                  and o.kind in ("refine_bind", "nat_bind"))


def _disclosures_at(verified: pipeline.Verified, line: int) -> list[str]:
    return sorted(d.error_code for d in verified.warnings
                  if d.location.line == line)


def _codes(verified: pipeline.Verified) -> set[str]:
    return {d.error_code for d in verified.diagnostics}


# =====================================================================
# The repros: each was silent before
# =====================================================================


def _assert_disclosed(source: str, at: str) -> None:
    """The undecided row at *at* has a record, disclosed (`E506`) since no
    run-time check answers it; the program still verifies (a warning)."""
    verified, missing = _unrecorded(source)
    assert missing == [], missing
    line = _line_of(source, at)
    assert ("refine_bind", "tier3_unguarded", "E506") in _records_at(
        verified, line), _records_at(verified, line)
    assert "E506" in _disclosures_at(verified, line), sorted(_codes(verified))
    assert verified.ok, sorted(_codes(verified))


def test_repro_a_measure_match_binder_is_disclosed() -> None:
    """A `match` binder in a `decreases` measure: no record, and `vera
    verify` was clean while `go(50)` ran with `@Option<Small>` holding 50."""
    _assert_disclosed(MEASURE_MATCH, "@Option<Small> -> @Nat.0")


def test_repro_a_measure_destructure_binder_is_disclosed() -> None:
    """A destructure's binder in a `decreases` block."""
    _assert_disclosed(MEASURE_DESTRUCTURE,
                      "let Tuple<@Tuple<Small, Int>, @Int> =")


def test_repro_a_measure_binder_read_at_the_tail_call_is_disclosed() -> None:
    """A measure binder whose value the measure reads again, at the body's
    evaluation and at the self tail call's."""
    _assert_disclosed(MEASURE_DIFFERENTIAL, "@Option<Small> -> match")


def test_repro_a_clause_binder_mixing_nat_and_a_refinement_is_disclosed() -> None:
    """A `put` clause's binder at `Tuple<Nat, Small>`: the `Small`
    component's row had no record."""
    _assert_disclosed(CLAUSE_NAT_SMALL, "put(@Tuple<Nat, Small>) ->")


def test_repro_a_throw_binder_mixing_nat_and_a_refinement_is_disclosed() -> None:
    """The same binder at a `throw` clause."""
    _assert_disclosed(EXN_NAT_SMALL, "throw(@Tuple<Nat, Small>) ->")


def test_repro_a_throw_binder_handed_to_a_callee_is_disclosed() -> None:
    """The `throw` binder handed to a callee whose `ensures` relies on the
    `Small` component: the binder's row is disclosed where it is bound."""
    _assert_disclosed(EXN_NAT_SMALL_CALLEE, "throw(@Tuple<Nat, Small>) ->")


def _assert_checked(source: str, at: str, kind: str, arg: int,
                    trap: str, code: str = "") -> None:
    """The undecided row at *at* has a `tier3` record (with *code*, the
    Tier 3 note of a row the solver was asked of and did not decide), which
    claims the check code generation emits for it: no `W004`, and the check
    stops the run at *arg*."""
    verified, missing = _unrecorded(source)
    assert missing == [], missing
    line = _line_of(source, at)
    assert (kind, "tier3", code) in _records_at(verified, line), _records_at(
        verified, line)
    assert not _codes(verified) & {"W004", "E541"}, sorted(_codes(verified))
    assert verified.ok, sorted(_codes(verified))
    ran = pipeline.run(source, fn="go", args=[arg])
    assert ran.trap is not None, ran.value
    assert str(ran.trap).splitlines()[0] == trap


def test_repro_a_clause_resumes_nat_row_has_its_record() -> None:
    """A `get` clause's `resume(@Int.0)` at `State<NonzeroNat>`: its
    `nat_bind` row had no record beside the check (`W004`)."""
    _assert_checked(CLAUSE_RESUMES_NAT, "get(@Unit) -> { resume(@Int.0) }",
                    "nat_bind", -5, "Refinement violation in State get resume")


def test_repro_a_with_updates_map_value_row_has_its_record() -> None:
    """A `with` update's `map_insert` value at `State<Map<Int, Pos>>`: its
    row had no record beside the check (`W004`).  The value is written in
    place, so the solver is asked of it where it is written (#1943); an
    opaque call's result is undecided there, so its record is Tier 3 with
    its note (`E506`), and the check stops the run."""
    _assert_checked(WITH_UPDATES_MAP_VALUE, "with @Map<Int, Pos> = map_insert",
                    "refine_bind", -5,
                    "Refinement violation in map value insert", code="E506")


# =====================================================================
# The invariant, over the probes and the corpus
# =====================================================================


@pytest.mark.parametrize("name", sorted(PROBES))
def test_every_settled_row_of_a_probe_has_a_record(name: str) -> None:
    _verified, missing = _unrecorded(PROBES[name])
    assert missing == [], missing


_CORPUS = parseable(sorted(
    [*(ROOT / "examples").rglob("*.vera"),
     *(ROOT / "tests" / "conformance").rglob("*.vera")]))


@pytest.mark.parametrize(
    "path", _CORPUS,
    ids=[p.relative_to(ROOT).as_posix() for p in _CORPUS])
def test_every_settled_row_of_a_corpus_program_has_a_record(path: Path) -> None:
    # A path, not its text: the imports resolve beside it.
    _verified, missing = _unrecorded(path)
    assert missing == [], missing


def test_the_corpus_sweep_settles_rows() -> None:
    """The corpus sweep is not vacuous: a program with imports resolves
    them (given its text alone it would not, `E200`), and the instrument
    sees the rows its verifier settled."""
    path = ROOT / "tests" / "conformance" / "ch07_cross_module_contracts.vera"
    with _settled_rows() as seen:
        verified = pipeline.verify(path)
    assert verified.ok, sorted(_codes(verified))
    assert seen, "no function was settled"
    assert all(settled for _v, settled in seen.values())
