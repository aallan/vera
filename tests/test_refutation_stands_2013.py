"""The class instrument for #2013: a refutation stands.

`vera verify` verifies a program again while the set of disclosed functions
grows (`ContractVerifier._rerun_until_disclosure_settles`, and the warm
session's `VerificationSession._verify_source_fixpoint`), and a function
whose contract is refuted is disclosed, so it is verified at least twice.
The last pass's obligations were the ones reported, so a contract the first
pass refuted with a true counterexample came back undecided (E522, E524) or
demoted (E534) whenever the second pass's solver answered `unknown`, ran out
of budget, or proved it from a fact the second pass offers outside the scope
the first held it in.  Which of those happened depended on the declarations
around the contract and on how fast the machine was.

A later pass assumes no more than an earlier one on the first attempt of
each query (the disclosed set grows, and a disclosed producer's facts are
withheld, `ContractVerifier._established_facts`), so a MODEL of an earlier
pass's premises and the negated goal is one of a later pass's.  The rule
(`vera.verifier.RefutationLedger`): an obligation refuted by a model (or by
a rule that reads no premise) in any pass is reported refuted, with that
pass's counterexample and diagnostics, unless a later pass refutes it too,
and then with the later one's.  A refutation reached by a PROOF (an
`assert` proved false, the second check of the `index_bounds` and
`int_overflow` two-checks, the re-ask over a placeholder or a stand-in, a
call refused on `unknown`; `ProofObligation.refuted_by`) rests on its
premises, and a later pass that withholds one may rightly fail to prove it:
its verdict follows the last pass, as every other verdict does.  The other
direction is unchanged: a later pass may demote a proof.

The stand-in below fakes a later pass's answer at `check_valid`, so it
cannot tell a refutation by proof from one by model: it only shows that the
ledger keeps what the record says it may keep.  The cells over the
proof-shaped kinds therefore assert that the later answer is reported, and
a family of real programs (`PROVED_FROM_A_WITHHELD_FACT`) drives the real
two-check sites, with no stand-in: the first pass proves the negation from a
producer's declared-type fact, the second withholds that fact, and the
second's Tier 3 is the verdict reported.

The class is every obligation of every kind that some pass refutes.  The
dimensions:

1. the obligation kind: every kind the verifier can refute (`ensures`,
   `call_pre`, `nat_sub`, `nat_bind`, `refine_bind`, `div_zero`,
   `index_bounds`, `int_overflow`, `assert`), an operation in a refinement
   predicate, and a `Float64` remainder in an `ensures`;
2. what every query of the later passes answers, by a stand-in at the
   solver boundary (`SmtContext.check_valid`), never by a budget: undecided
   (`opaque`, the `Float64` remainder search out of rounds), a timeout
   (`unknown`), `disclosed`, `verified`, a different counterexample, and the
   real solver's answer;
3. the fixpoint: the cold `verify` and the warm session, compared.

Each cell asserts the reported status and diagnostic, that the
counterexample is one a pass produced, the `verify --json` partition, that
the reconciliation join reports no E541 or W004, and that warm equals cold.

What is not a cell, and why: `decreases` is never refuted (a measure the
verifier cannot prove is Tier 3, E525); `requires` is never refuted (it is
assumed; its call sites are `call_pre`); `state_decl` (E533) is decided by
comparing types, and `float_to_int_domain` (E529) by folding a constant
argument (a symbolic one is Tier 3 without a query), so neither asks the
solver anything a stand-in could answer, and every pass decides them alike.

One cell refutes again: a call's precondition the solver answers `unknown`
for is reported E501 with no counterexample (`SmtContext.
_check_call_preconditions`), so a timeout there is a later refutation, and
its record is the one reported.

The second part, independence of surroundings: each program of a set holding
a refutable `Float64` remainder contract (a free dividend, a free divisor,
both; in an `ensures`, a call's precondition and a refinement) gives the
same verdict, and makes the same number of solver queries for it, verified
alone, after an unrelated declaration and before one.  The remainder search
(`vera.smt.refined_check`) runs in a context of its own
(`SmtContext._check_refutation`), so its rounds are a function of the query.
"""

from __future__ import annotations

import contextlib
import dataclasses
from collections.abc import Iterator
from typing import Any

import pytest
import z3

from tests import pipeline
from vera.errors import Diagnostic, SourceLocation
from vera.obligations import ProofObligation, VerificationSession
from vera.smt import SmtContext, SmtResult
from vera.verifier import ContractVerifier

pytestmark = pytest.mark.matrix(decides=[
    "vera/verifier.py",
    "vera/smt.py",
    "vera/obligations/core.py",
    "vera/obligations/session.py",
])

FILE = "refuted.vera"

#: A budget no query here comes near: the verdicts are the stand-in's or a
#: proof's, never the clock's.
BUDGET_MS = 600_000

#: Each kind's program: one obligation the solver refutes, its kind and the
#: code of its error.
PROGRAMS: dict[str, tuple[str, str, str]] = {
    "ensures": ("ensures", "E500", """\
public fn f(@Int -> @Int)
  requires(true)
  ensures(@Int.result > 0)
  effects(pure)
{
  @Int.0
}
"""),
    "call_pre": ("call_pre", "E501", """\
public fn need(@Int -> @Int)
  requires(@Int.0 > 0)
  ensures(true)
  effects(pure)
{
  @Int.0
}

public fn f(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  need(@Int.0)
}
"""),
    "nat_sub": ("nat_sub", "E502", """\
public fn f(@Nat, @Nat -> @Nat)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Nat.1 - @Nat.0
}
"""),
    "nat_bind": ("nat_bind", "E503", """\
public fn f(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Nat = @Int.0;
  @Nat.0
}
"""),
    "refine_bind": ("refine_bind", "E505", """\
type PosInt = { @Int | @Int.0 > 0 };

public fn f(@Int -> @PosInt)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Int.0
}
"""),
    "div_zero": ("div_zero", "E526", """\
public fn f(@Int, @Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Int.1 / @Int.0
}
"""),
    "index_bounds": ("index_bounds", "E527", """\
public fn f(@Array<Int>, @Int -> @Int)
  requires(@Int.0 >= array_length(@Array<Int>.0))
  ensures(true)
  effects(pure)
{
  @Array<Int>.0[@Int.0]
}
"""),
    "int_overflow": ("int_overflow", "E528", """\
public fn f(@Int -> @Int)
  requires(@Int.0 > 9223372036854775000)
  ensures(true)
  effects(pure)
{
  @Int.0 + 1000
}
"""),
    "assert": ("assert", "E507", """\
public fn f(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  assert(@Int.0 > @Int.0);
  @Int.0
}
"""),
    "predicate": ("div_zero", "E526", """\
type Bad = { @Int | 10 / @Int.0 > 1 };

public fn f(@Bad -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Bad.0
}
"""),
    "float_rem_ensures": ("ensures", "E500", """\
public fn f(@Float64, @Float64 -> @Float64)
  requires(@Float64.0 == 2.0)
  ensures(@Float64.result == 0.5)
  effects(pure)
{
  @Float64.1 % @Float64.0
}
"""),
}

#: How each program's refutation is reached (`ProofObligation.refuted_by`):
#: the two-checks and the `assert` prove the negation, every other kind's
#: refutation is the model of its one query.
PROOF_SHAPED = frozenset({"index_bounds", "int_overflow", "assert"})

#: What every query of a later pass answers.  The first four replace the
#: solver; the last two ask it.
STANDS = ("undecided", "timeout", "disclosed", "verified")
ANSWERS = (*STANDS, "other_counterexample", "solver")

_REPLACED = {
    "undecided": "opaque",
    "timeout": "unknown",
    "disclosed": "disclosed",
    "verified": "verified",
}

#: The cells whose later answer is itself a refutation: the record and the
#: diagnostic reported are the later pass's.
LATER_REFUTES = frozenset({("call_pre", "timeout")})

#: The codes a later pass's verdict on an undecided or demoted obligation
#: carries: none may stand beside a refutation the ledger kept.
LATER_VERDICT_CODES = frozenset({
    "E504", "E506", "E520", "E521", "E522", "E523", "E524", "E525",
    "E532", "E534", "E535",
})


# =====================================================================
# The stand-in at the solver boundary
# =====================================================================


@dataclasses.dataclass
class Record:
    """What the passes produced, as the stand-in saw it."""

    #: The counterexamples the first pass's queries produced.
    early: list[dict[str, str]] = dataclasses.field(default_factory=list)
    #: The counterexamples the later passes' queries produced.
    late: list[dict[str, str]] = dataclasses.field(default_factory=list)
    #: How many queries the later passes asked.
    late_queries: int = 0
    #: The first cold pass's diagnostics, in order.
    first_pass: list[Diagnostic] | None = None
    #: The first cold pass's obligations, in order.
    first_obligations: list[ProofObligation] | None = None


def _marked(ce: Any) -> Any:
    """*ce* with every value it shows marked, so a printed counterexample
    tells the later pass's apart from the first's."""
    return dataclasses.replace(
        ce, shown=tuple((n, f"{t} (later)") for n, t in ce.shown))


@contextlib.contextmanager
def later_passes_answer(answer: str) -> Iterator[Record]:
    """Every query of every pass after the first answers *answer*.

    A pass after the first is one verified under a disclosed set that is not
    empty: the cold fixpoint and the warm session both start from an empty
    one, and every program here discloses the function its refutation is in.
    """
    record = Record()
    real_fresh = ContractVerifier._fresh_smt
    real_check = SmtContext.check_valid
    real_all = ContractVerifier._verify_all_declarations

    def fresh(self: ContractVerifier, scope: Any) -> SmtContext:
        smt = real_fresh(self, scope)
        smt._stand_in_late = bool(self._disclosed_fns)  # type: ignore[attr-defined]
        return smt

    def check(self: SmtContext, goal: Any, assumptions: Any,
              **kw: Any) -> SmtResult:
        late = getattr(self, "_stand_in_late", False)
        if late:
            record.late_queries += 1
            if answer in _REPLACED:
                return SmtResult(status=_REPLACED[answer])
        result = real_check(self, goal, assumptions, **kw)
        if late and answer == "other_counterexample" \
                and result.counterexample is not None \
                and not result.counterexample.withheld:
            result = dataclasses.replace(
                result, counterexample=_marked(result.counterexample))
        if result.counterexample is not None:
            (record.late if late else record.early).append(
                result.counterexample.as_dict())
        return result

    def all_declarations(self: ContractVerifier, program: Any) -> None:
        real_all(self, program)
        if record.first_pass is None:
            record.first_pass = list(self.errors)
            record.first_obligations = list(self.obligations)

    patches = [
        (ContractVerifier, "_fresh_smt", fresh),
        (SmtContext, "check_valid", check),
        (ContractVerifier, "_verify_all_declarations", all_declarations),
    ]
    with pytest.MonkeyPatch.context() as mp:
        for owner, name, value in patches:
            mp.setattr(owner, name, value)
        yield record


# =====================================================================
# Reading a result
# =====================================================================


def _site(x: ProofObligation | Diagnostic) -> tuple[int, int]:
    if isinstance(x, Diagnostic):
        return (x.location.line, x.location.column)
    return (x.line, x.column)


def _diag_print(diags: list[Diagnostic]) -> list[tuple[str, str, str, int, int]]:
    return [(d.severity, d.error_code, d.description,
             d.location.line, d.location.column) for d in diags]


def _obl_print(obls: list[ProofObligation]) -> list[tuple[Any, ...]]:
    return [(o.fn_name, o.kind, o.status, o.error_code, o.expr_text,
             o.line, o.column, sorted((o.counterexample or {}).items()))
            for o in obls]


def _the_refuted(obls: list[ProofObligation], kind: str,
                 fn: str | None = None) -> ProofObligation:
    """The one obligation of *kind* (of the function *fn*, where given) the
    program's error is about."""
    found = [o for o in obls
             if o.kind == kind and fn in (None, o.fn_name)]
    assert len(found) == 1, _obl_print(obls)
    return found[0]


@dataclasses.dataclass
class Outcome:
    obligations: list[ProofObligation]
    diagnostics: list[Diagnostic]
    reconcile_codes: list[str]
    record: Record
    warm_obligations: list[ProofObligation]
    warm_diagnostics: list[Diagnostic]
    #: The summaries each path REPORTED, not recomputed here.
    summary: Any
    warm_summary: Any


def _run(source: str, answer: str) -> Outcome:
    """*source* verified cold, as `vera verify` does (the join included),
    and warm, both with the later passes answering *answer*."""
    with later_passes_answer(answer) as record:
        verified = pipeline.verify(source, file=FILE, timeout_ms=BUDGET_MS,
                                   reconcile=True)
    assert verified.ran, _diag_print(list(verified.checked.diagnostics))
    result = verified.result
    reconciled = verified.reconciled
    assert reconciled is not None
    with later_passes_answer(answer):
        warm = VerificationSession(timeout_ms=BUDGET_MS).verify_source(
            source, file=FILE)
    return Outcome(
        obligations=list(result.obligations),
        diagnostics=list(result.diagnostics),
        reconcile_codes=[d.error_code for d in reconciled.diagnostics],
        record=record,
        warm_obligations=list(warm.obligations),
        warm_diagnostics=list(warm.verify_diagnostics),
        summary=result.summary,
        warm_summary=warm.summary,
    )


def _assert_partition(obligations: list[ProofObligation],
                      summary: Any) -> None:
    """The `verify --json` partition (CLAUDE.md § JSON diagnostics), read
    against the summary the path REPORTED: its counts are the statuses'."""
    statuses = [o.status for o in obligations]
    tier1 = statuses.count("verified")
    tier3 = statuses.count("tier3") + statuses.count("timeout")
    assert (summary.tier1_verified, summary.tier3_runtime) == (tier1, tier3), \
        (summary, statuses)
    assert summary.total == summary.tier1_verified + summary.tier3_runtime, \
        summary
    assert len(statuses) == summary.total + statuses.count("violated") \
        + statuses.count("tier3_unguarded"), (summary, statuses)


def _assert_partition_and_agreement(out: Outcome) -> None:
    _assert_partition(out.obligations, out.summary)
    _assert_partition(out.warm_obligations, out.warm_summary)
    # The join balances: no claim without a check, no check without one.
    assert not {"E541", "W004"} & set(out.reconcile_codes), out.reconcile_codes
    # Warm equals cold.
    assert _obl_print(out.warm_obligations) == _obl_print(out.obligations)
    assert _diag_print(out.warm_diagnostics) == _diag_print(out.diagnostics)


def _assert_later_answer_reported(name: str, answer: str) -> None:
    """A refutation by proof, the later passes answering *answer* (one of
    `STANDS`): the later answer is the verdict, as on `main`."""
    kind, code, source = PROGRAMS[name]
    out = _run(source, answer)
    first = out.record.first_pass
    assert first is not None
    # The first pass did refute it, so the cell is not vacuous.
    assert code in {d.error_code for d in first if d.severity == "error"}, \
        _diag_print(first)
    ob = _the_refuted(out.obligations, kind)
    shown = _obl_print(out.obligations), _diag_print(out.diagnostics)
    assert ob.status != "violated", shown
    assert (ob.status == "verified") == (answer == "verified"), shown
    assert code not in {d.error_code for d in out.diagnostics}, shown
    assert out.record.late_queries > 0
    _assert_partition_and_agreement(out)


def _assert_cell(name: str, answer: str) -> None:
    if name in PROOF_SHAPED and answer in STANDS:
        _assert_later_answer_reported(name, answer)
        return
    kind, code, source = PROGRAMS[name]
    out = _run(source, answer)
    ob = _the_refuted(out.obligations, kind)
    shown = _obl_print(out.obligations), _diag_print(out.diagnostics)
    # Refuted, whatever the later passes answered.
    assert ob.status == "violated", shown
    later = answer in ("other_counterexample", "solver") \
        or (name, answer) in LATER_REFUTES
    # How it was reached, as the site that recorded it says.
    assert ob.refuted_by == ("proof" if name in PROOF_SHAPED
                             or (name, answer) in LATER_REFUTES
                             else "model"), (ob.refuted_by, shown)
    at_site = [d for d in out.diagnostics if _site(d) == _site(ob)]
    assert code in {d.error_code for d in at_site
                    if d.severity == "error"}, shown
    # One obligation, one verdict: nothing a later pass said of it stays.
    assert not {d.error_code for d in at_site} & LATER_VERDICT_CODES, shown
    # The counterexample is one a pass produced: the first pass's where
    # the refutation stood, the later pass's where it refuted again.
    if ob.counterexample is not None:
        produced = out.record.late if later else out.record.early
        assert ob.counterexample in produced, (ob.counterexample, produced)
    if answer == "other_counterexample" and out.record.late:
        assert any(v.endswith("(later)")
                   for v in ob.counterexample.values()), ob.counterexample  # type: ignore[union-attr]
    if answer in STANDS and not later:
        # The diagnostics the first pass gave at the site, unchanged.
        first = out.record.first_pass
        assert first is not None
        assert _diag_print([d for d in out.diagnostics
                            if _site(d) == _site(ob)]) == \
            _diag_print([d for d in first if _site(d) == _site(ob)])
    if answer in STANDS:
        # The stand-in was asked: a later pass ran.
        assert out.record.late_queries > 0
    _assert_partition_and_agreement(out)


@pytest.mark.parametrize("answer", ANSWERS)
@pytest.mark.parametrize("name", list(PROGRAMS))
def test_a_refutation_stands(name: str, answer: str) -> None:
    _assert_cell(name, answer)


# =====================================================================
# The edges, unparametrised: every pull request runs them
# =====================================================================


def test_repro_refuted_then_undecided_stays_refuted() -> None:
    _assert_cell("ensures", "undecided")


def test_repro_refuted_then_timeout_stays_refuted() -> None:
    _assert_cell("ensures", "timeout")


def test_repro_refuted_then_disclosed_stays_refuted() -> None:
    _assert_cell("ensures", "disclosed")


def test_repro_refuted_then_verified_stays_refuted() -> None:
    """A later pass cannot prove what an earlier one refuted: its first
    attempt holds no premise the earlier pass did not.  Only a stand-in
    reaches this; where it does, the refutation stands."""
    _assert_cell("ensures", "verified")


def test_repro_refuted_twice_reports_the_later_counterexample() -> None:
    _assert_cell("ensures", "other_counterexample")


def test_repro_a_predicate_refuted_then_undecided_stays_refuted() -> None:
    _assert_cell("predicate", "undecided")


def test_repro_a_call_precondition_refuted_then_undecided_stays_refuted(
) -> None:
    _assert_cell("call_pre", "undecided")


def test_repro_a_call_precondition_timeout_is_a_later_refutation() -> None:
    _assert_cell("call_pre", "timeout")


ISSUE_F = PROGRAMS["float_rem_ensures"][2]

ISSUE_G = """\
public fn g(@Int, @Int -> @Int)
  requires(@Int.0 != 0)
  ensures(true)
  effects(pure)
{
  @Int.1 % @Int.0
}

"""


@pytest.mark.parametrize("source", [ISSUE_F, ISSUE_G + ISSUE_F],
                         ids=["f", "g_before_f"])
def test_repro_the_issue_programs_stay_refuted(source: str) -> None:
    """The issue's two files, the second pass's remainder search out of
    rounds: E500, where `main` reported E522."""
    out = _run(source, "undecided")
    ob = _the_refuted(out.obligations, "ensures", "f")
    assert ob.status == "violated", _obl_print(out.obligations)
    codes = {d.error_code for d in out.diagnostics}
    assert "E500" in codes and "E522" not in codes, codes


# =====================================================================
# A refutation by proof, from a fact a later pass withholds: no stand-in
# =====================================================================

#: A producer whose `nat_bind` row has no check (E504), so it is disclosed
#: and a later pass withholds the `>= 0` its result's payload declares
#: (#1403's shape).
_UNESTABLISHED_NAT = """\
private fn mk(@Int -> @Option<Nat>)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @String = string_slice("ab", apply_fn(fn(@Int -> @Int) effects(pure) { @Int.0 }, @Int.0), 1);
  int_to_nat(@Int.0)
}

public fn use_it(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Option<Nat> = mk(@Int.0);
  match @Option<Nat>.0 {
    Some(@Nat) -> { BODY },
    None -> 0
  }
}
"""

#: Each program's kind, the first pass's verdict on it (the code it refuted
#: with, or "" where it proved it), and the payload's use.  Every later
#: verdict is Tier 3: without the payload's `>= 0` neither side is provable.
PROVED_FROM_A_WITHHELD_FACT: dict[str, tuple[str, str, str]] = {
    "assert_proved_false": (
        "assert", "E507", "assert(nat_to_int(@Nat.0) < 0); 1"),
    "assert_proved_true": (
        "assert", "", "assert(nat_to_int(@Nat.0) >= 0); 1"),
    "index_proved_out_of_bounds": (
        "index_bounds", "E527", "[1, 2, 3][-1 - nat_to_int(@Nat.0)]"),
    "sum_proved_to_overflow": (
        "int_overflow", "E528",
        "(nat_to_int(@Nat.0) + 1) + 9223372036854775807"),
}


def _assert_proved_from_a_withheld_fact(name: str) -> None:
    """The first pass decides the row by a proof from the payload's fact;
    the second withholds the fact and cannot.  The second's Tier 3 is the
    verdict, cold and warm alike: the program can run with the producer's
    unchecked narrowing handing back a negative payload, so neither "the
    assertion never holds" nor "always holds" is a fact of it."""
    kind, first_code, body = PROVED_FROM_A_WITHHELD_FACT[name]
    source = _UNESTABLISHED_NAT.replace("BODY", body)
    out = _run(source, "solver")
    first = out.record.first_pass
    assert first is not None
    shown = _obl_print(out.obligations), _diag_print(out.diagnostics)
    first_errors = {d.error_code for d in first if d.severity == "error"}
    first_rows = [o for o in out.record.first_obligations or ()
                  if o.fn_name == "use_it" and o.kind == kind]
    # The first pass DECIDED the row, by a proof from the payload's fact:
    # refuted where it has a code, proved where it has none, so the Tier 3
    # below is a demotion and not the first pass's own answer.
    if first_code:
        assert ("violated", first_code) in {
            (o.status, o.error_code) for o in first_rows}, \
            _obl_print(first_rows)
    else:
        assert first_rows and all(o.status == "verified"
                                  for o in first_rows), _obl_print(first_rows)
    if first_code:
        assert first_code in first_errors, _diag_print(first)
    else:
        assert not first_errors, _diag_print(first)
    # The producer is disclosed, so the fact is withheld after the first pass.
    assert ("nat_bind", "tier3_unguarded") in {
        (o.kind, o.status) for o in out.obligations if o.fn_name == "mk"}, shown
    rows = [o for o in out.obligations
            if o.fn_name == "use_it" and o.kind == kind]
    assert rows and all(o.status == "tier3" for o in rows), shown
    assert not [d for d in out.diagnostics if d.severity == "error"], shown
    if kind == "assert":
        assert {o.error_code for o in rows} == {"E535"}, shown
    _assert_partition_and_agreement(out)


@pytest.mark.parametrize("name", list(PROVED_FROM_A_WITHHELD_FACT))
def test_a_proof_from_a_withheld_fact_follows_the_later_pass(
    name: str,
) -> None:
    _assert_proved_from_a_withheld_fact(name)


def test_repro_an_assert_proved_false_from_a_withheld_fact_is_tier3() -> None:
    """Both polarities, as #1403's test: false from the withheld fact was
    E507 and kept by the ledger (`ok: false`), true from it was Tier 1 and
    demoted.  Both are Tier 3 (E535), and the program is accepted."""
    _assert_proved_from_a_withheld_fact("assert_proved_false")
    _assert_proved_from_a_withheld_fact("assert_proved_true")


def test_repro_an_index_proved_out_of_bounds_from_a_withheld_fact() -> None:
    _assert_proved_from_a_withheld_fact("index_proved_out_of_bounds")


def test_repro_an_overflow_proved_from_a_withheld_fact() -> None:
    _assert_proved_from_a_withheld_fact("sum_proved_to_overflow")


# =====================================================================
# The ledger, on records built by hand: the join's edges
# =====================================================================


def _ob(status: str, *, code: str = "", line: int = 3, column: int = 3,
        kind: str = "ensures", ce: dict[str, str] | None = None,
        by: str | None = None,
        ) -> ProofObligation:
    """A record; a refutation is by model unless *by* says otherwise."""
    return ProofObligation(
        fn_name="f", kind=kind, expr_text="x > 0", status=status,  # type: ignore[arg-type]
        line=line, column=column, error_code=code, counterexample=ce,
        file=FILE, refuted_by=(by if by is not None  # type: ignore[arg-type]
                               else "model" if status == "violated" else ""))


def _diag(code: str, severity: str, *, line: int = 3, column: int = 3,
          text: str = "") -> Diagnostic:
    return Diagnostic(
        description=text or code, location=SourceLocation(FILE, line, column),
        severity=severity, error_code=code)


def _ledger() -> Any:
    from vera.verifier import RefutationLedger
    return RefutationLedger()


def test_repro_a_refutation_missing_from_the_last_pass_is_kept() -> None:
    ledger = _ledger()
    refuted, error = _ob("violated", ce={"x": "-1"}), _diag("E500", "error")
    other = _ob("verified", line=9, kind="div_zero")
    ledger.settle([refuted, other], [error])
    obls, diags = ledger.settle([other], [])
    assert obls == [other, refuted]
    assert diags == [error]


def test_repro_the_later_verdict_is_replaced_in_place() -> None:
    ledger = _ledger()
    first = _ob("violated", ce={"x": "-1"})
    error = _diag("E500", "error", text="refuted at x = -1")
    ledger.settle([first], [error])
    before, after = _diag("W003", "warning", line=1), _diag(
        "E100", "warning", line=20)
    later = _ob("tier3", code="E522")
    note = _diag("E522", "warning")
    obls, diags = ledger.settle([later], [before, note, after])
    assert obls == [first]
    assert diags == [before, error, after]


def test_repro_a_later_refutation_replaces_the_earlier() -> None:
    ledger = _ledger()
    ledger.settle([_ob("violated", ce={"x": "-1"})],
                  [_diag("E500", "error", text="x = -1")])
    second = _ob("violated", ce={"x": "-2"})
    error = _diag("E500", "error", text="x = -2")
    assert ledger.settle([second], [error]) == ([second], [error])
    # ... and a third pass that does not refute it keeps the second's.
    obls, diags = ledger.settle([_ob("timeout", code="E524")],
                                [_diag("E524", "warning")])
    assert obls == [second] and diags == [error]


def test_repro_a_shared_site_drops_only_the_later_verdicts_own_code() -> None:
    """Two obligations at one site: which diagnostic belongs to which is
    known only by code, so the later verdict's own code is dropped and the
    other obligation's diagnostics stay."""
    ledger = _ledger()
    refuted = _ob("violated", kind="div_zero", code="E526")
    error = _diag("E526", "error")
    partner = _ob("tier3", kind="int_overflow")
    ledger.settle([refuted, partner], [error])
    later = _ob("tier3", kind="div_zero", code="E522")
    partner_now = _ob("tier3", kind="int_overflow", code="E534")
    mine, theirs = _diag("E522", "warning"), _diag("E534", "warning")
    obls, diags = ledger.settle([later, partner_now], [mine, theirs])
    assert obls == [refuted, partner_now]
    assert diags == [error, theirs]


def test_repro_a_verified_then_unknown_is_demoted() -> None:
    """The other direction is untouched: a proof a later pass does not
    reproduce is not kept."""
    ledger = _ledger()
    ledger.settle([_ob("verified")], [])
    later, note = _ob("timeout", code="E524"), _diag("E524", "warning")
    assert ledger.settle([later], [note]) == ([later], [note])


def test_repro_a_refutation_by_proof_follows_the_later_pass() -> None:
    """A refutation reached by a proof rests on its premises; a later pass
    that holds fewer may not repeat it, and its answer is reported."""
    ledger = _ledger()
    ledger.settle([_ob("violated", kind="assert", code="E507", by="proof")],
                  [_diag("E507", "error")])
    later = _ob("tier3", kind="assert", code="E535")
    note = _diag("E535", "warning")
    assert ledger.settle([later], [note]) == ([later], [note])
    # Nor is one missing from the later pass's stream brought back.
    ledger = _ledger()
    ledger.settle([_ob("violated", kind="assert", code="E507", by="proof")],
                  [_diag("E507", "error")])
    assert ledger.settle([], []) == ([], [])


def test_repro_a_rule_refutation_stands() -> None:
    """A refutation decided with no premise (`state_decl`, a literal's
    domain) no pass can withdraw."""
    ledger = _ledger()
    refuted = _ob("violated", kind="state_decl", code="E533", by="rule")
    error = _diag("E533", "error")
    ledger.settle([refuted], [error])
    assert ledger.settle([], []) == ([refuted], [error])


def test_repro_a_later_proof_does_not_displace_an_earlier_model() -> None:
    """Refuted by a model, then by a proof, then undecided: the proof is
    reported while it stands, and the model, which holds under the fewer
    premises of every later pass, is what is kept after it."""
    ledger = _ledger()
    model = _ob("violated", ce={"x": "-1"})
    model_error = _diag("E500", "error", text="x = -1")
    ledger.settle([model], [model_error])
    proof = _ob("violated", ce={"x": "-2"}, by="proof")
    proof_error = _diag("E500", "error", text="x = -2")
    assert ledger.settle([proof], [proof_error]) == ([proof], [proof_error])
    obls, diags = ledger.settle([_ob("timeout", code="E524")],
                                [_diag("E524", "warning")])
    assert obls == [model] and diags == [model_error]


# =====================================================================
# Independence of surroundings
# =====================================================================

#: Programs holding a refutable `Float64` remainder contract, the function
#: under test named `f`, and the kind and code of its refutation.
FLOAT_REM: dict[str, tuple[str, str, str]] = {
    "free_dividend_ensures": ("ensures", "E500", ISSUE_F),
    "free_divisor_ensures": ("ensures", "E500", """\
public fn f(@Float64, @Float64 -> @Float64)
  requires(@Float64.1 == 7.0 && (@Float64.0 == 2.0 || @Float64.0 == 4.0))
  ensures(@Float64.result == 1.0)
  effects(pure)
{
  @Float64.1 % @Float64.0
}
"""),
    "both_free_ensures": ("ensures", "E500", """\
public fn f(@Float64, @Float64 -> @Float64)
  requires((@Float64.0 == 2.0 || @Float64.0 == 4.0) && @Float64.1 >= 4.0 && @Float64.1 <= 8.0)
  ensures(@Float64.result == 0.0)
  effects(pure)
{
  @Float64.1 % @Float64.0
}
"""),
    "call_precondition": ("call_pre", "E501", """\
public fn need(@Float64 -> @Float64)
  requires(@Float64.0 == 0.5)
  ensures(true)
  effects(pure)
{
  @Float64.0
}

public fn f(@Float64, @Float64 -> @Float64)
  requires(@Float64.0 == 2.0)
  ensures(true)
  effects(pure)
{
  need(@Float64.1 % @Float64.0)
}
"""),
    "refinement": ("refine_bind", "E505", """\
type Half = { @Float64 | @Float64.0 == 0.5 };

public fn f(@Float64, @Float64 -> @Half)
  requires(@Float64.0 == 2.0)
  ensures(true)
  effects(pure)
{
  @Float64.1 % @Float64.0
}
"""),
}

UNRELATED = """\
public fn h(@Int, @Int -> @Int)
  requires(@Int.0 != 0)
  ensures(true)
  effects(pure)
{
  @Int.1 % @Int.0
}
"""

PLACEMENTS = ("alone", "after_another", "before_another")


def _placed(source: str, placement: str) -> str:
    if placement == "alone":
        return source
    if placement == "after_another":
        return UNRELATED + "\n" + source
    return source + "\n" + UNRELATED


@dataclasses.dataclass(frozen=True)
class PassOfF:
    """One pass's verification of `f`, as the instrument saw it."""

    #: The solver checks each `Float64` remainder search (`refined_check`)
    #: verifying `f` made, one entry per search, in order: its rounds.
    rounds: tuple[int, ...]
    #: The status and code of `f`'s obligation of the named kind.
    verdict: tuple[str, str]


def _verdict_by_pass(
    source: str, kind: str,
) -> tuple[tuple[PassOfF, ...], tuple[str, str, str]]:
    """Each pass's remainder-search rounds and verdict on `f`'s obligation of
    *kind*, and the reported verdict on it: its status, its code, and the
    code of the error located at it."""
    from vera import smt as smt_module
    real_solver_check = z3.Solver.check
    real_refined = smt_module.refined_check
    real_verify_fn = ContractVerifier._verify_fn
    inside_f = [False]
    searching: list[int] = []
    rounds: list[int] = []
    passes: list[PassOfF] = []

    def solver_check(self: z3.Solver, *a: Any) -> Any:
        if searching:
            searching[-1] += 1
        return real_solver_check(self, *a)

    def refined(solver: Any, result: Any, *a: Any, **kw: Any) -> Any:
        searching.append(0)
        try:
            return real_refined(solver, result, *a, **kw)
        finally:
            made = searching.pop()
            if inside_f[0]:
                rounds.append(made)

    def verify_fn(self: ContractVerifier, decl: Any, *a: Any,
                  **kw: Any) -> Any:
        if decl.name != "f" or inside_f[0]:
            return real_verify_fn(self, decl, *a, **kw)
        inside_f[0] = True
        rounds.clear()
        start = len(self.obligations)
        try:
            return real_verify_fn(self, decl, *a, **kw)
        finally:
            inside_f[0] = False
            mine = [o for o in self.obligations[start:]
                    if o.fn_name == "f" and o.kind == kind]
            assert len(mine) == 1, _obl_print(self.obligations[start:])
            passes.append(PassOfF(tuple(rounds),
                                  (mine[0].status, mine[0].error_code)))

    with pytest.MonkeyPatch.context() as mp:
        mp.setattr(z3.Solver, "check", solver_check)
        mp.setattr(smt_module, "refined_check", refined)
        mp.setattr(ContractVerifier, "_verify_fn", verify_fn)
        verified = pipeline.verify(source, file=FILE, timeout_ms=BUDGET_MS)
    ob = _the_refuted(list(verified.result.obligations), kind, "f")
    own = [d.error_code for d in verified.result.diagnostics
           if d.severity == "error" and _site(d) == _site(ob)]
    return tuple(passes), (ob.status, ob.error_code, ",".join(sorted(own)))


@pytest.mark.parametrize("name", list(FLOAT_REM))
def test_a_float_remainder_verdict_is_independent_of_its_surroundings(
    name: str,
) -> None:
    """Every placement takes the same rounds in every pass and reaches the
    same verdict in each, and the verdict reported on the named obligation
    is the first pass's, with its own error at it."""
    kind, code, source = FLOAT_REM[name]
    seen = {p: _verdict_by_pass(_placed(source, p), kind) for p in PLACEMENTS}
    assert len(set(seen.values())) == 1, seen
    passes, (status, own_code, located) = seen["alone"]
    assert passes and any(passes[0].rounds), seen
    assert passes[0].verdict == (status, own_code), seen
    assert status == "violated" and located == code, seen
