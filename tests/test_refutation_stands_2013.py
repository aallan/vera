"""The class instrument for #2013: a refutation stands.

`vera verify` verifies a program again while the set of disclosed functions
grows (`ContractVerifier._rerun_until_disclosure_settles`, and the warm
session's `VerificationSession._verify_source_fixpoint`), and a function
whose contract is refuted is disclosed, so it is verified at least twice.
The last pass's obligations are the ones reported, so a contract the first
pass refuted with a true counterexample came back undecided (E522, E524) or
demoted (E534) whenever the second pass's solver answered `unknown` or ran
out of budget.  Which of those happened depended on the declarations around
the contract and on how fast the machine was.

The refutation is kept where it is decided, at the question
(`vera.smt.RefutationStore`): a model of an earlier question's premises and
negated goal is a model of the same goal over any subset of those premises,
so a later pass asking the same goal over a subset is given the earlier
answer, status and counterexample, and the solver is not asked.  The
verifier records the obligation and its diagnostics as for any refutation.
Only a refutation the model alone decides is stored: one reached by an
unsat answer (an `assert` proved false, the second check of the
`index_bounds` and `int_overflow` two-checks, the re-ask over a stand-in)
rests on its premises and is asked again, so its verdict follows the later
pass.

The stand-in below answers a later pass's questions at the solver, BELOW
the store (`SmtContext._attempt_refutation`), and counts the questions the
store answered, so a cell that holds only by the solver's luck shows as no
hit.  The proof-shaped kinds' cells assert that the proof's own question is
asked again and its later answer decides; a family of real programs
(`PROVED_FROM_A_WITHHELD_FACT`) drives the real two-check sites with no
stand-in: the first pass proves the negation from a producer's
declared-type fact, the second withholds that fact, and the second's Tier 3
is the verdict reported.

The class is every obligation of every kind that some pass refutes.  The
dimensions:

1. the obligation kind: every kind the verifier can refute (`ensures`,
   `call_pre`, `nat_sub`, `nat_bind`, `refine_bind`, `div_zero`,
   `index_bounds`, `int_overflow`, `assert`), an operation in a refinement
   predicate, and a `Float64` remainder in an `ensures`;
2. what every question the later passes put to the solver answers, by a
   stand-in, never by a budget: undecided (`opaque`, the `Float64`
   remainder search out of rounds), a timeout (`unknown`), `disclosed`,
   `verified`, a different counterexample, and the real solver's answer;
3. the fixpoint: the cold `verify` and the warm session, compared.

Each cell asserts the reported status and diagnostic, that the store
answered, that the counterexample is the first pass's, that a later
verdict at the site is a sibling's, that no diagnostic is reported twice
and that the diagnostics reported are the last pass's own, one for one,
the `verify --json` partition read against the reported summary, that the
reconciliation join reports no E541 or W004, and that warm equals cold.

The soundness half (`test_a_later_premise_the_earlier_question_lacked_is_
asked`): every kind again, with every later question holding a premise no
earlier one held; the store must not answer, whether the premise changes
the answer or not.

What is not a cell, and why: `decreases` is never refuted (a measure the
verifier cannot prove is Tier 3, E525); `requires` is never refuted (it is
assumed; its call sites are `call_pre`); `state_decl` (E533) is decided by
comparing types, and `float_to_int_domain` (E529) by folding a constant
argument (a symbolic one is Tier 3 without a query), so neither asks the
solver anything, and every pass decides them alike.

The second part, independence of surroundings: each program of a set holding
a refutable `Float64` remainder contract (a free dividend, a free divisor,
both; in an `ensures`, a call's precondition and a refinement) gives the
same verdict, and makes the same number of solver queries for it, verified
alone, after an unrelated declaration and before one.  The remainder search
(`vera.smt.refined_check`) runs in a context of its own
(`SmtContext._refined_in_fresh_context`), so its rounds are a function of
the query.
"""
from __future__ import annotations

import contextlib
import dataclasses
from collections.abc import Callable, Iterator
from typing import Any

import pytest
import z3

from tests import pipeline
from vera.errors import Diagnostic
from vera.obligations import ProofObligation, VerificationSession
from vera.smt import Offered, Refutation, RefutationStore, SmtContext, SmtResult
from vera.verifier import ContractVerifier

pytestmark = pytest.mark.matrix(decides=[
    "vera/verifier.py",
    "vera/smt.py",
    "vera/obligations/cache.py",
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

#: The kinds whose refutation is reached by a PROOF: an unsat answer to a
#: second question (the out-of-bounds and out-of-range checks of the
#: `index_bounds` and `int_overflow` two-checks, the negation of an
#: `assert`), which is never stored, so a later pass asks it again.  Every
#: other kind's refutation is the model of its one question.
PROOF_SHAPED = frozenset({"index_bounds", "int_overflow", "assert"})

#: What every question a later pass asks the solver answers.  The first
#: four replace the solver; the last two ask it.
STANDS = ("undecided", "timeout", "disclosed", "verified")
ANSWERS = (*STANDS, "other_counterexample", "solver")

#: Each replaced answer, for the first attempt of a question and for its
#: second (`SmtContext.check_valid`, which asks again with the withheld
#: facts where there are any): `disclosed` is the second proving what the
#: first could not.
_REPLACED = {
    "undecided": ("opaque", "opaque"),
    "timeout": ("unknown", "unknown"),
    "disclosed": ("unknown", "verified"),
    "verified": ("verified", "verified"),
}

#: The codes a later pass's verdict on an undecided or demoted obligation
#: carries: none may stand beside a refutation that stood.
LATER_VERDICT_CODES = frozenset({
    "E504", "E506", "E520", "E521", "E522", "E523", "E524", "E525",
    "E532", "E534", "E535", "E544",
})


# =====================================================================
# The stand-in at the solver, below the store
# =====================================================================


@dataclasses.dataclass
class Record:
    """What the passes produced, as the stand-in saw it."""

    #: The counterexamples the first pass's questions produced.
    early: list[dict[str, str]] = dataclasses.field(default_factory=list)
    #: The counterexamples the later passes' questions produced.
    late: list[dict[str, str]] = dataclasses.field(default_factory=list)
    #: How many questions the later passes asked the solver.
    late_queries: int = 0
    #: How many questions of the later passes the store answered.
    hits: int = 0
    #: The first cold pass's diagnostics, in order.
    first_pass: list[Diagnostic] | None = None
    #: The first cold pass's obligations, in order.
    first_obligations: list[ProofObligation] | None = None
    #: The last cold pass's diagnostics, in order, as that pass made them.
    last_pass: list[Diagnostic] | None = None
    #: How many questions the stand-in replaced.
    replaced: int = 0


def _marked(ce: Any) -> Any:
    """*ce* with every value it shows marked, so a printed counterexample
    tells the later pass's apart from the first's."""
    return dataclasses.replace(
        ce, shown=tuple((n, f"{t} (later)") for n, t in ce.shown))


@contextlib.contextmanager
def later_passes_answer(
    answer: str, only: Callable[[z3.ExprRef], bool] | None = None,
) -> Iterator[Record]:
    """Every question a pass after the first asks the solver answers
    *answer* (where *only* is given, every such question whose goal it
    accepts; the rest are asked of the solver).  The store
    (`vera.smt.RefutationStore`) sits above the solver: a question it
    answers is not asked, and is counted.

    A pass after the first is one verified under a disclosed set that is not
    empty: the cold fixpoint and the warm session both start from an empty
    one, and every program here discloses the function its refutation is in.
    """
    record = Record()
    real_fresh = ContractVerifier._fresh_smt
    real_attempt = SmtContext._attempt_refutation
    real_find = RefutationStore.find
    real_all = ContractVerifier._verify_all_declarations

    def fresh(self: ContractVerifier, scope: Any) -> SmtContext:
        smt = real_fresh(self, scope)
        smt._stand_in_late = bool(self._disclosed_fns)  # type: ignore[attr-defined]
        return smt

    def attempt(self: SmtContext, goal: Any, assumptions: Any,
                **kw: Any) -> Any:
        late = getattr(self, "_stand_in_late", False)
        if late:
            record.late_queries += 1
            if answer in _REPLACED and (only is None or only(goal)):
                record.replaced += 1
                status = _REPLACED[answer][kw["offered"] is Offered.DISCLOSED]
                return SmtResult(status=status), None
        result, basis = real_attempt(self, goal, assumptions, **kw)
        if late and answer == "other_counterexample" \
                and result.counterexample is not None \
                and not result.counterexample.withheld:
            result = dataclasses.replace(
                result, counterexample=_marked(result.counterexample))
        if result.counterexample is not None:
            (record.late if late else record.early).append(
                result.counterexample.as_dict())
        return result, basis

    def find(self: RefutationStore, *a: Any, **kw: Any) -> Any:
        found = real_find(self, *a, **kw)
        if found is not None:
            record.hits += 1
        return found

    def all_declarations(self: ContractVerifier, program: Any) -> None:
        real_all(self, program)
        if record.first_pass is None:
            record.first_pass = list(self.errors)
            record.first_obligations = list(self.obligations)
        record.last_pass = list(self.errors)

    patches = [
        (ContractVerifier, "_fresh_smt", fresh),
        (SmtContext, "_attempt_refutation", attempt),
        (RefutationStore, "find", find),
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


def _run(source: str, answer: str,
         only: Callable[[z3.ExprRef], bool] | None = None) -> Outcome:
    """*source* verified cold, as `vera verify` does (the join included),
    and warm, both with the later passes answering *answer* (to the
    questions *only* accepts, where given)."""
    with later_passes_answer(answer, only) as record:
        verified = pipeline.verify(source, file=FILE, timeout_ms=BUDGET_MS,
                                   reconcile=True)
    assert verified.ran, _diag_print(list(verified.checked.diagnostics))
    result = verified.result
    reconciled = verified.reconciled
    assert reconciled is not None
    with later_passes_answer(answer, only):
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
    # Nothing is joined after the passes: the diagnostics reported are the
    # last pass's own, one for one, so none is reported twice and none a
    # single pass would make is lost.
    assert out.record.last_pass is not None
    assert _diag_print(out.diagnostics) == _diag_print(out.record.last_pass)
    _assert_partition(out.obligations, out.summary)
    _assert_partition(out.warm_obligations, out.warm_summary)
    # The join balances: no claim without a check, no check without one.
    assert not {"E541", "W004"} & set(out.reconcile_codes), out.reconcile_codes
    # Warm equals cold.
    assert _obl_print(out.warm_obligations) == _obl_print(out.obligations)
    assert _diag_print(out.warm_diagnostics) == _diag_print(out.diagnostics)


def _assert_proof_follows_the_later_pass(name: str, answer: str) -> None:
    """A refutation by proof, the later passes answering *answer* (one of
    `STANDS`): the store answers the first question, whose model it kept,
    and the proof's own question is asked again, so the verdict is the
    later answer to it: refuted where that answer proves it, Tier 3
    otherwise, as on `main`."""
    kind, code, source = PROGRAMS[name]
    out = _run(source, answer)
    first = out.record.first_pass
    assert first is not None
    # The first pass did refute it, so the cell is not vacuous.
    assert code in {d.error_code for d in first if d.severity == "error"}, \
        _diag_print(first)
    ob = _the_refuted(out.obligations, kind)
    shown = _obl_print(out.obligations), _diag_print(out.diagnostics)
    proved = answer == "verified"
    assert ob.status == ("violated" if proved else "tier3"), shown
    assert (code in {d.error_code for d in out.diagnostics}) == proved, shown
    # The store answered the first question, and the solver was asked the
    # proof's.
    assert out.record.hits > 0 and out.record.late_queries > 0, out.record
    _assert_partition_and_agreement(out)


def _assert_cell(name: str, answer: str) -> None:
    if name in PROOF_SHAPED and answer in STANDS:
        _assert_proof_follows_the_later_pass(name, answer)
        return
    kind, code, source = PROGRAMS[name]
    out = _run(source, answer)
    ob = _the_refuted(out.obligations, kind)
    shown = _obl_print(out.obligations), _diag_print(out.diagnostics)
    # Refuted, whatever the later passes answered: the store gave the later
    # pass the first pass's answer to the refuting question, and the solver
    # was not asked it.  Counted, so a cell cannot pass by the solver's luck.
    assert ob.status == "violated", shown
    assert out.record.hits > 0, (out.record, shown)
    at_site = [d for d in out.diagnostics if _site(d) == _site(ob)]
    assert code in {d.error_code for d in at_site
                    if d.severity == "error"}, shown
    # One obligation, one verdict: a later pass's verdict at the site is a
    # sibling's, one another record there carries, never this one's.
    siblings = {o.error_code for o in out.obligations
                if _site(o) == _site(ob) and o is not ob}
    assert {d.error_code for d in at_site} & LATER_VERDICT_CODES \
        <= siblings, shown
    # The counterexample is the one the first pass produced, unchanged.
    if ob.counterexample is not None:
        assert ob.counterexample in out.record.early, \
            (ob.counterexample, out.record.early)
        assert not any(v.endswith("(later)")
                       for v in ob.counterexample.values()), ob.counterexample
    # The errors the first pass gave at the site, unchanged.
    first = out.record.first_pass
    assert first is not None
    assert _diag_print([d for d in out.diagnostics if _site(d) == _site(ob)
                        and d.severity == "error"]) == \
        _diag_print([d for d in first if _site(d) == _site(ob)
                     and d.severity == "error"]), shown
    _assert_no_diagnostic_twice(out.diagnostics)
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
    """A later pass cannot prove what an earlier one refuted: its question
    holds no premise the earlier pass's did not, so it is not asked.  Only a
    stand-in could answer it `verified`; it is never consulted."""
    _assert_cell("ensures", "verified")


def test_repro_a_refuted_question_is_not_asked_again() -> None:
    """The later pass's solver would give another counterexample; it is not
    asked, and the first pass's counterexample is the one reported, so the
    message does not change from one pass to the next."""
    _assert_cell("ensures", "other_counterexample")


def test_repro_a_predicate_refuted_then_undecided_stays_refuted() -> None:
    _assert_cell("predicate", "undecided")


def test_repro_a_call_precondition_refuted_then_undecided_stays_refuted(
) -> None:
    _assert_cell("call_pre", "undecided")


def test_repro_a_call_precondition_refuted_then_timeout_keeps_its_model(
) -> None:
    """A call's precondition the solver answers `unknown` for is refused
    (E501) with no counterexample.  The question was refuted by a model in
    the first pass, so the later pass is given that answer, and the E501
    shows the first pass's counterexample."""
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


#: A measure refuted at a self tail call: the `nat_sub` record stands at
#: the written measure (4:13), its text names the call, and its E502 stands
#: at the call (7:41), beside the call's own precondition refutation.
TAIL_MEASURE = """\
public fn down(@Nat, @Nat -> @Nat)
  requires(@Nat.1 >= @Nat.0)
  ensures(true)
  decreases(@Nat.1 - @Nat.0)
  effects(pure)
{
  if @Nat.1 == @Nat.0 then { 0 } else { down(@Nat.1, @Nat.0 + 5) }
}
"""


def _assert_no_diagnostic_twice(diags: list[Diagnostic]) -> None:
    printed = _diag_print(diags)
    assert len(set(printed)) == len(printed), printed


def test_repro_one_written_obligation_is_one_record() -> None:
    """The measure's subtraction is one written obligation, and is reported
    as one record, refuted, with its E502 at the tail call, however the
    later pass answers.  A join of the passes by display text after the
    pass kept the first pass's record beside the later pass's undecided
    one, two records for one subtraction (review 4886037700)."""
    for answer in ("undecided", "timeout"):
        out = _run(TAIL_MEASURE, answer)
        subs = [o for o in out.obligations if o.kind == "nat_sub"]
        assert [o.status for o in subs] == ["violated"], \
            (answer, _obl_print(out.obligations))
        _assert_no_diagnostic_twice(out.diagnostics)
        _assert_partition_and_agreement(out)


def test_repro_a_kept_refutation_keeps_its_error_at_the_tail_call() -> None:
    """The refuted measure's E502 stands at the tail call (7:41), not at
    the record's written site, and is reported with the refutation: a join
    of a record to the diagnostics at its own location lost it when the
    later pass timed out (review 4886037740)."""
    for answer in ("undecided", "timeout"):
        out = _run(TAIL_MEASURE, answer)
        assert ("error", "E502", 7, 41) in {
            (d.severity, d.error_code, d.location.line, d.location.column)
            for d in out.diagnostics}, (answer, _diag_print(out.diagnostics))


#: A division whose divisor reads a refuted callee's result: the division
#: by zero is refuted at 15:3 by a model in every pass, and the quotient's
#: overflow at the same site is proved in the first pass from `mk`'s
#: `ensures`, which the later passes withhold.
SIBLING_AT_THE_SITE = """\
public fn mk(@Int -> @Int)
  requires(true)
  ensures(@Int.result > 0)
  effects(pure)
{
  @Int.0
}

public fn f(@Int, @Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Int = mk(@Int.0);
  @Int.1 / (@Int.0 - 1)
}
"""


def _the_quotient_overflow(goal: z3.ExprRef) -> bool:
    """The quotient's overflow question: the dividend at the minimum and
    the divisor at -1."""
    return "9223372036854775808" in goal.sexpr() \
        and "(- 1)" in goal.sexpr() and "_call_mk_" in goal.sexpr()


def test_repro_a_siblings_warning_at_the_same_site_stays() -> None:
    """One site, two obligations: the division by zero, refuted in the
    first pass and kept, and the quotient's overflow, which the later
    passes are given as proved only from the withheld fact (`disclosed`).
    The sibling's record carries E534 and its warning is reported at the
    site, beside the kept refutation's E526, each the one its own record
    carries (review 4886037716: a join after the pass dropped every
    warning of a later record's code at the site, a sibling's included)."""
    out = _run(SIBLING_AT_THE_SITE, "disclosed", _the_quotient_overflow)
    shown = _obl_print(out.obligations), _diag_print(out.diagnostics)
    # The stand-in answered the sibling's question, and the store the
    # refuted one's.
    assert out.record.replaced > 0 and out.record.hits > 0, out.record
    site = (15, 3)
    at_site = [o for o in out.obligations
               if o.fn_name == "f" and _site(o) == site]
    assert sorted((o.kind, o.status, o.error_code) for o in at_site) == [
        ("div_zero", "violated", "E526"),
        ("int_overflow", "tier3", "E534"),
    ], shown
    assert sorted((d.severity, d.error_code) for d in out.diagnostics
                  if _site(d) == site) == [
        ("error", "E526"), ("warning", "E534")], shown
    # The warning is the sibling's: it speaks of the arithmetic, not of the
    # division by zero the kept record is about.
    warning = next(d for d in out.diagnostics
                   if _site(d) == site and d.error_code == "E534")
    assert warning.description.startswith("Arithmetic in 'f'"), shown
    _assert_no_diagnostic_twice(out.diagnostics)
    _assert_partition_and_agreement(out)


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
    E507 and kept across passes (`ok: false`), true from it was Tier 1 and
    demoted.  Both are Tier 3 (E535), and the program is accepted."""
    _assert_proved_from_a_withheld_fact("assert_proved_false")
    _assert_proved_from_a_withheld_fact("assert_proved_true")


def test_repro_an_index_proved_out_of_bounds_from_a_withheld_fact() -> None:
    _assert_proved_from_a_withheld_fact("index_proved_out_of_bounds")


def test_repro_an_overflow_proved_from_a_withheld_fact() -> None:
    _assert_proved_from_a_withheld_fact("sum_proved_to_overflow")


# =====================================================================
# The store: a later premise the earlier question did not hold misses
# =====================================================================

#: What every later pass's question holds beside the premises the verifier
#: gives it: a premise no earlier question held.  `fresh_premise` is a
#: Boolean nothing constrains, so the answer is unchanged and only the
#: subset test can tell the question apart; `goal_premise` is the goal
#: itself, so the earlier model is no model of the later question.
LATER_PREMISES = ("fresh_premise", "goal_premise")


@contextlib.contextmanager
def later_questions_hold_more(premise: str) -> Iterator[Record]:
    """Every question of a pass after the first holds *premise* (one of
    `LATER_PREMISES`) beside its own, and is asked of the real solver."""
    record = Record()
    real_fresh = ContractVerifier._fresh_smt
    real_premises = SmtContext._premises
    real_attempt = SmtContext._attempt_refutation
    real_find = RefutationStore.find

    def fresh(self: ContractVerifier, scope: Any) -> SmtContext:
        smt = real_fresh(self, scope)
        smt._stand_in_late = bool(self._disclosed_fns)  # type: ignore[attr-defined]
        return smt

    @contextlib.contextmanager
    def premises(self: SmtContext, goal: Any, *a: Any,
                 **kw: Any) -> Iterator[None]:
        with real_premises(self, goal, *a, **kw):
            if getattr(self, "_stand_in_late", False):
                self.solver.add(z3.Bool("later_premise")
                                if premise == "fresh_premise" else goal)
            yield

    def attempt(self: SmtContext, *a: Any, **kw: Any) -> Any:
        if getattr(self, "_stand_in_late", False):
            record.late_queries += 1
        return real_attempt(self, *a, **kw)

    def find(self: RefutationStore, *a: Any, **kw: Any) -> Any:
        found = real_find(self, *a, **kw)
        if found is not None:
            record.hits += 1
        return found

    with pytest.MonkeyPatch.context() as mp:
        mp.setattr(ContractVerifier, "_fresh_smt", fresh)
        mp.setattr(SmtContext, "_premises", premises)
        mp.setattr(SmtContext, "_attempt_refutation", attempt)
        mp.setattr(RefutationStore, "find", find)
        yield record


@pytest.mark.parametrize("premise", LATER_PREMISES)
@pytest.mark.parametrize("name", list(PROGRAMS))
def test_a_later_premise_the_earlier_question_lacked_is_asked(
    name: str, premise: str,
) -> None:
    """The soundness half of the class: a later question holding a premise
    the earlier one did not is never answered from the store, whatever its
    answer.  With a premise that changes nothing the solver is asked and
    refutes again; with the goal as a premise the earlier model is no model,
    and the later pass's proof is the verdict."""
    kind, code, source = PROGRAMS[name]
    with later_questions_hold_more(premise) as record:
        cold = pipeline.verify(source, file=FILE, timeout_ms=BUDGET_MS)
    assert cold.ran
    ob = _the_refuted(list(cold.result.obligations), kind)
    shown = _obl_print(list(cold.result.obligations))
    assert record.hits == 0 and record.late_queries > 0, (record, shown)
    if premise == "fresh_premise":
        assert ob.status == "violated", shown
    else:
        assert ob.status == "verified", shown


# =====================================================================
# The store, unit by unit
# =====================================================================


def _asking() -> tuple[list[bool], Any]:
    """A count of the questions put to the solver (first attempts), and the
    patch that keeps it."""
    asked: list[bool] = []
    real = SmtContext._attempt_refutation

    def attempt(self: SmtContext, *a: Any, **kw: Any) -> Any:
        asked.append(True)
        return real(self, *a, **kw)

    return asked, attempt


def _in_pass(store: RefutationStore) -> SmtContext:
    smt = SmtContext(timeout_ms=BUDGET_MS)
    smt.refutations = store
    return smt


def test_the_store_answers_the_same_question_over_fewer_premises() -> None:
    x = z3.Int("x")
    store = RefutationStore()
    asked, attempt = _asking()
    with pytest.MonkeyPatch.context() as mp:
        mp.setattr(SmtContext, "_attempt_refutation", attempt)
        first = _in_pass(store).check_valid(x > 0, [x < 10, x > -5])
        assert first.status == "violated" and len(asked) == 1
        # The pass that refuted it asks again: only an earlier pass's
        # answers are read.
        assert _in_pass(store).check_valid(x > 0, [x < 10, x > -5]).status \
            == "violated" and len(asked) == 2
        store.next_pass()
        later = _in_pass(store)
        # The same question, and over a subset of its premises: the first
        # answer, the very object, and no question asked.
        assert later.check_valid(x > 0, [x < 10, x > -5]) is first
        assert later.check_valid(x > 0, [x < 10]) is first
        assert later.check_valid(x > 0, []) is first
        assert len(asked) == 2
        # A premise the first question did not hold, or another goal: asked.
        later.check_valid(x > 0, [x < 10, x > -5, x != -1])
        assert len(asked) == 3
        later.check_valid(x > 1, [x < 10])
        assert len(asked) == 4


def test_a_proof_or_an_undecided_answer_is_never_stored() -> None:
    """`unsat` and `unknown` are asked again in every pass: a proof rests
    on its premises, and an `unknown` decided nothing."""
    x = z3.Int("x")
    store = RefutationStore()
    asked, attempt = _asking()
    real_check = z3.Solver.check
    with pytest.MonkeyPatch.context() as mp:
        mp.setattr(SmtContext, "_attempt_refutation", attempt)
        assert _in_pass(store).check_valid(x > 0, [x > 5]).status == "verified"
        mp.setattr(z3.Solver, "check", lambda self, *a: z3.unknown)
        assert _in_pass(store).check_valid(x > 0, [x < 10]).status == "unknown"
        mp.setattr(z3.Solver, "check", real_check)
        store.next_pass()
        later = _in_pass(store)
        assert later.check_valid(x > 0, [x > 5]).status == "verified"
        assert later.check_valid(x > 0, [x < 10]).status == "violated"
        assert len(asked) == 4


def test_the_store_reads_scope_goal_premises_and_stand_ins() -> None:
    """`find`, directly: every part of the question must match, and every
    constant the model reads that the asking context counts a stand-in must
    be one the model was shown free at."""
    store = RefutationStore()
    answer = SmtResult(status="violated")
    shown, other = z3.Int("_opaque_1"), z3.Int("_opaque_2")
    store.add(Refutation(
        scope=b"s", goal=b"g", premises=frozenset({b"p", b"q"}),
        reads=(shown, other, z3.Int("x")), shown_free=frozenset({"_opaque_1"}),
        result=answer, pass_no=0))

    def none(_c: Any) -> bool:
        return False

    def opaque(c: Any) -> bool:
        return str(c.decl().name()).startswith("_opaque_")

    def only_shown(c: Any) -> bool:
        return c.eq(shown)

    assert store.find(b"s", b"g", frozenset({b"p"}), none) is None
    store.next_pass()
    assert store.find(b"s", b"g", frozenset({b"p"}), none) is answer
    assert store.find(b"s", b"g", frozenset({b"p"}), only_shown) is answer
    assert store.find(b"s", b"g", frozenset({b"p", b"r"}), none) is None
    assert store.find(b"s", b"h", frozenset({b"p"}), none) is None
    assert store.find(b"t", b"g", frozenset({b"p"}), none) is None
    # A stand-in the model reads and was not shown free at: the model may
    # rest on the value it chose there.
    assert store.find(b"s", b"g", frozenset({b"p"}), opaque) is None


def _context(store: RefutationStore | None,
             *stand_ins: z3.ExprRef) -> SmtContext:
    """A context in a pass of *store* (none: the store off, the oracle),
    counting *stand_ins* as stand-ins (#1696)."""
    smt = SmtContext(timeout_ms=BUDGET_MS)
    smt.refutations = store
    for term in stand_ins:
        smt._taint(term)
    return smt


def test_a_refutation_a_premise_pins_a_stand_in_for_is_not_stored() -> None:
    """The first question's refutation needs the stand-in `s` at 1, and a
    premise pins it there: the stand-in is set aside by an unsat answer,
    which fewer premises may not repeat, so nothing is stored.  The later
    question lacks the pin, its refutation rests on the value chosen for
    `s`, and its answer is the one the store-off oracle gives: undecided,
    never the first pass's `violated` (the reviewer's `kill_m3.py`)."""
    x, s = z3.Int("x"), z3.Int("_opaque_s")
    store = RefutationStore()
    first = _context(store, s).check_valid(
        x != 0, [s == 1, z3.Implies(s != 1, x != 0)])
    assert first.status == "violated"
    assert store.since(0) == ()
    store.next_pass()
    subset = [z3.Implies(s != 1, x != 0)]
    oracle = _context(None, s).check_valid(x != 0, subset)
    assert oracle.status == "opaque"
    assert _context(store, s).check_valid(x != 0, subset).status == "opaque"


def test_a_goal_proved_false_for_every_value_of_a_stand_in_is_not_stored(
) -> None:
    """The goal reads the stand-in `s`, so the first pass asks it once
    more, asserted, and that is unsat: the goal is false for every value of
    `s` under these premises, a proof (`never`), not stored.

    A later context that reads the same goal over fewer premises and does
    not count `s` a stand-in reaches the store's lookup (a goal resting on
    a stand-in where the LATER context stands blocks it, so this is the one
    way the lookup meets a `never`).  Its refutation rests on the value
    chosen for `_opaque_t`, and its answer is the oracle's, undecided."""
    x, s, t = z3.Int("x"), z3.Int("s"), z3.Int("_opaque_t")
    store = RefutationStore()
    first = _context(store, s, t).check_valid(
        x != s, [s == 0, x == 0, z3.Implies(t != 1, x != s)])
    assert first.status == "violated"
    assert store.since(0) == ()
    store.next_pass()
    subset = [z3.Implies(t != 1, x != s)]
    oracle = _context(None, t).check_valid(x != s, subset)
    assert oracle.status == "opaque"
    assert _context(store, t).check_valid(x != s, subset).status == "opaque"


def test_shown_free_names_only_the_stand_ins_a_model_showed_free() -> None:
    """`Refutation.shown_free` is the stand-ins `_chosen_for_a_stand_in`
    showed free, not every stand-in the model reads, so the lookup's own
    check refuses a model that rests on a stand-in even where the storing
    guard lets one through.  The guard is made to store the pinned outcome
    here; the entry names no stand-in free, and the later question that
    lacks the pin is asked, and is undecided as the oracle says."""
    real = SmtContext._chosen_for_a_stand_in

    def stores_pinned(self: SmtContext, *a: Any, **kw: Any) -> Any:
        found = real(self, *a, **kw)
        if isinstance(found, tuple):
            return ("free", found[1]) if found[0] == "pinned" else found
        return "free" if found == "pinned" else found

    x, s = z3.Int("x"), z3.Int("_opaque_s")
    store = RefutationStore()
    with pytest.MonkeyPatch.context() as mp:
        mp.setattr(SmtContext, "_chosen_for_a_stand_in", stores_pinned)
        first = _context(store, s).check_valid(
            x != 0, [s == 1, z3.Implies(s != 1, x != 0)])
        assert first.status == "violated"
        stored = store.since(0)
        assert [e.shown_free for e in stored] == [frozenset()], stored
        store.next_pass()
        later = _context(store, s).check_valid(
            x != 0, [z3.Implies(s != 1, x != 0)])
    assert later.status == "opaque"


def _sorted_context(store: RefutationStore | None,
                    sort: z3.SortRef) -> tuple[SmtContext, z3.ExprRef,
                                               z3.ExprRef]:
    """A context with one `Int` input and a result of *sort*."""
    from vera.types import INT
    smt = SmtContext(timeout_ms=BUDGET_MS)
    smt.refutations = store
    x = smt.declare_int("@Int.0")
    smt.declare_input("@Int.0", x, INT)
    r = z3.Const("@result", sort)
    smt._vars["@result"] = r
    smt.set_result_var(r)
    return smt, r, x


def _enumeration(name: str, *constructors: str) -> z3.DatatypeSortRef:
    made = z3.Datatype(name)
    for c in constructors:
        made.declare(c)
    return made.create()


def test_a_result_of_another_sort_with_the_same_text_misses() -> None:
    """`(= @result X)` prints alike for two datatypes that both have a
    constructor `X`.  A result of `B = X | Y | Z` refuted "X or Y"; a
    result of `A = X | Y` makes it true, and the store must not give the
    second context the first one's answer (the reviewer's
    `sort_blind.py`)."""
    a = _enumeration("A2013", "X", "Y")
    b = _enumeration("B2013", "X", "Y", "Z")
    store = RefutationStore()
    c1, r1, x1 = _sorted_context(store, b)
    first = c1.check_valid(z3.Or(r1 == b.X, r1 == b.Y), [x1 >= 0])
    assert first.status == "violated"
    store.next_pass()
    c2, r2, x2 = _sorted_context(store, a)
    goal = z3.Or(r2 == a.X, r2 == a.Y)
    assert goal.sexpr() == z3.Or(r1 == b.X, r1 == b.Y).sexpr()
    oracle, ro, xo = _sorted_context(None, a)
    assert oracle.check_valid(
        z3.Or(ro == a.X, ro == a.Y), [xo >= 0]).status == "verified"
    assert c2.check_valid(goal, [x2 >= 0]).status == "verified"


def test_a_datatype_of_the_same_name_and_other_constructors_misses() -> None:
    """Z3 keeps one datatype per name, the last declared: `D` with three
    constructors, then `D` with two (two modules or two instantiations
    naming a type alike).  The text of every question is unchanged; the
    store must miss, and the later answer is the oracle's."""
    store = RefutationStore()
    d3 = _enumeration("D2013", "X", "Y", "Z")
    c1, r1, x1 = _sorted_context(store, d3)
    assert c1.check_valid(
        z3.Or(r1 == d3.X, r1 == d3.Y), [x1 >= 0]).status == "violated"
    store.next_pass()
    d2 = _enumeration("D2013", "X", "Y")
    c2, r2, x2 = _sorted_context(store, d2)
    oracle, ro, xo = _sorted_context(None, d2)
    assert oracle.check_valid(
        z3.Or(ro == d2.X, ro == d2.Y), [xo >= 0]).status == "verified"
    assert c2.check_valid(
        z3.Or(r2 == d2.X, r2 == d2.Y), [x2 >= 0]).status == "verified"


def test_a_function_of_the_same_name_and_another_signature_misses() -> None:
    """`(g k)` prints alike for `g : Int -> Bool` over an `Int` constant and
    `g : Real -> Bool` over a `Real` one.  Another arity never prints
    alike, since an application prints every argument; another domain
    does, and the store must miss: the solver is asked again."""
    store = RefutationStore()
    asked, attempt = _asking()
    gi = z3.Function("g", z3.IntSort(), z3.BoolSort())
    gr = z3.Function("g", z3.RealSort(), z3.BoolSort())
    ki, kr = z3.Int("k"), z3.Real("k")
    assert gi(ki).sexpr() == gr(kr).sexpr()
    with pytest.MonkeyPatch.context() as mp:
        mp.setattr(SmtContext, "_attempt_refutation", attempt)
        assert _in_pass(store).check_valid(
            gi(ki), [z3.Not(gi(ki))]).status == "violated"
        store.next_pass()
        later = _in_pass(store)
        # The same signature, over the same premise: the stored answer.
        assert later.check_valid(gi(ki), [z3.Not(gi(ki))]).status \
            == "violated" and len(asked) == 1
        later.check_valid(gr(kr), [z3.Not(gr(kr))])
        assert len(asked) == 2


def test_a_replayed_slice_stores_what_it_stored_once() -> None:
    """The warm session keeps what a slice stored (`since`) and stores it
    again on a replay (`restore`), as the pass it is replayed in, and a
    question already stored is stored once."""
    store = RefutationStore()
    entry = Refutation(
        scope=b"s", goal=b"g", premises=frozenset({b"p"}), reads=(),
        shown_free=frozenset(), result=SmtResult(status="violated"),
        pass_no=0)
    mark = store.mark()
    store.add(entry)
    kept = store.since(mark)
    assert kept == (entry,)
    fresh = RefutationStore()
    fresh.next_pass()
    fresh.restore(kept)
    fresh.restore(kept)
    assert fresh.since(0) == (dataclasses.replace(entry, pass_no=1),)
    assert fresh.find(b"s", b"g", frozenset({b"p"}), bool) is None
    fresh.next_pass()
    assert fresh.find(b"s", b"g", frozenset({b"p"}), bool) is entry.result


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
