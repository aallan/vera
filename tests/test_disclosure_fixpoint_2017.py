"""#2017: the disclosure fixpoint is derived once, for `vera verify` and the
language server alike.

`vera verify` (`ContractVerifier._rerun_until_disclosure_settles`) and the
warm session `vera lsp` serves (`VerificationSession._verify_source_fixpoint`)
each set by hand what a later pass verified under.  The cold loop set the
disclosed set and each disclosed function's reason (`_unestablished`), the
warm loop the set alone, so a demotion that rests on a refuted fact read
"a fact this run proved FALSE" from the command line and "a fact this run
could neither prove nor guard" from the language server.  Both loops now
take the next pass's context from one function (`DisclosureFixpoint`) and set
it by one setter (`PassContext.apply`).

The same function grows the disclosed set rather than replacing it, so a
function a pass found unestablished stays disclosed when a later pass
happens to establish it: a later pass never assumes more than an earlier.

The corpus-wide differential is `tests/test_obligations.py::
TestDifferentialOracle` (descriptions and codes); the refutation cells of
`tests/test_refutation_stands_2013.py` compare warm and cold the same way.
"""

from __future__ import annotations

from collections.abc import Iterator
from contextlib import contextmanager
from pathlib import Path
from typing import Any

import pytest

from tests import pipeline
from vera.errors import Diagnostic
from vera.obligations import ProofObligation, VerificationSession
from vera.smt import SmtContext, SmtResult
from vera.verifier import ContractVerifier, DisclosureFixpoint, PassContext

FILE = "fixpoint.vera"

ISSUE_2017 = """\
type PosInt = { @Int | @Int.0 > 0 };

public fn mk(@PosInt -> @Option<PosInt>)
  requires(true)
  ensures(true)
  effects(pure)
{
  Some(@PosInt.0 - 1)
}

public fn g(@Int -> @Int)
  requires(true)
  ensures(@Int.result > 0)
  effects(pure)
{
  match mk(@Int.0) {
    Some(@PosInt) -> @PosInt.0,
    None -> 1
  }
}
"""


def _diags(ds: list[Diagnostic]) -> list[tuple[str, str, int, int, str]]:
    return [(d.severity, d.error_code, d.location.line, d.location.column,
             d.description) for d in ds]


def _obls(os: list[ProofObligation]) -> list[tuple[str, str, str, str, int]]:
    return [(o.fn_name, o.kind, o.status, o.error_code, o.line) for o in os]


def _cold_and_warm(source: str) -> tuple[Any, Any]:
    cold = pipeline.verify(source, file=FILE).result
    warm = VerificationSession().verify_source(source, file=FILE)
    return cold, warm


def test_repro_the_issue_program_reads_the_same_cold_and_warm() -> None:
    """The issue's program: `mk`'s narrowing is refuted (E505), so `g`'s
    postcondition, which holds only from `mk`'s declared `PosInt`, is E534,
    and both paths say the fact was proved false."""
    cold, warm = _cold_and_warm(ISSUE_2017)
    assert _diags(warm.verify_diagnostics) == _diags(cold.diagnostics)
    assert _obls(warm.obligations) == _obls(cold.obligations)
    demoted = [d for d in cold.diagnostics if d.error_code == "E534"]
    assert demoted and all("proved FALSE" in d.description
                           for d in demoted), _diags(cold.diagnostics)


# =====================================================================
# The disclosed set grows: a function stays disclosed
# =====================================================================

#: The issue's program with `mk`'s narrowing made provable (`+ 1`), and
#: `g`'s argument a `PosInt`, so `g` owes nothing of its own: only the
#: stand-in below keeps `mk` from being proved, and only in the first pass.
GROWS = (ISSUE_2017
         .replace("Some(@PosInt.0 - 1)", "Some(@PosInt.0 + 1)")
         .replace("public fn g(@Int -> @Int)", "public fn g(@PosInt -> @Int)")
         .replace("match mk(@Int.0)", "match mk(@PosInt.0)"))


@contextmanager
def first_pass_refutes_mk() -> Iterator[list[frozenset[str]]]:
    """Every query verifying `mk` in the first pass (the one run under an
    empty disclosed set) answers `violated` at `check_valid`, above the
    #2013 store, so no later pass is given that answer (as a refutation by
    proof is not); every other query is the solver's.  Yields the
    disclosed set each pass verifying `g` ran under.

    A refutation, not a timeout: a timeout at `mk`'s narrowing is Tier 3
    behind the constructor's guard, which discloses nothing, and a
    timed-out `ensures` discloses its function but withholds no fact a
    caller reads (the callee's return check guards it).  A refutation by
    proof that a later pass does not repeat is the same shape: unestablished
    in one pass, established in the next."""
    real_verify_fn = ContractVerifier._verify_fn
    real_check = SmtContext.check_valid
    current: list[tuple[str, bool]] = []
    passes: list[frozenset[str]] = []

    def verify_fn(self: ContractVerifier, decl: Any, *a: Any,
                  **kw: Any) -> Any:
        if decl.name == "g":
            passes.append(self._disclosed_fns)
        current.append((decl.name, not self._disclosed_fns))
        try:
            return real_verify_fn(self, decl, *a, **kw)
        finally:
            current.pop()

    def check(self: SmtContext, goal: Any, assumptions: Any,
              **kw: Any) -> SmtResult:
        if current and current[-1] == ("mk", True):
            return SmtResult(status="violated")
        return real_check(self, goal, assumptions, **kw)

    with pytest.MonkeyPatch.context() as mp:
        mp.setattr(ContractVerifier, "_verify_fn", verify_fn)
        mp.setattr(SmtContext, "check_valid", check)
        yield passes


def test_repro_a_function_once_disclosed_stays_disclosed() -> None:
    """Pass 1: `mk`'s narrowing is refuted (disclosed).  Pass 2, under
    `{mk}`: `mk` proves, and `g`, whose postcondition holds only from
    `mk`'s `PosInt`, is demoted (E534) and disclosed.  Replacing the set,
    pass 3 ran under `{g}` alone, handed `mk`'s fact back, and proved `g`
    at Tier 1: a later pass assuming more than an earlier one.  Grown, pass
    3 runs under `{mk, g}`, and `g` stays demoted, cold and warm alike."""
    with first_pass_refutes_mk() as passes:
        cold = pipeline.verify(GROWS, file=FILE).result
    assert passes == [frozenset(), frozenset({"mk"}),
                      frozenset({"mk", "g"})], passes
    g_ensures = [o for o in cold.obligations
                 if o.fn_name == "g" and o.kind == "ensures"]
    assert [(o.status, o.error_code) for o in g_ensures] == \
        [("tier3", "E534")], _obls(cold.obligations)
    with first_pass_refutes_mk():
        warm = VerificationSession().verify_source(GROWS, file=FILE)
    assert _diags(warm.verify_diagnostics) == _diags(cold.diagnostics)
    assert _obls(warm.obligations) == _obls(cold.obligations)


#: The issue's program with `mk` owing a postcondition, so the stand-in
#: below can leave it undecided in the first pass.
CLIMBS = ISSUE_2017.replace(
    "public fn mk(@PosInt -> @Option<PosInt>)\n  requires(true)\n"
    "  ensures(true)",
    "public fn mk(@PosInt -> @Option<PosInt>)\n  requires(true)\n"
    "  ensures(@PosInt.0 > 0)")


@contextmanager
def first_pass_undecided() -> Iterator[list[PassContext]]:
    """Every query of the first pass (the one under an empty disclosed set)
    answers `unknown`; every later query is the solver's.  Yields the
    context each pass ran under."""
    real_fresh = ContractVerifier._fresh_smt
    real_check = SmtContext.check_valid
    real_apply = PassContext.apply
    contexts: list[PassContext] = []

    def fresh(self: ContractVerifier, scope: Any) -> SmtContext:
        smt = real_fresh(self, scope)
        smt._stand_in_first = not self._disclosed_fns  # type: ignore[attr-defined]
        return smt

    def check(self: SmtContext, goal: Any, assumptions: Any,
              **kw: Any) -> SmtResult:
        if getattr(self, "_stand_in_first", False):
            return SmtResult(status="unknown")
        return real_check(self, goal, assumptions, **kw)

    def apply(self: PassContext, verifier: ContractVerifier) -> None:
        contexts.append(self)
        real_apply(self, verifier)

    with pytest.MonkeyPatch.context() as mp:
        mp.setattr(ContractVerifier, "_fresh_smt", fresh)
        mp.setattr(SmtContext, "check_valid", check)
        mp.setattr(PassContext, "apply", apply)
        yield contexts


def test_repro_a_reason_that_climbs_takes_another_pass() -> None:
    """Pass 1 leaves `mk` and `g` undecided, so both are disclosed with the
    reason "undecided".  Pass 2 refutes `mk`'s narrowing by model (E505)
    and demotes `g` (E534), and discloses no new name.  Stopping there, the
    E534 said `mk`'s fact could not be decided within the budget beside the
    E505 that refuted it; the reason climbed, so a third pass runs under it
    and the E534 says the fact was proved FALSE, cold and warm alike."""
    with first_pass_undecided() as contexts:
        cold = pipeline.verify(CLIMBS, file=FILE).result
    reasons = [dict(c.unestablished) for c in contexts if c.disclosed]
    assert reasons and reasons[0].get("mk") == "undecided", contexts
    assert reasons[-1].get("mk") == "refuted", contexts
    assert ("mk", "refine_bind", "violated", "E505", 8) in \
        _obls(cold.obligations), _obls(cold.obligations)
    demoted = [d for d in cold.diagnostics if d.error_code == "E534"]
    assert demoted and all("proved FALSE" in d.description
                           for d in demoted), _diags(cold.diagnostics)
    with first_pass_undecided():
        warm = VerificationSession().verify_source(CLIMBS, file=FILE)
    assert _diags(warm.verify_diagnostics) == _diags(cold.diagnostics)
    assert _obls(warm.obligations) == _obls(cold.obligations)


def test_reasons_only_climb_so_the_fixpoint_ends() -> None:
    """A context differs from the one before only by a new name or a reason
    of higher rank: each name's reason can climb at most twice, so the
    passes are bounded by the names and the ranks."""
    fixpoint = DisclosureFixpoint()
    seen = []

    def rec(fn: str, status: str) -> ProofObligation:
        return ProofObligation(
            fn_name=fn, kind="ensures", expr_text="x", status=status,  # type: ignore[arg-type]
            line=1, column=1, file=FILE)

    for status in ("tier3_unguarded", "timeout", "violated", "timeout",
                   "tier3_unguarded"):
        seen.append(fixpoint.next_pass([rec("f", status)], ()))
    assert [None if c is None else dict(c.unestablished) for c in seen] == [
        {"f": "disclosed"}, {"f": "undecided"}, {"f": "refuted"}, None, None]


def test_repro_without_the_stand_in_nothing_is_disclosed() -> None:
    """The control: `GROWS` verifies with nothing disclosed, so the cell
    above is the stand-in's first pass and nothing else."""
    cold, warm = _cold_and_warm(GROWS)
    assert not [o for o in cold.obligations
                if o.status in ("violated", "timeout", "tier3_unguarded")
                or o.error_code == "E534"], _obls(cold.obligations)
    assert [(o.status, o.error_code) for o in cold.obligations
            if o.fn_name == "g" and o.kind == "ensures"] == \
        [("verified", "")], _obls(cold.obligations)
    assert _diags(warm.verify_diagnostics) == _diags(cold.diagnostics)


# =====================================================================
# A context that discloses without a reason keys its own slices (#2014)
# =====================================================================

#: A library whose `mk` discloses: its payload is narrowed from an
#: `Option<Int>` it did not build, so `refine_bind` is `tier3_unguarded`
#: (the fixture of `tests/test_verifier_cross_module_disclosure.py`).
_LIB_DISCLOSES = """\
type NonNeg = { @Int | @Int.0 >= 0 };

public fn mk(@Int -> @Option<NonNeg>)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Option<Int> = Some(apply_fn(fn(@Int -> @Int) effects(pure) { @Int.0 }, @Int.0)); @Option<Int>.0
}
"""

#: Two forwarders of the imported `mk`, and a caller that leans on the
#: `NonNeg` the second hands on.  The forwarders owe nothing of their own,
#: so each is disclosed by the value it returns alone (`result_disclosed`,
#: #1407), with no reason: pass 2 runs under `{wrap}` and pass 3 under
#: `{wrap, wrap2}`, both with no unestablished reason, and only pass 4,
#: under which `use_it` is demoted, has one.
_FORWARDS_TWICE = """\
import lib;

type NonNeg = { @Int | @Int.0 >= 0 };

public fn use_it(@Int -> @Int)
  requires(true)
  ensures(@Int.result >= 0)
  effects(pure)
{
  match wrap2(@Int.0) {
    Some(@NonNeg) -> @NonNeg.0,
    None -> 0
  }
}

public fn wrap(@Int -> @Option<NonNeg>)
  requires(true)
  ensures(true)
  effects(pure)
{
  lib::mk(@Int.0)
}

public fn wrap2(@Int -> @Option<NonNeg>)
  requires(true)
  ensures(true)
  effects(pure)
{
  wrap(@Int.0)
}
"""


def _forwarders(tmp_path: Path) -> Path:
    (tmp_path / "lib.vera").write_text(_LIB_DISCLOSES, encoding="utf-8")
    main = tmp_path / "main.vera"
    main.write_text(_FORWARDS_TWICE, encoding="utf-8")
    return main


def _use_it_ensures(obls: list[ProofObligation]) -> list[tuple[str, str]]:
    return [(o.status, o.error_code) for o in obls
            if o.fn_name == "use_it" and o.kind == "ensures"]


def test_kills_2014_a_context_with_no_reason_keys_its_own_slices(
        tmp_path: Path) -> None:
    """`PassContext.cache_key` must tell apart every context that differs,
    including one that discloses names with no unestablished reason: here
    `{}`, `{wrap}` and `{wrap, wrap2}`.  Keyed alike (the key empty when
    either half is), the warm session replayed `use_it`'s slice proved
    under a context that had not yet withheld `wrap2`'s `NonNeg`, and
    reported at Tier 1 the `ensures` that `vera verify` demotes (E534)."""
    main = _forwarders(tmp_path)
    contexts: list[PassContext] = []
    real_apply = PassContext.apply

    def apply(self: PassContext, verifier: ContractVerifier) -> None:
        contexts.append(self)
        real_apply(self, verifier)

    cold = pipeline.verify(main).result
    assert _use_it_ensures(cold.obligations) == [("tier3", "E534")], \
        _obls(cold.obligations)
    with pytest.MonkeyPatch.context() as mp:
        mp.setattr(PassContext, "apply", apply)
        warm = VerificationSession().verify_source(
            _FORWARDS_TWICE, file=str(main))
    # The premise: two passes run under contexts that disclose and give
    # no reason, and they differ.
    reasonless = [c.disclosed for c in contexts
                  if c.disclosed and not c.unestablished]
    assert reasonless == [frozenset({"wrap"}),
                          frozenset({"wrap", "wrap2"})], contexts
    assert _obls(warm.obligations) == _obls(cold.obligations)
    assert _diags(warm.verify_diagnostics) == _diags(cold.diagnostics)


def test_kills_2014_a_replayed_slice_hands_on_its_forwarders(
        tmp_path: Path) -> None:
    """The same program verified twice on one session: the second run
    replays every slice, and each must seed what its function hands on
    (`FnCacheEntry.result_disclosed`), or no pass after the first learns
    that `wrap` forwards a disclosed value, the fixpoint settles at once,
    and `use_it`'s `ensures` replays at Tier 1 where `vera verify` demotes
    it (E534)."""
    main = _forwarders(tmp_path)
    cold = pipeline.verify(main).result
    session = VerificationSession()
    first = session.verify_source(_FORWARDS_TWICE, file=str(main))
    second = session.verify_source(_FORWARDS_TWICE, file=str(main))
    assert session.last_run_stats.verified_fns == 0, session.last_run_stats
    for warm in (first, second):
        assert _use_it_ensures(warm.obligations) == [("tier3", "E534")], \
            _obls(warm.obligations)
        assert _obls(warm.obligations) == _obls(cold.obligations)
        assert _diags(warm.verify_diagnostics) == _diags(cold.diagnostics)
