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
from typing import Any

import pytest

from tests import pipeline
from vera.errors import Diagnostic
from vera.obligations import ProofObligation, VerificationSession
from vera.smt import SmtContext, SmtResult
from vera.verifier import ContractVerifier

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
    empty disclosed set) answers `violated` by proof, which the #2013
    ledger does not keep; every other query is the solver's.  Yields the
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
            return SmtResult(status="violated", refuted_by="proof")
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
