"""#1785: what a user is shown is a function of the query, not of the process.

Z3 numbers every term from a per-context id generator that hands freed ids
back first, so every term the process freed earlier in the shared context
moves the ids a later query's terms take, and with them the satisfying
model Z3 finds for a byte-identical query.  The rule these tests hold: a
counterexample, the fix computed from it, and a tester's trial list are
functions of the query (so of the program and the compiler), not of what
the process did before.  The fix reads every shown model in a fresh
`z3.Context` (`vera.smt.solver_in_fresh_context`).

Each history runs in its own interpreter: inside a pytest worker the
context's free list also holds whatever pytest and earlier tests freed, so
an in-process history is not the same history on every run.  A history is
60 `z3.Int` constants freed in a seeded shuffled order: no query, no
solving, only the free list changed (the design report's `frag<seed>`).
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest
import z3

from vera import smt
from vera.obligations.session import VerificationSession

ROOT = Path(__file__).resolve().parent.parent

# The issue's program: one refuted `ensures(false)`, whose counterexample
# read 9/20/29 or 0/0/0 by the history before it.
PROBE = """\
private fn g(@Nat -> @Nat)
  requires(@Nat.0 <= 20)
  ensures(@Nat.result == @Nat.0)
  effects(pure)
{
  @Nat.0
}

public fn f(@Nat, @Int -> @Int)
  requires(@Nat.0 <= 20 && @Int.0 >= 0 && @Int.0 <= 9)
  ensures(false)
  effects(pure)
{
  g(@Nat.0) + @Int.0
}
"""

# Run in a fresh interpreter: argv is MODE HISTORY PATH.  HISTORY is
# `none` or `frag<seed>`.  Prints one JSON value.
_DRIVER = r"""
import contextlib, io, json, random, sys
import z3

mode, hist, path = sys.argv[1:4]


def history():
    if hist == "none":
        return
    pool = [z3.Int(f"pre_{i}") for i in range(60)]
    order = list(range(60))
    random.Random(int(hist[4:])).shuffle(order)
    for i in order:
        pool[i] = None
    del pool


def whole(result):
    return [[d.error_code, d.location.line, d.location.column,
             d.description, d.fix] for d in result.diagnostics]


from vera.obligations.session import VerificationSession

src = open(path, encoding="utf-8").read()
if mode == "verify":
    history()
    print(json.dumps(whole(VerificationSession().verify_source(src, file=path))))
elif mode == "warm":
    warm = VerificationSession()
    first = whole(warm.verify_source(src, file=path))
    history()
    replay = whole(warm.verify_source(src, file=path))
    replayed = warm.last_run_stats.replayed_fns
    fresh = whole(VerificationSession().verify_source(src, file=path))
    print(json.dumps({"first": first, "replay": replay,
                      "replayed": replayed, "fresh": fresh}))
elif mode == "test":
    history()
    import vera.tester as tester
    from vera.cli import main
    lists = []
    real = tester._generate_inputs_and_search

    def recording(*a, **kw):
        out = real(*a, **kw)
        lists.append(out[0])
        return out

    tester._generate_inputs_and_search = recording
    sys.argv = ["vera", "test", "--json", "--trials", "30", "--distrust", path]
    with contextlib.redirect_stdout(io.StringIO()):
        try:
            main()
        except SystemExit:
            pass
    print(json.dumps(lists))
"""


def _run(mode: str, history: str, path: Path) -> Any:
    proc = subprocess.run(
        [sys.executable, "-c", _DRIVER, mode, history, str(path)],
        cwd=ROOT, capture_output=True, text=True, encoding="utf-8",
        check=False,
    )
    assert proc.returncode == 0, proc.stderr
    return json.loads(proc.stdout)


@pytest.fixture
def probe(tmp_path: Path) -> Path:
    path = tmp_path / "probe.vera"
    path.write_text(PROBE, encoding="utf-8")
    return path


def test_repro_counterexample_is_the_same_after_any_history(
        probe: Path) -> None:
    """The issue's program, after history `frag0` and after `frag2`: the
    whole diagnostic (code, place, description, fix) is one value.  Before
    the fix the two showed `0/20/20` and `0/0/0` (`frag5` showed `frag0`'s
    on this tree, so `frag2` is the second history)."""
    after_frag0 = _run("verify", "frag0", probe)
    after_frag2 = _run("verify", "frag2", probe)
    assert after_frag0 == after_frag2
    assert len(after_frag0) == 1


def test_repro_distrust_trial_list_is_the_same_after_any_history() -> None:
    """`examples/safe_divide.vera --distrust`: the generated trial list of
    every function, whole, after no history and after `frag5`."""
    path = ROOT / "examples" / "safe_divide.vera"
    none = _run("test", "none", path)
    after_frag5 = _run("test", "frag5", path)
    assert none == after_frag5
    assert none and all(none)


def test_repro_warm_replay_matches_a_fresh_session(probe: Path) -> None:
    """One process: a warm session verifies the program, a history follows,
    the warm session replays it from its cache, and a fresh session
    verifies it.  The replay and the fresh run show one diagnostic."""
    out = _run("warm", "frag0", probe)
    assert out["replayed"] == 2
    assert out["first"] == out["replay"]
    assert out["replay"] == out["fresh"]


# The whole description a withheld refutation of PROBE's `ensures` carries.
WITHHELD_DESCRIPTION = (
    "Postcondition does not hold in function 'f'.\n"
    "  Counterexample:\n"
    "      A counterexample was found; its values are withheld because they "
    "could not be reproduced."
)


class _Unknown:
    """A fresh solver whose check answers `unknown`, as a timeout does."""

    def __init__(self, solver: z3.Solver) -> None:
        self.solver = solver

    def check(self) -> z3.CheckSatResult:
        return z3.unknown

    def model(self) -> z3.ModelRef:  # pragma: no cover — never read
        raise AssertionError("a model read after unknown")


def _unknown(real: Any) -> Any:
    return lambda solver, timeout_ms: _Unknown(real(solver, timeout_ms))


def _refused(solver: z3.Solver, timeout_ms: int) -> z3.Solver:
    raise z3.Z3Exception("translation refused")


@pytest.mark.parametrize("path", ["unknown", "refused"])
def test_values_are_withheld_when_the_fresh_check_is_not_sat(
        path: str, probe: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """A fresh check that does not answer `sat` (forced to `unknown`), or a
    translation Z3 refuses, shows no values: the one fixed sentence, never
    the shared context's model.  The verdict, code, location, severity,
    fix and every obligation's status are those of the reproduced run."""
    shown = VerificationSession().verify_source(PROBE, file=str(probe))
    monkeypatch.setattr(
        smt, "solver_in_fresh_context",
        _unknown(smt.solver_in_fresh_context) if path == "unknown"
        else _refused)
    withheld = VerificationSession().verify_source(PROBE, file=str(probe))
    [d] = withheld.diagnostics
    [s] = shown.diagnostics
    assert (d.error_code, d.location.line, d.location.column, d.severity,
            d.fix) == (s.error_code, s.location.line, s.location.column,
                       s.severity, s.fix)
    assert [(o.kind, o.status, o.error_code) for o in withheld.obligations] \
        == [(o.kind, o.status, o.error_code) for o in shown.obligations]
    assert d.description == WITHHELD_DESCRIPTION
    assert s.description != WITHHELD_DESCRIPTION
