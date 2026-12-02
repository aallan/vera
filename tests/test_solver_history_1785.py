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
an in-process history is not the same history on every run.  The histories:

- `frag<seed>`: 60 `z3.Int` constants freed in a seeded shuffled order: no
  query, no solving, only the free list changed;
- `corpus`: a fixed prefix of the example corpus verified first;
- `again`: the same surface run once before, in the same process.

The class instrument is `test_shown_value_is_the_no_history_value`: every
surface that shows a model (one program for each diagnostic that carries a
counterexample, a refuted goal whose query holds an array element type's
index quantifier, the tester's generated trial list of ten programs plain
and under `--distrust`, a warm session's first run, cached replay and the
fresh session beside it) times every history, each cell asserting the
whole value equals the one a process with no history shows.
"""

from __future__ import annotations

import functools
import json
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest
import z3

from vera import smt
from vera.obligations.session import VerificationSession

pytestmark = pytest.mark.matrix(
    decides=["vera/smt.py", "vera/tester.py", "vera/literals.py"])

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

# Run in a fresh interpreter: argv is MODE HISTORY PATH.  MODE is `verify`
# (the whole diagnostics), `plain` or `distrust` (every generated trial
# list of `vera test`, without or with `--distrust`), or `warm` (a warm
# session's first run, the history, its cached replay, a fresh session).
# Prints one JSON value.
_DRIVER = r"""
import contextlib, io, json, random, sys
import z3

mode, hist, path = sys.argv[1:4]
CORPUS = ["examples/array_utilities.vera", "examples/base64.vera",
          "examples/closures.vera", "examples/factorial.vera",
          "examples/refinement_types.vera"]

from vera.obligations.session import VerificationSession
import vera.tester as tester
from vera.cli import main

src = open(path, encoding="utf-8").read()
lists = []
real = tester._generate_inputs_and_search


def recording(decl, *a, **kw):
    out = real(decl, *a, **kw)
    lists.append([decl.name, out[0]])
    return out


tester._generate_inputs_and_search = recording


def whole(result):
    return [[d.error_code, d.location.line, d.location.column,
             d.description, d.fix] for d in result.diagnostics]


def measure():
    if mode in ("verify", "warm"):
        return whole(VerificationSession().verify_source(src, file=path))
    lists.clear()
    extra = ["--distrust"] if mode == "distrust" else []
    sys.argv = ["vera", "test", "--json", "--trials", "30", *extra, path]
    with contextlib.redirect_stdout(io.StringIO()):
        try:
            main()
        except SystemExit:
            pass
    return list(lists)


def history():
    if hist == "none":
        return
    if hist == "again":
        measure()
        return
    if hist == "corpus":
        for p in CORPUS:
            VerificationSession().verify_source(
                open(p, encoding="utf-8").read(), file=p)
        return
    pool = [z3.Int(f"pre_{i}") for i in range(60)]
    order = list(range(60))
    random.Random(int(hist[4:])).shuffle(order)
    for i in order:
        pool[i] = None
    del pool


if mode == "warm":
    warm = VerificationSession()
    first = whole(warm.verify_source(src, file=path))
    history()
    replay = whole(warm.verify_source(src, file=path))
    replayed = warm.last_run_stats.replayed_fns
    fresh = whole(VerificationSession().verify_source(src, file=path))
    print(json.dumps({"first": first, "replay": replay,
                      "replayed": replayed, "fresh": fresh}))
else:
    history()
    print(json.dumps(measure()))
"""


@functools.lru_cache(maxsize=None)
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
    none = _run("distrust", "none", path)
    after_frag5 = _run("distrust", "frag5", path)
    assert none == after_frag5
    assert none and all(trials for _, trials in none)


def test_repro_warm_replay_matches_a_fresh_session(probe: Path) -> None:
    """One process: a warm session verifies the program, a history follows,
    the warm session replays it from its cache, and a fresh session
    verifies it.  The replay and the fresh run show one diagnostic."""
    out = _run("warm", "frag0", probe)
    assert out["replayed"] == 2
    assert out["first"] == out["replay"]
    assert out["replay"] == out["fresh"]


# ---------------------------------------------------------------------------
# The class instrument: every surface that shows a model, after every
# history, shows what a process with no history shows.

# One program for each diagnostic that carries a counterexample.  E500 over
# each kind of value a model renders; `e500_element_axiom` holds an array
# whose element type states a fact, which the query asserts under an index
# quantifier; E503 and E505 are #1928's refuting programs.
CELLS = {
    "e500_int": PROBE,
    "e500_string": """\
public fn f(@String, @Int -> @Int)
  requires(@Int.0 >= 0 && @Int.0 <= 9)
  ensures(@Int.result != 2)
  effects(pure)
{
  if @String.0 == "ab" then {
    2
  } else {
    @Int.0
  }
}
""",
    "e500_float64": """\
public fn f(@Float64, @Int -> @Int)
  requires(@Int.0 >= 0 && @Int.0 <= 9)
  ensures(@Int.result > 3)
  effects(pure)
{
  if @Float64.0 > 1.5 then {
    @Int.0
  } else {
    5
  }
}
""",
    "e500_option": """\
public fn f(@Option<Int>, @Int -> @Int)
  requires(@Int.0 >= 0 && @Int.0 <= 9)
  ensures(@Int.result > 3)
  effects(pure)
{
  match @Option<Int>.0 {
    Some(@Int) -> @Int.0 + @Int.1,
    None -> @Int.0
  }
}
""",
    "e500_array": """\
public fn f(@Array<Int>, @Int -> @Int)
  requires(array_length(@Array<Int>.0) > 1 && @Int.0 >= 0 && @Int.0 <= 9)
  ensures(@Int.result > 3)
  effects(pure)
{
  @Array<Int>.0[0] + @Int.0
}
""",
    "e500_bool_fix": """\
public fn f(@Bool, @Int -> @Int)
  requires(@Int.0 >= 0 && @Int.0 <= 9)
  ensures(@Int.result > 3)
  effects(pure)
{
  if @Bool.0 then {
    @Int.0
  } else {
    5
  }
}
""",
    "e500_data": """\
private data Shape {
  Dot(Int),
  Box(Int, Int)
}

public fn f(@Shape, @Int -> @Int)
  requires(@Int.0 >= 0 && @Int.0 <= 9)
  ensures(@Int.result > 3)
  effects(pure)
{
  match @Shape.0 {
    Dot(@Int) -> @Int.0 + @Int.1,
    Box(@Int, @Int) -> @Int.0 - @Int.1 + @Int.2
  }
}
""",
    "e500_element_axiom": """\
type Small = { @Int | @Int.0 >= 0 && @Int.0 <= 50 };

public fn f(@Array<Small>, @Int -> @Int)
  requires(array_length(@Array<Small>.0) > 1 && @Int.0 >= 0 && @Int.0 <= 9)
  ensures(@Int.result > 3)
  effects(pure)
{
  @Array<Small>.0[1] + @Int.0
}
""",
    "e501": """\
private fn h(@Int, @Int -> @Int)
  requires(@Int.1 > @Int.0)
  ensures(true)
  effects(pure)
{
  0
}

public fn f(@Int, @Int -> @Int)
  requires(@Int.0 >= 0 && @Int.0 <= 50 && @Int.1 >= 0 && @Int.1 <= 50)
  ensures(true)
  effects(pure)
{
  h(@Int.1, @Int.0)
}
""",
    "e502": """\
public fn f(@Nat, @Nat -> @Nat)
  requires(@Nat.0 <= 30 && @Nat.1 <= 30)
  ensures(true)
  effects(pure)
{
  @Nat.1 - @Nat.0
}
""",
    "e503_if_arm": """\
private fn wrap(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Int.0
}

public fn f(@Int -> @Nat)
  requires(true)
  ensures(true)
  effects(pure)
{
  if @Int.0 > 100 then {
    wrap(0)
  } else {
    wrap(@Int.0)
  }
}

public fn show(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  nat_to_int(f(@Int.0))
}
""",
    "e503_array_element": """\
public fn f(@Int -> @Nat)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Nat = 3;
  [@Int.0, @Nat.0][0]
}
""",
    "e503_e505_wildcard": """\
type Pos = { @Int | @Int.0 > 0 };

private data P {
  MkP(Int, Int, Int)
}

public fn f(@Option<P> -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @Option<P>.0 {
    Some(MkP(_, @Nat, @Pos)) -> nat_to_int(@Nat.0) + @Pos.0,
    None -> 0
  }
}
""",
    "e505_handle": """\
type PosInt = { @Int | @Int.0 > 0 };

public fn f(@Float64 -> @Option<PosInt>)
  requires(true)
  ensures(true)
  effects(pure)
{
  handle[State<Int>](@Int = 1) {
    get(@Unit) -> { resume(@Int.0) },
    put(@Int) -> { resume(()) }
  } in {
    Some(0 - 5)
  }
}
""",
    "e507": """\
public fn f(@Int, @Int -> @Int)
  requires(@Int.0 >= 0 && @Int.0 <= 50 && @Int.1 >= 0 && @Int.1 <= 50)
  ensures(true)
  effects(pure)
{
  assert(@Int.0 + @Int.1 > 200);
  @Int.0
}
""",
    "e526": """\
public fn f(@Int, @Int -> @Int)
  requires(@Int.0 >= 0 - 5 && @Int.0 <= 5 && @Int.1 >= 0 && @Int.1 <= 50)
  ensures(true)
  effects(pure)
{
  @Int.1 / @Int.0
}
""",
    "e527": """\
public fn f(@Int, @Int -> @Int)
  requires(@Int.0 >= 5 && @Int.0 <= 10 && @Int.1 >= 0 && @Int.1 <= 50)
  ensures(true)
  effects(pure)
{
  [1, 2, 3][@Int.0] + @Int.1
}
""",
    "e528": """\
public fn f(@Int, @Int -> @Int)
  requires(@Int.0 >= 9223372036854775000 && @Int.1 >= 9223372036854775000)
  ensures(true)
  effects(pure)
{
  @Int.0 + @Int.1
}
""",
}

# The tester's generated trial lists.  Of the design report's ten programs
# and two modes, these six generate a list; the other fourteen pairs
# (`increment`, `string_ops`, `pattern_matching`, `refinement_types` and
# `generics` in both modes, and the first four below without
# `--distrust`) prove every function, so they generate nothing and a cell
# over them would compare two empty lists.
# `test_every_surface_shows_a_value` holds each surface to a value.
TESTER_SURFACES = (
    ("distrust", "examples/safe_divide.vera"),
    ("distrust", "examples/absolute_value.vera"),
    ("distrust", "examples/factorial.vera"),
    ("distrust", "examples/mutual_recursion.vera"),
    ("plain", "tests/conformance/ch06_assert_assume.vera"),
    ("distrust", "tests/conformance/ch06_assert_assume.vera"),
)

# The warm session's three runs, of the probe, the quantified axiom, and a
# program with two refutations of two codes.
WARM_PROGRAMS = ("e500_int", "e500_element_axiom", "e503_e505_wildcard")

HISTORIES = ("frag0", "frag2", "frag5", "frag7", "corpus", "again")

SURFACES = (
    [("verify", name) for name in CELLS]
    + list(TESTER_SURFACES)
    + [(f"warm-{part}", name) for name in WARM_PROGRAMS
       for part in ("first", "replay", "fresh")]
)

MATRIX = [(surface, program, history)
          for surface, program in SURFACES for history in HISTORIES]


@pytest.fixture(scope="module")
def cell_dir(tmp_path_factory: pytest.TempPathFactory) -> Path:
    path = tmp_path_factory.mktemp("cells_1785")
    for name, text in CELLS.items():
        (path / f"{name}.vera").write_text(text, encoding="utf-8")
    return path


@pytest.mark.parametrize(
    ("surface", "program", "history"), MATRIX,
    ids=[f"{s}-{Path(p).stem}-{h}" for s, p, h in MATRIX])
def test_shown_value_is_the_no_history_value(
        surface: str, program: str, history: str, cell_dir: Path) -> None:
    """The whole value the surface shows after `history` (every diagnostic
    with its description and fix, or every function's whole trial list)
    equals the one a process with no history shows."""
    path = (cell_dir / f"{program}.vera" if program in CELLS
            else ROOT / program)
    if surface.startswith("warm-"):
        shown = _run("warm", history, path)[surface.removeprefix("warm-")]
        assert shown == _run("verify", "none", path)
    else:
        assert _run(surface, history, path) == _run(surface, "none", path)


def _shows_a_value(surface: str, value: Any) -> bool:
    if surface == "verify":
        return bool(value) and all(
            "Counterexample:" in description and " = " in description
            for _, _, _, description, _ in value)
    return bool(value) and all(trials for _, trials in value)


def test_every_surface_shows_a_value(cell_dir: Path) -> None:
    """No cell of the matrix compares two empty values: with no history,
    every verified cell's diagnostics each show a counterexample's values,
    and every tester surface generates a non-empty list for each function
    it records."""
    shown = {
        (surface, program): _shows_a_value(surface, _run(
            surface,
            "none",
            cell_dir / f"{program}.vera" if program in CELLS
            else ROOT / program))
        for surface, program in SURFACES if not surface.startswith("warm-")
    }
    assert shown == dict.fromkeys(shown, True)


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
