"""tests/pipeline.py, the suite's one driver for the compiler pipeline.

Each stage is held to the command it stands in for: over every corpus
program, ``check``, ``verify`` and ``compile`` give exactly the envelope
``vera <stage> --json`` prints (``verify`` that of ``--no-reconcile``, and
with ``reconcile=True`` that of the default) and ``compile`` exactly the WAT ``vera compile
--wat`` prints, and over every conformance program whose run is pinned,
``run`` gives the envelope ``vera run --json`` prints.  Programs shaped as no
corpus program is (a trap of each kind after output, an exit status set
through ``IO.exit``, a missing ``main``, every export dropped, an ill-typed and
an unparsed program) are held to every command the same way, bar ``run`` for
the program whose every export is dropped, with the status ``vera run`` exits
with in both modes.  The CLI side runs in process through
``pipeline.cli``, which is itself held to the CLI run as a process.  The
rest pins the driver's own rules: what a stage takes, what reading an
artefact a stage did not make raises, that no stage after the check runs on
a program it refuses, and what ``cli`` borrows and gives back.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
import time
import typing
from collections.abc import Callable, Iterable, Mapping
from pathlib import Path
from typing import Any

import pytest

from tests.codegen_helpers import skip_map_inserts  # noqa: F401  (the fixture)
from tests import pipeline
from tests.corpus_helpers import UNPARSED, parseable
from vera.codegen import compile as codegen_compile
from vera.errors import ParseError
from vera.obligations.core import ObligationStatus
from vera.runtime.traps import WasmTrapError
from vera.smt import SmtContext, SmtResult
from vera.trap_registry import EmittedCheck

ROOT = Path(__file__).resolve().parent.parent
CONFORMANCE = ROOT / "tests" / "conformance"
EXAMPLES = ROOT / "examples"
MANIFEST: list[dict[str, object]] = json.loads(
    (CONFORMANCE / "manifest.json").read_text(encoding="utf-8"))

CORPUS = parseable(sorted(
    [CONFORMANCE / str(e["file"]) for e in MANIFEST]
    + list(EXAMPLES.glob("*.vera"))))
PINNED_RUNS = [
    CONFORMANCE / str(e["file"]) for e in MANIFEST
    if e["level"] == "run" and "expected_stdout" in e
]


def _id(path: Path) -> str:
    return path.relative_to(ROOT).as_posix()


# =====================================================================
# Each stage reports what its command reports
# =====================================================================


@pytest.mark.parametrize("path", CORPUS, ids=_id)
def test_each_stage_reports_what_its_command_reports(path: Path) -> None:
    assert pipeline.check(path).envelope() == (
        pipeline.cli("check", "--json", path).json())
    assert pipeline.verify(path).envelope() == (
        pipeline.cli("verify", "--json", "--no-reconcile", path).json())
    assert pipeline.verify(path, reconcile=True).envelope() == (
        pipeline.cli("verify", "--json", path).json())
    compiled = pipeline.compile(path)
    envelope = compiled.envelope()
    assert envelope == pipeline.cli("compile", "--json", path).json()
    if envelope["ok"]:
        assert pipeline.cli("compile", "--wat", path).stdout == (
            compiled.wat + "\n")


@pytest.mark.parametrize("path", PINNED_RUNS, ids=_id)
def test_a_run_reports_what_vera_run_reports(path: Path) -> None:
    ran = pipeline.run(path, stdin="")
    assert ran.envelope() == pipeline.cli("run", "--json", path).json()
    assert ran.returncode == pipeline.cli("run", path).returncode


_IO_MAIN = (
    "public fn main(@Unit -> @Unit)\n"
    "  requires(true)\n  ensures(true)\n  effects(<IO>)\n{\n")
_PRINTS_FIRST = _IO_MAIN + '  IO.print("before");\n  IO.stderr("note");\n'

#: Programs whose shapes no corpus program has: a trap of each kind after
#: output on both streams, an exit status set through `IO.exit`, an entry
#: chosen because there is no `main`, a compile that drops every export, and
#: programs the check and the parser refuse.
_OFF_CORPUS: dict[str, str] = {
    "trap-divide-by-zero": _PRINTS_FIRST + (
        "  let @Int = 0;\n  let @Int = 10 / @Int.0;\n"
        '  IO.print("after")\n}\n'),
    "trap-precondition": (
        "private fn positive(@Int -> @Int)\n"
        "  requires(@Int.0 > 0)\n  ensures(true)\n  effects(pure)\n"
        "{\n  @Int.0\n}\n\n" + _PRINTS_FIRST
        + '  let @Int = positive(0);\n  IO.print("after")\n}\n'),
    "trap-overflow": _PRINTS_FIRST + (
        "  let @Int = 9223372036854775807;\n  let @Int = @Int.0 + 1;\n"
        '  IO.print("after")\n}\n'),
    "trap-index": _PRINTS_FIRST + (
        "  let @Array<Int> = [1, 2];\n  let @Int = @Array<Int>.0[5];\n"
        '  IO.print("after")\n}\n'),
    "exit-3": _IO_MAIN + '  IO.print("bye");\n  IO.exit(3)\n}\n',
    "stderr-then-exit-2": _IO_MAIN + '  IO.stderr("failing");\n  IO.exit(2)\n}\n',
    "no-main": (
        "public fn only_one(-> @Int)\n"
        "  requires(true)\n  ensures(true)\n  effects(pure)\n{\n  4243\n}\n"),
    # The drop is injected (`skip_map_inserts`): the Array-valued map it was
    # written with is refused at check now (E135, #1680).
    "every-export-dropped": (
        "private fn tally(-> @Int) requires(true) ensures(true) effects(pure) {\n"
        '  let @Map<String, Int> = map_insert(map_new(), "a", 1);\n'
        "  map_size(@Map<String, Int>.0)\n}\n\n"
        "public fn main(-> @Int) requires(true) ensures(true) effects(pure) {\n"
        "  tally()\n}\n"),
    "ill-typed": (
        "public fn f(@Int -> @Bool)\n"
        "  requires(true)\n  ensures(true)\n  effects(pure)\n{\n  @Int.0\n}\n"),
    "unparsed": "public fn f(@Int -> @Int) {",
}

#: `vera run` refuses to run a `main` code generation dropped, and says why;
#: the driver leaves that refusal to the CLI (`pipeline.cli`).
_RUN_REFUSED_BY_THE_CLI = {"every-export-dropped"}


@pytest.mark.usefixtures("skip_map_inserts")
@pytest.mark.parametrize("name", sorted(_OFF_CORPUS))
def test_each_stage_reports_what_its_command_reports_off_the_corpus(
    name: str, tmp_path: Path,
) -> None:
    path = tmp_path / f"{name}.vera"
    path.write_text(_OFF_CORPUS[name], encoding="utf-8")
    assert pipeline.check(path).envelope() == (
        pipeline.cli("check", "--json", path).json())
    assert pipeline.verify(path).envelope() == (
        pipeline.cli("verify", "--json", "--no-reconcile", path).json())
    assert pipeline.verify(path, reconcile=True).envelope() == (
        pipeline.cli("verify", "--json", path).json())
    assert pipeline.compile(path).envelope() == (
        pipeline.cli("compile", "--json", path).json())
    if name in _RUN_REFUSED_BY_THE_CLI:
        return
    ran = pipeline.run(path, stdin="")
    as_json = pipeline.cli("run", "--json", path)
    assert ran.envelope() == as_json.json()
    assert ran.returncode == as_json.returncode == (
        pipeline.cli("run", path).returncode)


@pytest.mark.usefixtures("skip_map_inserts")
def test_the_off_corpus_shapes_are_the_ones_named() -> None:
    """Each cell above reaches the branch it is there for."""
    def ran(name: str) -> pipeline.Ran:
        return pipeline.run(_OFF_CORPUS[name], stdin="")

    kinds = {name: ran(name).trap for name in _OFF_CORPUS
             if name.startswith("trap-")}
    assert {name: t.kind if t else None for name, t in kinds.items()} == {
        "trap-divide-by-zero": "divide_by_zero",
        "trap-precondition": "contract_violation",
        "trap-overflow": "overflow",
        "trap-index": "index_out_of_bounds",
    }
    assert all(t is not None and t.frames and t.stdout == "before"
               and t.stderr == "note" for t in kinds.values())
    assert (ran("exit-3").returncode, ran("stderr-then-exit-2").returncode) == (3, 2)
    assert ran("no-main").envelope()["function"] == "only_one"
    dropped = pipeline.compile(_OFF_CORPUS["every-export-dropped"])
    assert dropped.ok and dropped.exports == []
    assert dropped.envelope()["ok"] is False


def test_repro_a_trap_run_from_a_compile_result_has_its_envelope() -> None:
    """`run` takes a `CompileResult` too, which holds no source: its trap's
    envelope is the one `trap_envelope` builds with no sources (the
    location, no quote), where a run from source quotes the line."""
    from vera.cli import trap_envelope

    compiled = pipeline.compile(_OFF_CORPUS["trap-divide-by-zero"],
                                file="main.vera")
    from_source = pipeline.run(compiled, stdin="")
    from_result = pipeline.run(compiled._result, stdin="")
    assert from_result.trap is not None
    assert from_result.envelope() == trap_envelope(None, from_result.trap)
    (quoted,) = from_source.envelope()["diagnostics"]
    (bare,) = from_result.envelope()["diagnostics"]
    assert (quoted["error_code"], bare["error_code"]) == ("E800", "E800")
    assert quoted["source_line"] and "source_line" not in bare


# =====================================================================
# Every obligation status reaches `vera verify --json` as itself
# =====================================================================

#: Every status an obligation can have, read from the type that declares
#: them, so a status added there is a cell below before any program has it.
_STATUSES: tuple[str, ...] = typing.get_args(ObligationStatus)

_PURE = "  requires(true)\n  ensures(true)\n  effects(pure)\n"
_POS_INT = "type PosInt = { @Int | @Int.0 > 0 };\n\n"

#: A disclosed callee: `mk`'s narrowing to `@Nat` is neither proved nor
#: guarded, so its caller's precondition holds only from a disclosed fact.
#: A `@Nat` binding in a `State` clause no operation call inlines: the
#: clause runs nowhere, so no check can evaluate its row (E504).  (Before
#: #1695 an `Exn` clause's `@Nat` binder stood here; its row is guarded.)
_UNINLINED_CLAUSE = (
    "public fn f(@Int -> @Int)\n  requires(true)\n  ensures(true)\n"
    "  effects(<State<Int>>)\n{\n"
    "  handle[State<Int>](@Int = 0) {\n    get(@Unit) -> { resume(1) },\n"
    "    put(@Int) -> { let @Nat = @Int.0; resume(()) }\n"
    "  } in {\n    1\n  }\n}\n")

#: A call whose callee's precondition is outside the decidable fragment.
_UNDECIDED_CALL_PRE = (
    "private fn c(@Int -> @Int)\n"
    "  requires(array_length(array_range(0, @Int.0)) > 3)\n"
    "  ensures(true)\n  effects(pure)\n{\n  @Int.0\n}\n\n"
    "public fn main(@Unit -> @Int)\n" + _PURE + "{\n  c(5)\n}\n")

#: For each status, and for each (status, code) pair a test that reads the
#: verifier's obligations asserts on, a program whose verification records
#: it.  The corpus records `verified`, `tier3` and an uncoded `violated` and
#: nothing else, so without these `vera verify --json`'s rendering of the
#: other statuses and codes would be held by no program at all.
_STATUS_PROGRAMS: dict[tuple[str, str | None], str] = {
    ("verified", None): (
        "public fn f(@Int -> @Int)\n  requires(true)\n"
        "  ensures(@Int.result == @Int.0)\n  effects(pure)\n{\n  @Int.0\n}\n"),
    ("violated", "E501"): (
        "private fn positive(@Int -> @Int)\n"
        "  requires(@Int.0 > 0)\n  ensures(true)\n  effects(pure)\n"
        "{\n  @Int.0\n}\n\n"
        "public fn f(@Int -> @Int)\n" + _PURE + "{\n  positive(0)\n}\n"),
    ("violated", "E503"): (
        "public fn f(@Int -> @Nat)\n" + _PURE
        + "{\n  let @Nat = @Int.0;\n  @Nat.0\n}\n"),
    ("violated", "E505"): (
        _POS_INT + "public fn f(@Int -> @Int)\n" + _PURE
        + "{\n  let @PosInt = @Int.0;\n  @PosInt.0\n}\n"),
    ("violated", "E507"): (
        "public fn f(@Int -> @Int)\n"
        "  requires(@Int.0 > 0)\n  ensures(true)\n  effects(pure)\n"
        "{\n  assert(@Int.0 < 0);\n  @Int.0\n}\n"),
    ("violated", "E526"): (
        "public fn f(@Int -> @Int)\n" + _PURE + "{\n  10 / @Int.0\n}\n"),
    ("tier3", None): (
        "public fn f(@Float64 -> @Int)\n" + _PURE
        + "{\n  float_to_int(@Float64.0)\n}\n"),
    ("tier3", "E506"): (
        _POS_INT + "public fn f(@Float64 -> @PosInt)\n" + _PURE
        + "{\n  float_to_int(@Float64.0)\n}\n"),
    ("tier3", "E522"): (
        "public fn bump(@Unit -> @Unit)\n  requires(true)\n"
        "  ensures(new(State<Int>) == old(State<Int>) + 1)\n"
        "  effects(<State<Int>>)\n"
        "{\n  let @Int = get(());\n  put(@Int.0 + 1);\n  ()\n}\n"),
    ("tier3", "E525"): (
        "public fn f(@Nat -> @Nat)\n  requires(true)\n  ensures(true)\n"
        "  decreases(@Nat.0)\n  effects(pure)\n{\n"
        "  if @Nat.0 == 0 then { 0 } else {\n"
        "    f(array_length(array_range(0, nat_to_int(@Nat.0) - 1)))\n"
        "  }\n}\n"),
    # A measure component that is no slot of a concrete data type: no chain
    # guard (#1530), disclosed since #1695 (an E541 before it).
    ("tier3_unguarded", "E543"): (
        "private data Chain {\n  Tip,\n  Link(Tuple<Chain, Int>)\n}\n\n"
        "public fn length(@Chain -> @Nat)\n  requires(true)\n"
        "  ensures(true)\n  decreases(@Chain.0)\n  effects(pure)\n"
        "{\n  match @Chain.0 {\n    Tip -> 0,\n"
        "    Link(@Tuple<Chain, Int>) -> match @Tuple<Chain, Int>.0 {\n"
        "      Tuple(@Chain, @Int) -> 1 + length(@Chain.0)\n    }\n"
        "  }\n}\n"),
    ("tier3", "E532"): _UNDECIDED_CALL_PRE,
    ("tier3", "E534"): (
        _POS_INT + "private fn mk(@Int -> @Option<PosInt>)\n" + _PURE
        + "{\n  Some(@Int.0)\n}\n\n"
        "public fn f(@Int -> @Int)\n" + _PURE
        + "{\n  match mk(@Int.0) {\n    Some(@PosInt) -> 100 / @PosInt.0,\n"
        "    None -> 1\n  }\n}\n"),
    ("tier3", "E535"): (
        "public fn f(@Int, @Array<Int> -> @Int)\n" + _PURE
        + "{\n  assert(array_length(@Array<Int>.0) > @Int.0);\n  @Int.0\n}\n"),
    ("tier3", "E544"): (
        "private fn chk(@Int -> @Int)\n  requires(true)\n"
        "  ensures(@Int.result == @Int.0 && @Int.result >= 0)\n"
        "  effects(<Exn<Int>>)\n"
        "{\n  if @Int.0 < 0 then { throw(0) } else { @Int.0 }\n}\n\n"
        "public fn f(@Int -> @Nat)\n" + _PURE
        + "{\n  let @Int = handle[Exn<Int>] {\n    throw(@Int) -> { 7 }\n"
        "  } in {\n    let @Int = chk(@Int.0);\n    1\n  };\n"
        "  let @Nat = @Int.1;\n  @Nat.0\n}\n"),
    ("tier3_unguarded", "E504"): _UNINLINED_CLAUSE,
    ("tier3_unguarded", "E506"): (
        "type PosInt = { @Int | @Int.0 > 0 };\n\n"
        "type Tiny = { @PosInt | @PosInt.0 < 10 };\n\n"
        "private fn mk(@Float64 -> @Option<PosInt>)\n" + _PURE
        + "{\n  let @Option<Tiny> = Some(float_to_int(@Float64.0));\n"
        "  @Option<Tiny>.0\n}\n\n"
        "private fn consume(@Option<PosInt> -> @Int)\n"
        "  requires(true)\n  ensures(@Int.result > 0)\n  effects(pure)\n"
        "{\n  match @Option<PosInt>.0 {\n    Some(@PosInt) -> @PosInt.0,\n"
        "    None -> 41\n  }\n}\n\n"
        "public fn f(@Float64 -> @Int)\n"
        "  requires(true)\n  ensures(@Int.result > 0)\n  effects(pure)\n"
        "{\n  consume(mk(@Float64.0))\n}\n"),
    ("tier3_unguarded", "E538"): (
        "public fn f(@Int -> @Int)\n  requires(@Int.0 > 5 && @Int.0 < 3)\n"
        "  ensures(@Int.result > 0)\n  effects(pure)\n{\n  @Int.0\n}\n"),
    ("timeout", "E524"): (
        "public fn f(@Int -> @Int)\n  requires(true)\n"
        "  ensures(@Int.result == @Int.0)\n  effects(pure)\n{\n  @Int.0\n}\n"),
}

#: The pairs whose program is verified under a solver that answers every
#: query "unknown".  No budget makes Z3 run out of time on a given query
#: reliably, on every host, so the verdict a timeout produces is given to the
#: solver and everything downstream of it is the real verifier.
_SOLVER_UNDECIDED = frozenset({("timeout", "E524")})


def _pair_id(pair: tuple[str, str | None]) -> str:
    return f"{pair[0]}-{pair[1] or 'uncoded'}"


def _pairs(obligations: Iterable[Mapping[str, object]]) -> list[tuple[object, object]]:
    return [(o["status"], o.get("error_code")) for o in obligations]


def _undecided(self: SmtContext, goal: object, assumptions: object) -> SmtResult:
    return SmtResult(status="unknown")


@pytest.mark.parametrize("status", _STATUSES)
def test_every_obligation_status_has_a_program(status: str) -> None:
    """A status the verifier can record and no program here verifies to
    would reach `vera verify --json` with nothing holding how it is
    rendered."""
    assert any(s == status for s, _code in _STATUS_PROGRAMS), (
        f"no program in _STATUS_PROGRAMS verifies to `{status}`; add one, so "
        f"the command's rendering of `{status}` is held")


@pytest.mark.parametrize(
    "pair", sorted(_STATUS_PROGRAMS, key=_pair_id), ids=_pair_id)
def test_each_obligation_status_reaches_the_json_as_itself(
    pair: tuple[str, str | None], tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The verifier records the pair, `vera verify --json` renders every
    record's status and code as itself, and the stage's envelope is the
    command's.  The record is the oracle, so the JSON is held to what was
    verified rather than to another rendering of it."""
    if pair in _SOLVER_UNDECIDED:
        monkeypatch.setattr(SmtContext, "check_valid", _undecided)
    path = tmp_path / f"{_pair_id(pair)}.vera"
    path.write_text(_STATUS_PROGRAMS[pair], encoding="utf-8")
    verified = pipeline.verify(path, reconcile=True)
    records = [(o.status, o.error_code or None) for o in verified.obligations]
    assert pair in records, (
        f"the program for {_pair_id(pair)} no longer verifies to it: {records}")
    stage = verified.envelope()
    command = pipeline.cli("verify", "--json", path).json()
    assert _pairs(command["obligations"]) == records, (
        "`vera verify --json` renders an obligation as other than the "
        "verifier recorded it")
    assert stage == command
    sides = {"records": records, "stage": _pairs(stage["obligations"]),
             "command": _pairs(command["obligations"])}
    for status in ("tier3_unguarded", "timeout"):
        present = {side: any(s == status for s, _code in got)
                   for side, got in sides.items()}
        assert len(set(present.values())) == 1, (status, present)


@pytest.mark.parametrize("name,distrust", [
    ("factorial.vera", False),
    ("safe_divide.vera", False),
    ("refinement_types.vera", False),
    ("factorial.vera", True),
])
def test_contract_testing_reports_what_vera_test_reports(
    name: str, distrust: bool,
) -> None:
    path = EXAMPLES / name
    tested = pipeline.contract_test(path, trials=5, distrust=distrust)
    flags = ["--distrust"] if distrust else []
    envelope = pipeline.cli("test", "--json", "--trials", "5", *flags, path).json()
    assert tested.ok == envelope["ok"]
    summary = tested.result.summary
    assert {k: getattr(summary, k) for k in envelope["summary"]} == (
        envelope["summary"])
    assert [(f.fn_name, f.category) for f in tested.result.functions] == [
        (f["name"], f["category"]) for f in envelope["functions"]]


def test_the_corpus_is_all_there() -> None:
    """The differential above is over the whole corpus, not whatever a glob
    happened to find: every manifest entry and every example is a cell, but
    the programs the manifest declares refused at parse."""
    assert UNPARSED
    assert len(CORPUS) == (len(MANIFEST) - len(UNPARSED)
                           + len(list(EXAMPLES.glob("*.vera"))))
    assert len(PINNED_RUNS) > 100


# =====================================================================
# The CLI in process is the CLI
# =====================================================================


_HELLO = EXAMPLES / "hello_world.vera"
_FACTORIAL = EXAMPLES / "factorial.vera"


@pytest.mark.parametrize("args", [
    ("check", _HELLO),
    ("check", "--json", _FACTORIAL),
    ("verify", _FACTORIAL),
    ("verify", "--json", _FACTORIAL),
    ("compile", "--wat", _HELLO),
    ("run", _HELLO),
    ("run", "--json", _FACTORIAL, "--fn", "factorial", "--", "5"),
    ("check", ROOT / "no-such-file.vera"),
], ids=lambda a: " ".join(Path(x).name if isinstance(x, Path) else x for x in a))
def test_cli_in_process_prints_what_the_cli_process_prints(
    args: tuple[str | Path, ...],
) -> None:
    argv = [os.fspath(a) for a in args]
    process = subprocess.run(
        [sys.executable, "-m", "vera.cli", *argv],
        capture_output=True, text=True, encoding="utf-8", check=False,
        cwd=ROOT, stdin=subprocess.DEVNULL, timeout=300,
    )
    mine = pipeline.cli(*argv)
    assert (mine.returncode, mine.stdout, mine.stderr) == (
        process.returncode, process.stdout, process.stderr)


#: A test file whose stage, or whose command, does not return within its
#: budget.  The spin stops by itself after 60 s, so a watchdog that does not
#: fire leaves a run that ends, and fails the assertions below, rather than a
#: worker that spins for ever.
_A_HANG = '''\
import time

import vera.cli
import vera.prelude
from tests import pipeline

_SOURCE = (
    "public fn f(@Int -> @Int)\\n  requires(true)\\n  ensures(true)\\n"
    "  effects(pure)\\n{\\n  @Int.0\\n}\\n")


# Each stage test makes one ordinary call before it lowers the budget: a
# process's first call also parses the library, and the budget is for the
# stage that hangs.
def _spin(*args, **kwargs):
    deadline = time.monotonic() + 60
    while time.monotonic() < deadline:
        pass


def _deep(n):
    return 0 if n == 0 else _deep(n - 1) + 1


def _spin_in_recursion(*args, **kwargs):
    deadline = time.monotonic() + 60
    while time.monotonic() < deadline:
        _deep(500)


def test_a_stage_past_its_budget(monkeypatch):
    pipeline.verify(_SOURCE)
    monkeypatch.setattr(pipeline, "DEFAULT_BUDGET_S", 2.0, raising=False)
    monkeypatch.setattr(pipeline, "_verify_program", _spin)
    pipeline.verify(_SOURCE)


def test_a_stage_past_its_budget_after_a_slow_start(monkeypatch):
    real = vera.prelude._parse_source
    slept = []

    def slow(*args, **kwargs):
        if not slept:
            slept.append(1)
            time.sleep(3)
        return real(*args, **kwargs)

    monkeypatch.setattr(vera.prelude, "_parse_source", slow)
    test_a_stage_past_its_budget(monkeypatch)


def test_a_stage_in_recursion_past_its_budget(monkeypatch):
    pipeline.verify(_SOURCE)
    monkeypatch.setattr(pipeline, "DEFAULT_BUDGET_S", 2.0, raising=False)
    monkeypatch.setattr(pipeline, "_verify_program", _spin_in_recursion)
    pipeline.verify(_SOURCE)


def test_a_command_past_its_budget(monkeypatch, tmp_path):
    monkeypatch.setattr(pipeline, "DEFAULT_BUDGET_S", 2.0, raising=False)
    monkeypatch.setattr(vera.cli, "cmd_check", _spin)
    path = tmp_path / "f.vera"
    path.write_text(_SOURCE, encoding="utf-8")
    pipeline.cli("check", path)
'''


#: A plugin that lays a process's streams out as an execnet worker on Windows
#: does, which is what pytest-xdist starts there: the stderr the process
#: started with moves to a descriptor of its own, wrapped as `sys.stderr`, and
#: descriptor 2 goes to the null device.  Loaded before pytest captures
#: anything, as the worker's bootstrap runs before pytest does.
_WINDOWS_WORKER = '''\
import os
import sys

sys.stderr = os.fdopen(os.dup(2), "w", 1)
_null = os.open(os.devnull, os.O_WRONLY)
os.dup2(_null, 2)
os.close(_null)
'''


@pytest.mark.parametrize(("hang", "runner"), [
    ("test_a_stage_past_its_budget", ("-n", "1")),
    ("test_a_command_past_its_budget", ("-n", "1")),
    ("test_a_stage_past_its_budget", ("-p", "no:xdist")),
    ("test_a_stage_past_its_budget", ("-p", "no:xdist", "-p", "_windows_worker")),
    ("test_a_stage_past_its_budget_after_a_slow_start", ("-p", "no:xdist")),
], ids=["stage-xdist", "command-xdist", "stage-plain", "stage-windows-worker",
        "stage-slow-start"])
def test_a_call_past_its_budget_ends_its_run_naming_the_test(
    hang: str, runner: tuple[str, ...], tmp_path: Path,
) -> None:
    """A stage call, or a command, that does not return within its budget
    ends the process that runs it, after writing every thread's traceback to
    the stderr the run started with; under pytest-xdist the report names the
    test the worker was running.  The repository's conftest is loaded, as
    every run of the suite loads it, because it is what hands the watchdog
    that stderr, on every platform: the last cell lays the streams out as a
    pytest-xdist worker on Windows has them, where descriptor 2 is the null
    device."""
    test_file = tmp_path / "test_a_hang.py"
    test_file.write_text(_A_HANG, encoding="utf-8")
    (tmp_path / "_windows_worker.py").write_text(_WINDOWS_WORKER, encoding="utf-8")
    env = {name: value for name, value in os.environ.items()
           if not name.startswith(("GIT_", "PYTEST_", "COV_CORE_"))}
    env["PYTHONPATH"] = os.pathsep.join(
        [str(tmp_path), *filter(None, [env.get("PYTHONPATH")])])
    started = time.monotonic()
    proc = subprocess.run(
        [sys.executable, "-m", "pytest", "-q", "-p", "no:cacheprovider",
         *runner, "-p", "tests.conftest", "--rootdir", str(tmp_path),
         f"{test_file}::{hang}"],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
        cwd=ROOT, env=env, timeout=120, check=False,
    )
    elapsed = time.monotonic() - started
    output = proc.stdout + proc.stderr
    assert "Timeout (0:00:02)!" in output and "in _spin" in output, output
    assert elapsed < 45, (elapsed, output)
    if runner[0] == "-n":
        assert f"crashed while running 'test_a_hang.py::{hang}'" in output, output
    else:
        assert proc.returncode == 1, output


#: The frames a dump writes of one thread, `MAX_FRAME_DEPTH` in CPython's
#: `Python/traceback.c`.  Of a deeper stack Python 3.12 writes "  ..." after
#: them and 3.13 writes nothing, so the count is what the versions share.
_DUMP_FRAME_LIMIT = 100


def _dump_is_whole(output: str, test_name: str) -> bool:
    """Whether a traceback dump read the whole stack of the thread that ran
    `test_name`: its frames reach the test, or, caught deeper in `_deep`'s
    recursion than a dump writes, they are every frame a dump writes of one
    thread.  A torn dump, a few frames of `_deep`, is neither."""
    for thread in output.replace("\r\n", "\n").split("\n\n"):
        frames = [line for line in thread.split("\n")
                  if line.startswith("  File ")]
        if any(line.endswith(f" in {test_name}") for line in frames):
            return True
        if (any(line.endswith(" in _deep") for line in frames)
                and len(frames) >= _DUMP_FRAME_LIMIT):
            return True
    return False


def _a_dump(frames: list[str], marker: str = "") -> str:
    """A two-thread dump as `faulthandler` lays it out: the watchdog's thread
    first, then the thread whose frames are `frames`, innermost first."""
    watchdog = ('Timeout (0:00:02)!\nCurrent thread 0x01 (most recent call '
                'first):\n  File "tests/pipeline.py", line 336 in _watch\n')
    stack = "".join(f'  File "test_a_hang.py", line 18 in {name}\n'
                    for name in frames)
    return f"{watchdog}\nThread 0x02 (most recent call first):\n{stack}{marker}"


def test_a_whole_dump_is_told_from_a_torn_one_on_every_python() -> None:
    """Python 3.13 ends the dump of a stack deeper than a dump writes after
    its hundredth frame, where 3.12 adds a "  ..." line: the repro below read
    that line, so under 3.13 it passed only when the watchdog caught the
    thread fewer than a hundred frames deep.  Both forms are a whole dump; a
    few frames of the recursion are not, and neither is a dump that never
    reaches the thread."""
    test = "test_a_stage_in_recursion_past_its_budget"
    deep = ["_deep"] * _DUMP_FRAME_LIMIT
    assert _dump_is_whole(_a_dump(deep, "  ...\n"), test)       # 3.12
    assert _dump_is_whole(_a_dump(deep), test)                   # 3.13
    assert _dump_is_whole(_a_dump(["_deep"] * 7 + ["_spin", test]), test)
    assert _dump_is_whole(_a_dump(["_spin", test]), test)
    assert not _dump_is_whole(_a_dump(["_deep"] * 7), test)
    assert not _dump_is_whole(_a_dump(deep[:-1]), test)
    assert not _dump_is_whole(_a_dump([]), test)
    # The watchdog's own thread, however deep, is not the thread in question.
    assert not _dump_is_whole(_a_dump(["_watch"] * 150), test)


def test_repro_a_call_past_its_budget_in_recursion_ends_its_run(
    tmp_path: Path,
) -> None:
    """A call that runs past its budget while its thread pushes and pops
    Python frames still ends the process, with a traceback naming where it
    was.  ``faulthandler``'s timer thread reads the other threads' frames
    without the GIL, so a dump of a thread in recursion races the frames it
    reads: it stopped after a few frames and exited, or stopped for good
    partway through a line, before the ``_exit`` that follows it, and the
    process ran on.  ``pipeline._Watchdog`` writes the traceback holding the
    GIL, and `faulthandler`'s timer is armed behind it.  One process, no
    pytest-xdist: a run that hung would leave no worker behind."""
    test_file = tmp_path / "test_a_hang.py"
    test_file.write_text(_A_HANG, encoding="utf-8")
    env = {name: value for name, value in os.environ.items()
           if not name.startswith(("GIT_", "PYTEST_", "COV_CORE_"))}
    proc = subprocess.run(
        [sys.executable, "-m", "pytest", "-q", "-p", "no:cacheprovider",
         "-p", "no:xdist", "-p", "tests.conftest", "--rootdir", str(tmp_path),
         f"{test_file}::test_a_stage_in_recursion_past_its_budget"],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
        cwd=ROOT, env=env, timeout=120, check=False,
    )
    output = proc.stdout + proc.stderr
    assert "Timeout (0:00:02)!" in output, output
    assert proc.returncode == 1, output
    assert _dump_is_whole(
        output, "test_a_stage_in_recursion_past_its_budget"), output


def test_budgets_nest_and_a_default_keeps_the_one_in_force(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """An inner budget is armed for its block and the enclosing one armed
    again for what it has left; a default inside a budget arms nothing, so a
    stage's call of the stages before it keeps its caller's budget; the
    outermost cancels the timer on every path out."""
    calls: list[tuple[object, ...]] = []
    monkeypatch.setattr(
        pipeline, "_arm", lambda seconds: calls.append(("arm", round(seconds))))
    monkeypatch.setattr(pipeline, "_disarm", lambda: calls.append(("cancel",)))
    with pipeline._budget(600):
        with pipeline._budget(None):
            pass
        with pipeline._budget(5):
            pass
    assert calls == [("arm", 600), ("arm", 5), ("arm", 600), ("cancel",)], calls
    calls.clear()
    with pytest.raises(ZeroDivisionError), pipeline._budget(None):
        _ = 1 / 0
    assert calls == [("arm", pipeline.DEFAULT_BUDGET_S), ("cancel",)], calls
    calls.clear()
    pipeline.verify(_FACTORIAL, budget_s=300)
    assert calls == [("arm", 300), ("cancel",)], calls


def test_a_budget_arms_the_watchdog_and_faulthandler_behind_it(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The watchdog thread is armed for the budget, and `faulthandler`'s
    timer for the budget and its grace, so the thread that holds the GIL to
    write the traceback goes first; both are cancelled on the way out."""
    calls: list[tuple[object, ...]] = []

    class Recording:
        def arm(self, seconds: float) -> None:
            calls.append(("watchdog", round(seconds)))

        def cancel(self) -> None:
            calls.append(("watchdog cancel",))

    monkeypatch.setattr(pipeline, "_watchdog", Recording())
    monkeypatch.setattr(
        pipeline.faulthandler, "dump_traceback_later",
        lambda seconds, **kwargs: calls.append(
            ("faulthandler", round(seconds), kwargs.get("exit"))))
    monkeypatch.setattr(
        pipeline.faulthandler, "cancel_dump_traceback_later",
        lambda: calls.append(("faulthandler cancel",)))
    with pipeline._budget(30):
        pass
    assert calls == [
        ("faulthandler", round(30 + pipeline.FAULTHANDLER_GRACE_S), True),
        ("watchdog", 30), ("watchdog cancel",), ("faulthandler cancel",),
    ], calls
    assert pipeline.FAULTHANDLER_GRACE_S > 0


@pytest.mark.parametrize(("seconds", "header"), [
    (2.0, "Timeout (0:00:02)!\n"),
    (0.5, "Timeout (0:00:00.500000)!\n"),
    (3725.25, "Timeout (1:02:05.250000)!\n"),
])
def test_the_watchdog_writes_faulthandlers_header(seconds: float, header: str) -> None:
    assert pipeline._timeout_header(seconds) == header


def test_a_budget_that_cannot_be_armed_leaves_none_in_force(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A timer that fails to arm raises, and leaves no deadline behind: one
    left on the stack would make every later default budget in the process
    keep it, and so arm nothing."""
    def refuse(seconds: float, **kwargs: object) -> None:
        raise ValueError("cannot arm")

    monkeypatch.setattr(pipeline.faulthandler, "dump_traceback_later", refuse)
    with pytest.raises(ValueError, match="cannot arm"), pipeline._budget(5):
        pass
    assert pipeline._deadlines == []


def test_cli_gives_back_what_it_borrows(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("VERA_W24_PROBE", "kept")
    monkeypatch.delenv("VERA_W24_ABSENT", raising=False)
    argv, stdin, stdout, stderr = sys.argv, sys.stdin, sys.stdout, sys.stderr
    result = pipeline.cli(
        "check", "--json", _HELLO,
        env={"VERA_W24_PROBE": None, "VERA_W24_ABSENT": "set"},
    )
    assert result.returncode == 0 and result.json()["ok"] is True
    assert (sys.argv, sys.stdin, sys.stdout, sys.stderr) == (
        argv, stdin, stdout, stderr)
    assert os.environ["VERA_W24_PROBE"] == "kept"
    assert "VERA_W24_ABSENT" not in os.environ


@pytest.mark.parametrize("code,status,printed", [
    (None, 0, ""), (0, 0, ""), (3, 3, ""), (True, 1, ""), (False, 0, ""),
    ("stopped", 1, "stopped\n"),
])
def test_an_exit_code_becomes_the_status_python_exits_with(
    code: object, status: int, printed: str,
    capsys: pytest.CaptureFixture[str],
) -> None:
    got = pipeline._exit_status(code)
    assert (got, type(got)) == (status, int)
    assert capsys.readouterr().err == printed


def test_cli_hands_the_command_its_stdin_and_environment(tmp_path: Path) -> None:
    program = tmp_path / "echo.vera"
    program.write_text(
        "public fn main(@Unit -> @Unit)\n"
        "  requires(true)\n  ensures(true)\n  effects(<IO>)\n"
        "{\n"
        "  match IO.read_line(()) {\n"
        "    Ok(@String) -> IO.print(@String.0),\n"
        "    Err(@String) -> IO.print(@String.0)\n"
        "  };\n"
        "  match IO.get_env(\"VERA_W24_PROBE\") {\n"
        "    Some(@String) -> IO.print(@String.0),\n"
        "    None -> IO.print(\"-\")\n"
        "  }\n"
        "}\n",
        encoding="utf-8",
    )
    ran = pipeline.cli("run", program, stdin=b"hello\n",
                       env={"VERA_W24_PROBE": "!"})
    assert (ran.returncode, ran.stdout) == (0, "hello!\n"), ran.stderr


def test_cli_writes_the_bytes_the_cli_process_writes(tmp_path: Path) -> None:
    """On bytes, as a pipe carries them: a text-mode capture of the process
    would read the carriage return as a newline, so a comparison of decoded
    text cannot tell the two apart.  They are the program's bytes, with a
    closing newline after the first."""
    program = tmp_path / "bytes.vera"
    program.write_text(
        "public fn main(@Unit -> @Unit)\n"
        "  requires(true)\n  ensures(true)\n  effects(<IO>)\n"
        "{\n"
        '  IO.print("a\\rb\\n→\\tc");\n'
        '  IO.stderr("note\\n")\n'
        "}\n",
        encoding="utf-8",
    )
    process = subprocess.run(
        [sys.executable, "-m", "vera.cli", "run", str(program)],
        capture_output=True, check=False, cwd=ROOT,
        stdin=subprocess.DEVNULL, timeout=300,
    )
    mine = pipeline.cli("run", program)
    assert (mine.returncode, mine.stdout_bytes, mine.stderr_bytes) == (
        process.returncode, process.stdout, process.stderr)
    assert (mine.stdout_bytes, mine.stderr_bytes) == (
        "a\rb\n→\tc\n".encode(), b"note\n")


def test_repro_cli_reads_its_text_back_past_the_separator_it_names(
        tmp_path: Path) -> None:
    """A command's text is the same whatever separator its streams write, on
    any platform: stdout from `version`, stderr from a file that is not
    there."""
    for args in (("version",), ("check", tmp_path / "missing.vera")):
        plain = pipeline.cli(*args)
        windows = pipeline.cli(*args, newline="\r\n")
        assert "\n" in plain.stdout + plain.stderr
        assert (windows.returncode, windows.stdout, windows.stderr) == (
            plain.returncode, plain.stdout, plain.stderr)
        assert (windows.stdout_bytes, windows.stderr_bytes) == (
            plain.stdout.replace("\n", "\r\n").encode(),
            plain.stderr.replace("\n", "\r\n").encode())


def test_repro_a_streams_text_is_read_back_whatever_it_wrote() -> None:
    """`written_text` undoes what `_stream` did, for each separator a text
    stream can be opened with.  The text holds the carriage returns a command
    can write, which the separator leaves alone; a stream whose separator is
    itself a carriage return cannot tell the two apart, so it has none."""
    for newline in (None, "", "\n", "\r", "\r\n"):
        text = "a\n\nb\n" if newline == "\r" else "a\rb\r\n\nc\r"
        raw, stream = pipeline._stream(newline)
        stream.write(text)
        assert pipeline.written_text(raw.getvalue(), newline) == text, newline


# =====================================================================
# What a stage takes
# =====================================================================


def test_source_text_is_checked_as_the_file_it_came_from() -> None:
    text = _FACTORIAL.read_text(encoding="utf-8")
    assert pipeline.verify(text, file=str(_FACTORIAL)).envelope() == (
        pipeline.verify(_FACTORIAL).envelope())
    assert pipeline.check(text).file is None


def test_a_path_resolves_its_imports_and_source_text_does_not() -> None:
    path = EXAMPLES / "modules.vera"
    assert pipeline.check(path).ok
    assert pipeline.check(path).modules
    text = pipeline.check(path.read_text(encoding="utf-8"), file=str(path))
    assert text.modules is None and not text.ok


def test_modules_given_replace_resolution(tmp_path: Path) -> None:
    entry = pipeline.write_tree(tmp_path, {
        "main.vera": (
            "import lib(twice);\n\n"
            "public fn main(@Unit -> @Int)\n"
            "  requires(true)\n  ensures(true)\n  effects(pure)\n"
            "{\n  twice(21)\n}\n"),
        "lib.vera": (
            "module lib;\n\n"
            "public fn twice(@Int -> @Int)\n"
            "  requires(true)\n  ensures(true)\n  effects(pure)\n"
            "{\n  @Int.0 * 2\n}\n"),
    })
    resolved = pipeline.check(entry)
    assert resolved.ok and resolved.modules
    assert pipeline.run(entry).value == 42
    given = pipeline.run(entry.read_text(encoding="utf-8"),
                         modules=resolved.modules)
    assert given.value == 42


def test_compile_builds_the_module_vera_codegen_compile_builds() -> None:
    """The stage builds its own generator, to hand it back; the module it
    builds is the one the public function builds from the same tables."""
    path = EXAMPLES / "modules.vera"
    checked = pipeline.check(path)
    expected = codegen_compile(
        checked.typed, source=checked.source, file=checked.file)
    built = pipeline.compile(path)
    assert built.generator is not None
    assert built.wat == expected.wat


# =====================================================================
# Reading what a stage did not make
# =====================================================================


_UNPARSED = "public fn f(@Int -> @Int) {"
_ILL_TYPED = """public fn f(@Int -> @Bool)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Int.0
}
"""
_TRAPS = """public fn main(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Int = 0;
  10 / @Int.0
}
"""


def test_a_parse_error_is_a_result_and_reading_past_it_raises_it() -> None:
    checked = pipeline.check(_UNPARSED)
    assert not checked.ok
    assert [d.error_code for d in checked.errors] == ["E001"]
    with pytest.raises(ParseError):
        checked.program
    with pytest.raises(ParseError):
        pipeline.verify(_UNPARSED).result
    with pytest.raises(ParseError):
        pipeline.compile(_UNPARSED).result
    with pytest.raises(ParseError):
        pipeline.run(_UNPARSED).value


def test_a_refusing_check_stops_the_stages_after_it() -> None:
    verified = pipeline.verify(_ILL_TYPED)
    assert not verified.ok and not verified.ran
    with pytest.raises(pipeline.StageFailed, match="the check reported"):
        verified.result
    ran = pipeline.run(_ILL_TYPED, fn="f", args=[1])
    assert not ran.ok and ran.module is None and ran.returncode == 1
    with pytest.raises(pipeline.StageFailed):
        ran.value


def test_a_verify_of_a_program_the_check_refuses_raises(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """``verify`` runs on a program the check accepts, as ``vera verify``
    does: for one the check refuses, the verifier is not entered, reading
    the result raises, and no keyword runs it past the check.  The accepted
    program beside it enters the verifier, so the spy is not blind."""
    entered: list[str | None] = []
    real = pipeline._verify_program

    def spy(*args: Any, **kwargs: Any) -> Any:
        entered.append(kwargs.get("file"))
        return real(*args, **kwargs)

    monkeypatch.setattr(pipeline, "_verify_program", spy)
    assert pipeline.verify(_TRAPS, file="accepted.vera").ran
    assert entered == ["accepted.vera"]
    refused = pipeline.verify(_ILL_TYPED, file="refused.vera")
    assert not refused.ran and refused.checked.errors
    with pytest.raises(pipeline.StageFailed, match="the check reported"):
        refused.result
    with pytest.raises(TypeError, match="past_check"):
        pipeline.verify(_ILL_TYPED, file="refused.vera", past_check=True)
    assert entered == ["accepted.vera"]


def test_a_compile_of_a_program_the_check_refuses_raises(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """``compile`` and ``run`` generate code for a program the check
    accepts, as ``vera compile`` and ``vera run`` do: for one the check
    refuses, code generation is not entered, reading the module raises, and
    no keyword builds it past the check or without one.  The accepted
    program beside it enters code generation, so the spy is not blind."""
    entered: list[str | None] = []
    real = pipeline.CodeGenerator

    def spy(*args: Any, **kwargs: Any) -> Any:
        entered.append(kwargs.get("file"))
        return real(*args, **kwargs)

    monkeypatch.setattr(pipeline, "CodeGenerator", spy)
    assert pipeline.compile(_TRAPS, file="accepted.vera").ok
    assert entered == ["accepted.vera"]
    refused = pipeline.compile(_ILL_TYPED, file="refused.vera")
    assert refused.generator is None and refused.checked.errors
    with pytest.raises(pipeline.StageFailed, match="the check reported"):
        refused.result
    ran = pipeline.run(_ILL_TYPED, fn="f", args=[1], file="refused.vera")
    assert not ran.ok and ran.module is None
    with pytest.raises(TypeError, match="past_check"):
        pipeline.compile(_ILL_TYPED, file="refused.vera", past_check=True)
    with pytest.raises(TypeError, match="checked"):
        pipeline.compile(_ILL_TYPED, file="refused.vera", checked=False)
    with pytest.raises(TypeError, match="checked"):
        pipeline.run(_ILL_TYPED, fn="f", args=[1], file="refused.vera",
                     checked=False)
    assert entered == ["accepted.vera"]


def test_a_trap_is_a_result_and_reading_the_value_raises_it() -> None:
    ran = pipeline.run(_TRAPS)
    assert not ran.ok and ran.returncode == 1
    assert ran.trap is not None and ran.trap.kind == "divide_by_zero"
    with pytest.raises(WasmTrapError):
        ran.value


def test_every_compile_holds_the_call_indirect_table_invariant() -> None:
    """#1185, asserted on every module the stage builds."""
    with pytest.raises(AssertionError, match="#1185"):
        pipeline.assert_no_orphan_call_indirect(
            "(module\n  (func $:f\n    call_indirect (type 0)\n  )\n)")
    pipeline.assert_no_orphan_call_indirect(
        "(module\n  (table 1 funcref)\n  (func $:f\n    call_indirect (type 0)\n  )\n)")
    pipeline.assert_no_orphan_call_indirect("(module\n  (table 1 funcref)\n)")


def test_stderr_is_captured_as_vera_run_captures_it(
    capsys: pytest.CaptureFixture[str],
) -> None:
    source = (
        "public fn main(@Unit -> @Unit)\n"
        "  requires(true)\n  ensures(true)\n  effects(<IO>)\n"
        "{\n  IO.stderr(\"note\")\n}\n")
    assert pipeline.run(source).stderr == "note"
    assert capsys.readouterr().err == ""
    assert pipeline.run(source, capture_stderr=False).stderr == ""
    assert capsys.readouterr().err == "note"


# =====================================================================
# The checks a module holds
# =====================================================================

#: A module whose record holds four trap kinds from six emitters, at two
#: paths, in five functions (a lifted closure and two clones of one generic
#: among them) and none in a sixth, so each filter keeps a strict part of the
#: record that is not empty.
_CHECKED_MODULE = """\
type Pos = { @Int | @Int.0 > 0 };

private forall<T> fn pick(@T, @Int -> @T)
  requires(true) ensures(true) effects(pure)
{
  let @Int = 10 / @Int.0;
  @T.0
}

public fn f(@Tuple<Pos, Int>, @Int -> @Nat)
  requires(@Int.0 != 3) ensures(true) effects(pure)
{
  let @Nat = @Int.0;
  @Nat.0
}

public fn g(@Nat, @Int -> @Int)
  requires(true) ensures(true) effects(pure)
{
  let @Bool = pick(true, @Int.0);
  let @Array<Int> = array_map([1, 2], fn(@Int -> @Int) effects(pure) { @Int.0 + 1 });
  @Nat.0 + pick(@Int.0, 1)
}

public fn h(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{
  @Int.0
}
"""


@pytest.mark.parametrize(("filters", "keep"), [
    ({"kind": "overflow"}, lambda c: c.kind == "overflow"),
    ({"kind": "contract_violation"}, lambda c: c.kind == "contract_violation"),
    ({"emitter": "wasm/operators.py:_translate_binary"},
     lambda c: c.emitter == "wasm/operators.py:_translate_binary"),
    ({"obligation": "call_pre"}, lambda c: "call_pre" in c.obligations),
    ({"obligation": "int_overflow"}, lambda c: "int_overflow" in c.obligations),
    ({"function": "pick$Int"}, lambda c: c.function == "pick$Int"),
    ({"function": "anon_0"}, lambda c: c.function == "anon_0"),
    ({"path": ("Tuple.0",)}, lambda c: c.path == ("Tuple.0",)),
    ({"path": ()}, lambda c: c.path == ()),
    ({"kind": "overflow", "function": "g"},
     lambda c: c.kind == "overflow" and c.function == "g"),
    ({"kind": "contract_violation", "obligation": "refine_bind",
      "path": ("Tuple.0",)},
     lambda c: c.obligations == ("refine_bind",) and c.path == ("Tuple.0",)),
], ids=["kind", "the-contract-kind", "emitter", "an-obligation-of-two",
        "obligation", "a-clone", "a-closure", "path", "the-empty-path",
        "kind-and-function", "three-at-once"])
def test_each_filter_keeps_the_checks_it_names(
    filters: dict[str, Any], keep: Callable[[EmittedCheck], bool],
) -> None:
    result = pipeline.compile(_CHECKED_MODULE).result
    found = pipeline.checks(result, **filters)
    assert found == tuple(c for c in result.emitted_checks if keep(c))
    assert 0 < len(found) < len(result.emitted_checks), found


def test_no_filter_is_the_whole_record() -> None:
    result = pipeline.compile(_CHECKED_MODULE).result
    assert pipeline.checks(result) == tuple(result.emitted_checks)
    assert len(result.emitted_checks) == 9


def test_a_function_with_no_check_holds_none() -> None:
    result = pipeline.compile(_CHECKED_MODULE).result
    assert pipeline.checks(result, function="h") == ()


def test_the_prelude_filter_tells_the_prelude_from_the_program() -> None:
    """A program calling `json_array_length` carries that library function's
    check beside its own one, and no check of a library function it does not
    reach (#1731)."""
    result = pipeline.compile(
        "public fn f(@Int -> @Int)\n"
        "  requires(true) ensures(true) effects(pure)\n"
        "{\n  let @Nat = @Int.0;\n  json_array_length(JArray([JNull]))\n}\n",
    ).result
    ours = pipeline.checks(result, prelude=False)
    assert [(c.function, c.kind) for c in ours] == [("f", "nat_guard")]
    theirs = pipeline.checks(result, prelude=True)
    assert [(c.function, c.kind) for c in theirs] == [
        ("json_array_length", "contract_violation")], theirs
    assert all(c.prelude for c in theirs), theirs


@pytest.mark.parametrize("filters", [
    {"kind": "nat_undreflow"},
    {"kind": "heap_exhausted"},
    {"kind": "unreachable"},
    {"emitter": "wasm/operators.py:_emit_nat_sub"},
    {"emitter": "codegen/assembly.py:heap_trap"},
    {"obligation": "nat_sbu"},
], ids=["a-misspelt-kind", "a-kind-no-site-records", "a-kind-no-check-raises",
        "a-misspelt-emitter", "an-emitter-no-site-records",
        "a-misspelt-obligation"])
def test_a_filter_no_recorded_check_can_carry_is_refused(
    filters: dict[str, str],
) -> None:
    """An absence asked with a misspelt filter, or of a check the record never
    holds, would hold whatever the module does."""
    result = pipeline.compile(_CHECKED_MODULE).result
    with pytest.raises(ValueError, match="no recorded check"):
        pipeline.checks(result, **filters)


@pytest.mark.parametrize("function", ["pick", "nowhere"])
def test_a_function_the_module_does_not_define_is_refused(function: str) -> None:
    """`pick` is a generic, so the module defines only its clones."""
    result = pipeline.compile(_CHECKED_MODULE).result
    with pytest.raises(AssertionError, match=f"\\${function}"):
        pipeline.checks(result, function=function)


def test_the_compile_stage_reads_its_own_record() -> None:
    compiled = pipeline.compile(_CHECKED_MODULE)
    assert compiled.checks(kind="overflow", function="g") == pipeline.checks(
        compiled.result, kind="overflow", function="g")
    with pytest.raises(pipeline.StageFailed):
        pipeline.compile(_ILL_TYPED).checks()
