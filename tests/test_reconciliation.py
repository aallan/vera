"""The verifier's runtime-guard claims reconciled with the checks code
generation emits (the audit's T2a): :mod:`vera.reconcile`, ``vera verify``,
which runs the join unless ``--no-reconcile``, and the corpus gate
``scripts/check_reconciliation.py``.

Four layers:

* **The corpus.**  One test per program of the gate's corpus — every
  conformance program in the manifest, every example, and the library
  modules beside them — runs check, verify, compile and the join in process
  and fails on a mismatch the gate's ``KNOWN`` allowlist does not list, or
  on a program stopping before the join where the manifest says it should
  not.
* **The allowlist, as strict xfails.**  Every ``KNOWN`` entry (and every
  entry for an issue's own repro, below) is a test asserting that its
  mismatch is GONE.  It fails today, which is the expected failure; the day
  the issue is fixed it passes, a strict xfail turns that into a failure,
  and the entry has to come out.
* **The join's rules.**  Each location class's pairing is load-bearing: a
  real program's pair, with its check (or its record) taken away, becomes
  the mismatch the rule exists to report.
* **The command.**  ``vera verify`` in process, in both output modes, with
  the join (the default) and without it (``--no-reconcile``): what the
  second takes away is exactly what the join adds, a typed hole skips the
  join with W005, and the flags are refused where they cannot be
  honoured.
"""
from __future__ import annotations

import importlib.util
import json
import re
import sys
from dataclasses import replace
from pathlib import Path
from types import ModuleType

import pytest

from tests import pipeline
from tests.corpus_helpers import UNPARSED, parses
from tests.kept import kept
from tests.verifier_helpers import ALL_EXAMPLES, EXAMPLES_DIR
from vera.cli import cmd_verify
from vera.obligations.core import ProofObligation
from vera.reconcile import (
    EMITTERS_BY_KIND,
    EXCLUDED_KINDS,
    OBLIGATION_KINDS,
    ReconcileRun,
    join,
    mismatch_diagnostics,
    reconcile_file,
)

ROOT = Path(__file__).resolve().parents[1]


def _load_gate() -> ModuleType:
    """``scripts/check_reconciliation.py``, loaded by path, registered in
    ``sys.modules`` first so its dataclasses resolve their annotations."""
    key = "_reconciliation_gate"
    if key in sys.modules:
        return sys.modules[key]
    spec = importlib.util.spec_from_file_location(
        key, ROOT / "scripts" / "check_reconciliation.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[key] = module
    spec.loader.exec_module(module)
    return module


GATE = _load_gate()
PROGRAMS = GATE.corpus()


@kept
def _run(path: Path) -> ReconcileRun:
    """One program through the pipeline, kept for the tests that read it."""
    return reconcile_file(path)


def _keys(program: object, run: ReconcileRun) -> set[tuple[str, str, str, str]]:
    return {GATE.mismatch_key(program, m) for m in run.mismatches}


# =====================================================================
# The corpus
# =====================================================================

def test_the_corpus_holds_every_manifest_program_and_example() -> None:
    """The parametrisation below is the manifest and the examples, so a
    glob that stopped matching cannot pass over nothing."""
    manifest = json.loads(
        (ROOT / "tests" / "conformance" / "manifest.json")
        .read_text(encoding="utf-8"))
    rels = {p.rel for p in PROGRAMS}
    for entry in manifest:
        held = f"tests/conformance/{entry['file']}" in rels
        assert held == parses(ROOT / "tests" / "conformance" / entry["file"]), (
            entry["file"])
    for name in ALL_EXAMPLES:
        assert (EXAMPLES_DIR / name).resolve().relative_to(ROOT).as_posix() in rels
    assert sum(p.negative for p in PROGRAMS) == sum(
        bool(e.get("expected_error")) for e in manifest) - len(UNPARSED)


@pytest.mark.parametrize("program", PROGRAMS, ids=lambda p: p.rel)
def test_program_reconciles(program: object) -> None:
    """No mismatch outside ``KNOWN``, no two mismatches sharing one key, and
    no stop before the join, or arrival at it, that the manifest and the
    gate's tables do not declare."""
    run = _run(program.path)  # type: ignore[attr-defined]
    if run.reconciliation is None:
        assert GATE.stop_problem(program, run) is None, (
            GATE.stop_problem(program, run))
        return
    assert GATE.joined_problem(program) is None, GATE.joined_problem(program)
    assert not GATE.shared_keys(program, run.mismatches), (
        GATE.shared_keys(program, run.mismatches))
    known = {entry.key() for entry in GATE.KNOWN}
    unexpected = sorted(_keys(program, run) - known)
    assert not unexpected, (
        "mismatches no KNOWN entry names (file the class's issue, or "
        f"extend it, and add the entry): {unexpected}\n"
        + "\n".join(f"  {m.kind} {m.obligation} {m.line}:{m.column} "
                    f"{m.function}: {m.detail}" for m in run.mismatches))


def _known_id(entry: object) -> str:
    return (f"#{entry.issue}-{entry.kind}-{entry.obligation}-"  # type: ignore[attr-defined]
            f"{entry.site}")  # type: ignore[attr-defined]


@pytest.mark.parametrize("entry", [
    pytest.param(
        entry, id=_known_id(entry),
        marks=pytest.mark.xfail(
            strict=True, raises=AssertionError,
            reason=f"#{entry.issue}: {entry.kind} {entry.obligation} at "
                   f"{entry.site}"),
    )
    for entry in GATE.KNOWN
])
def test_known_mismatch_is_fixed(entry: object) -> None:
    """Fails while the mismatch stands (the expected failure).  When the
    issue is fixed this passes, the strict xfail reports it, and the entry
    comes out of ``KNOWN``."""
    program = next(p for p in PROGRAMS if p.rel == entry.program)  # type: ignore[attr-defined]
    run = _run(program.path)
    assert run.reconciliation is not None, run.check_errors or run.compile_errors
    assert entry.key() not in _keys(program, run)  # type: ignore[attr-defined]


def test_known_names_each_mismatch_once_and_only_corpus_programs() -> None:
    keys = [entry.key() for entry in GATE.KNOWN]
    assert len(keys) == len(set(keys))
    rels = {p.rel for p in PROGRAMS}
    assert {entry.program for entry in GATE.KNOWN} <= rels
    for entry in GATE.KNOWN:
        assert entry.kind in (
            "recorded_unguarded", "guarded_unrecorded", "no_mapping")
        assert re.fullmatch(r"[\w.]+\.vera:\d+:\d+", entry.site), entry.site


class _Stopped:
    """A run that stopped before the join, as `stop_problem` reads one."""

    def __init__(self, check_errors: list[str], compile_errors: list[str]):
        self.check_errors = check_errors
        self.compile_errors = compile_errors


def test_only_a_declared_program_may_stop_at_compile() -> None:
    """A program the manifest declares at level `check` still compiles
    today; one that stopped compiling would drop out of the join, so only a
    program `COMPILE_STOPS` names may stop there."""
    manifest = json.loads(
        (ROOT / "tests" / "conformance" / "manifest.json")
        .read_text(encoding="utf-8"))
    at_check = {f"tests/conformance/{e['file']}" for e in manifest
                if e.get("level") == "check" and not e.get("expected_error")}
    assert set(GATE.COMPILE_STOPS) <= at_check
    program = next(p for p in PROGRAMS
                   if p.rel in at_check and p.rel not in GATE.COMPILE_STOPS)
    refused = _Stopped([], ["E602: an unsupported construct"])
    assert GATE.stop_problem(program, refused) is not None
    declared = next(p for p in PROGRAMS if p.rel in GATE.COMPILE_STOPS)
    assert GATE.stop_problem(declared, refused) is None
    assert GATE.joined_problem(declared) is not None


def test_two_mismatches_at_one_key_are_a_problem() -> None:
    """A `KNOWN` entry names one mismatch: a second at its key — another
    emitter's, another clone's — is reported, not absorbed.  The corpus has
    none since the obligation table (#1695), so the two are made here."""
    from vera.reconcile import Mismatch

    program = PROGRAMS[0]
    mismatch = Mismatch(
        kind="guarded_unrecorded", obligation="div_zero",
        file=str(program.path), line=3, column=5, function="f")
    assert GATE.shared_keys(program, [mismatch]) == []
    second = replace(mismatch, function=mismatch.function + "$clone")
    assert GATE.shared_keys(program, [mismatch, second])


def _open_bug_issues() -> set[int]:
    """The issue numbers KNOWN_ISSUES.md's Bugs table lists — the open
    `bug` issues, one row each."""
    text = (ROOT / "KNOWN_ISSUES.md").read_text(encoding="utf-8")
    section = text.split("## Bugs", 1)[1].split("\n## ", 1)[0]
    return {int(n) for n in re.findall(r"\[#(\d+)\]\(", section)}


def test_every_allowlisted_issue_is_an_open_bug() -> None:
    """An entry names an OPEN bug: a closed issue's row leaves the Bugs
    table, and an entry still citing it would excuse a mismatch nobody is
    tracking."""
    cited = {entry.issue for entry in GATE.KNOWN}
    assert cited <= _open_bug_issues(), sorted(cited - _open_bug_issues())


# =====================================================================
# The issues' own repros
# =====================================================================

#: The open issues whose mismatch no corpus program shows, each by the
#: repro its issue gives, keyed by the issue's number (and a suffix where an
#: issue holds more than one).
REPROS: dict[str, str] = {
    "1607": """\
private fn pos(@Array<Int> -> @Array<Int>)
  requires(true)
  ensures(forall(@Nat, array_length(@Array<Int>.result), fn(@Nat -> @Bool) effects(pure) { @Array<Int>.result[@Nat.0] > 0 }))
  effects(pure)
{
  @Array<Int>.0
}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  let @Array<Int> = pos([-5]);
  IO.print(int_to_string(@Array<Int>.0[0]))
}
""",
    "1530": """\
public fn f(@Nat -> @Nat)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(<Exn<Int>>)
{
  if @Nat.0 > 5 then { 0 } else { f(@Nat.0 + 1) }
}

public fn main(@Unit -> @Nat)
  requires(true)
  ensures(true)
  effects(pure)
{
  handle[Exn<Int>] {
    throw(@Int) -> { 0 }
  } in {
    f(1)
  }
}
""",
    # #1582's own repro was a widening inside an `assume`; the widening has
    # nothing to check since v0.2.3, and an overflow inside one is the
    # class's live member: recorded `tier3`, and no check can answer it.
    "1582": """\
public fn f(@Array<Int>, @Bool -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  assume({ let @Nat = array_length(@Array<Int>.0) - 1; @Nat.0 >= 0 });
  7
}
""",
    "1608": """\
private fn h(@Map<String, Nat> -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  7
}

public fn g(@Float64 -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  h(map_insert(map_new(), "k", float_to_int(@Float64.0)))
}
""",
    "1613": """\
public fn g(@Float64 -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Tuple<Option<Nat>, Int> = Tuple(Some(float_to_int(@Float64.0)), 3);
  7
}
""",
}

#: (issue, repro, mismatch kind, obligation kind, line, column): the
#: mismatch each repro showed before the obligation table's second half
#: (#1695), whose instances #1530, #1582, #1607, #1608 and #1613 the repro
#: keys name.  The verifier discharges the table's rows and the join keys on
#: row identity, so none is reported (`test_repro_mismatch_is_fixed`).
_REPRO_FIXED: tuple[tuple[int, str, str, str, int, int], ...] = (
    (1695, "1607", "recorded_unguarded", "ensures", 3, 3),
    (1695, "1607", "recorded_unguarded", "index_bounds", 3, 92),
    (1695, "1530", "recorded_unguarded", "decreases", 4, 3),
    (1695, "1582", "recorded_unguarded", "int_overflow", 6, 23),
    (1695, "1608", "guarded_unrecorded", "nat_bind", 14, 32),
    (1695, "1613", "guarded_unrecorded", "component_coercion", 6, 45),
)


@pytest.fixture(scope="session")
def repro_dir(tmp_path_factory: pytest.TempPathFactory) -> Path:
    directory = tmp_path_factory.mktemp("reconcile_repros")
    for issue, source in REPROS.items():
        (directory / f"repro_{issue}.vera").write_text(source, encoding="utf-8")
    return directory


def _repro(repro_dir: Path, name: str) -> ReconcileRun:
    run = _run(repro_dir / f"repro_{name}.vera")
    assert run.reconciliation is not None, (
        run.check_errors or run.compile_errors)
    return run


def _repro_keys(run: ReconcileRun) -> set[tuple[str, str, int, int]]:
    return {(m.kind, m.obligation, m.line, m.column) for m in run.mismatches}


@pytest.mark.parametrize("name", sorted(REPROS))
def test_repro_reconciles(repro_dir: Path, name: str) -> None:
    """Each repro reconciles: its records and checks name the same rows."""
    run = _repro(repro_dir, name)
    assert _repro_keys(run) == set(), sorted(_repro_keys(run))


@pytest.mark.parametrize("entry", [
    pytest.param(entry, id=f"#{entry[0]}-repro{entry[1]}-{entry[2]}-{entry[3]}")
    for entry in _REPRO_FIXED
])
def test_repro_mismatch_is_fixed(
    repro_dir: Path, entry: tuple[int, str, str, str, int, int],
) -> None:
    _issue, repro, kind, obligation, line, column = entry
    run = _repro(repro_dir, repro)
    assert (kind, obligation, line, column) not in _repro_keys(run)


def test_1613_payload_is_obligated_and_guarded(repro_dir: Path) -> None:
    """#1613's two sides were silent TOGETHER, so the join had nothing to
    disagree about; its pin is the pair the fix produces — a `nat_bind`
    record on the payload's line answered by a check."""
    run = _repro(repro_dir, "1613")
    assert run.reconciliation is not None
    assert any(record.kind == "nat_bind" and record.line == 6
               for record, _ in run.reconciliation.pairs)


# =====================================================================
# The join's rules, each shown load-bearing on a real program
# =====================================================================

def test_every_obligation_kind_but_state_decl_has_an_emitter() -> None:
    """The kind map is read off the trap registry: every kind but the one
    with no guard concept (`state_decl`, a refusal) is some emitter's
    runtime half, so no kind's records fall through to `no_mapping` today.  One
    emitter kind answers no obligation kind: `component_coercion`, the
    guard of a composite coercion (#1542's shape), whose checks are W004
    until #1695's obligation table records the coercion."""
    assert EXCLUDED_KINDS == frozenset({"state_decl"})
    assert set(EMITTERS_BY_KIND) == (
        set(OBLIGATION_KINDS) - EXCLUDED_KINDS) | {"component_coercion"}
    assert not EXCLUDED_KINDS & set(EMITTERS_BY_KIND)


def _rejoin(run: ReconcileRun, *, records: list[ProofObligation] | None = None,
            checks: list[object] | None = None) -> object:
    """The join over *run*'s program with its records or checks replaced."""
    assert run.verify_result is not None and run.compile_result is not None
    assert run.program is not None
    verify_result = run.verify_result if records is None else replace(
        run.verify_result, obligations=records)
    compile_result = run.compile_result if checks is None else replace(
        run.compile_result, emitted_checks=checks)
    return join(verify_result, compile_result, program=run.program,
                file=str(run.path), resolved_modules=run.resolved_modules)


def _example(name: str) -> ReconcileRun:
    run = _run(EXAMPLES_DIR / name)
    assert run.reconciliation is not None
    return run


#: One real pair per location class: (program, record kind, record line).
#: The corpus holds no binder pair since the widening went (v0.2.3), so the
#: binder case is `_BINDERS`'s, written to a temporary file.
_RULE_CASES = [
    ("examples/factorial.vera", "int_overflow", 12),                 # value
    ("tests/conformance/ch05_closure_nat_return.vera", "nat_bind", 25),
    #                                          value: a join's arms
    ("<binders>", "nat_bind", 21),                                    # binder
    ("tests/conformance/ch09_inference.vera", "call_pre", 18),
    #                                          clause: callee prologue
    ("tests/conformance/ch05_decreases_guard.vera", "decreases", 8),  # clause
    ("tests/conformance/ch02_byte_refinement.vera", "refine_bind", 55),
    #                                                         parameter
    ("tests/conformance/ch02_byte_refinement.vera", "refine_bind", 30),
    #                                                         return
]


def _pair(path: str, kind: str, line: int,
          tmp_path: Path | None = None) -> tuple[ReconcileRun, list]:
    if path == "<binders>":
        assert tmp_path is not None
        run = _written(tmp_path, "binders.vera", _BINDERS)
    else:
        run = _run(ROOT / path)
    assert run.reconciliation is not None
    pairs = [(r, c) for r, c in run.reconciliation.pairs
             if r.kind == kind and r.line == line]
    assert pairs, f"{path} has no {kind} pair on line {line}"
    return run, pairs


@pytest.mark.parametrize(("path", "kind", "line"), _RULE_CASES)
def test_taking_the_check_away_leaves_the_record_unguarded(
    path: str, kind: str, line: int, tmp_path: Path,
) -> None:
    """A paired record, its answering checks removed, is
    `recorded_unguarded`: the pairing the rule made is what kept it clean."""
    run, pairs = _pair(path, kind, line, tmp_path)
    record = pairs[0][0]
    gone = {id(c) for r, c in pairs if r is record}
    checks = [c for c in run.compile_result.emitted_checks  # type: ignore[union-attr]
              if id(c) not in gone]
    result = _rejoin(run, checks=checks)
    assert any(m.kind == "recorded_unguarded" and m.obligation == kind
               and (m.line, m.column) == (record.line, record.column)
               for m in result.mismatches), result.mismatches


@pytest.mark.parametrize(("path", "kind", "line"), [
    ("tests/conformance/ch05_decreases_guard.vera", "decreases", 8),
    ("examples/maximum_syntax.vera", "int_overflow", 235),
])
def test_every_copy_of_a_site_needs_its_own_check(
    path: str, kind: str, line: int,
) -> None:
    """A site evaluated at several places (a measure at the entry and at
    each self tail call, a `State` clause at each operation call) is one
    record naming a row per place, and each row needs its own check (#1695,
    A3): the check of one copy answers that copy alone.  With one copy's
    checks taken away and the others' kept, the record is
    `recorded_unguarded`."""
    run = _run(ROOT / path)
    assert run.verify_result is not None and run.compile_result is not None
    record = next(r for r in run.verify_result.obligations
                  if r.kind == kind and r.line == line)
    assert len(record.rows) >= 2, record.rows
    by_row = {rid: [c for c in run.compile_result.emitted_checks if c.row == rid]
              for rid in record.rows}
    assert all(by_row.values()), by_row
    gone = {id(c) for c in by_row[record.rows[-1]]}
    checks = [c for c in run.compile_result.emitted_checks if id(c) not in gone]
    result = _rejoin(run, checks=checks)
    assert any(m.kind == "recorded_unguarded" and m.obligation == kind
               and (m.line, m.column) == (record.line, record.column)
               for m in result.mismatches), result.mismatches


@pytest.mark.parametrize(("path", "kind", "line"), [
    case for case in _RULE_CASES if case[1] != "call_pre"])
def test_taking_the_record_away_leaves_the_check_unrecorded(
    path: str, kind: str, line: int, tmp_path: Path,
) -> None:
    """The reverse: the record removed, the check it answered is
    `guarded_unrecorded`, since no other record accounts for it."""
    run, pairs = _pair(path, kind, line, tmp_path)
    _record, check = pairs[0]
    # Every record of the check's row, and of each row its check answers (a
    # parameter's entry row answers each call's argument row).
    table = run.verify_result.table  # type: ignore[union-attr]
    assert table is not None and check.row is not None
    answered = {r.id for r in table.rows
                if (found := table.answered(r)) is not None and found.id == check.row}
    records = [r for r in run.verify_result.obligations  # type: ignore[union-attr]
               if not set(r.rows) & (answered | {check.row})]
    result = _rejoin(run, records=records)
    assert any(
        m.kind == "guarded_unrecorded"
        and (m.line, m.column, m.function) == (check.line, check.column,
                                               check.function)
        for m in result.mismatches), result.mismatches


def test_a_prologue_check_is_also_its_own_requires_record(
    tmp_path: Path,
) -> None:
    """A precondition's prologue check answers its function's `requires`
    record as well as every caller's `call_pre`: without the call site's
    record it is still accounted for."""
    run = _written(tmp_path, "prologue.vera", """\
private fn shown(@Int -> @Bool)
  requires(string_length(show(@Int.0)) > 0)
  ensures(true)
  effects(pure)
{
  true
}

public fn main(@Unit -> @Bool)
  requires(true)
  ensures(true)
  effects(pure)
{
  shown(5)
}
""")
    assert run.reconciliation is not None
    ((record, check),) = [(r, c) for r, c in run.reconciliation.pairs
                          if r.kind == "call_pre"]
    records = [r for r in run.verify_result.obligations  # type: ignore[union-attr]
               if r is not record]
    result = _rejoin(run, records=records)
    assert not any(m.kind == "guarded_unrecorded" for m in result.mismatches)
    # `shown`'s own `requires` is Tier 3 (E521), so it is a pair too.
    assert any(r.kind == "requires" for r, c in result.pairs if c is check)


#: `first_len`'s precondition is one the verifier cannot state, so the call
#: in `g`'s `requires` demotes (E532): a generic callee's decidable one is
#: checked at its clone (#1468), and here it would be refuted.
_CALL_IN_A_PRECONDITION = """\
private forall<T> fn first_len(@Array<T> -> @Nat)
  requires(array_length(array_range(0, array_length(@Array<T>.0))) > 0)
  ensures(true)
  effects(pure)
{
  array_length(@Array<T>.0)
}

public fn g(@Array<Int> -> @Nat)
  requires(first_len(@Array<Int>.0) > 0)
  ensures(true)
  effects(pure)
{
  array_length(@Array<Int>.0)
}
"""


def test_a_clause_check_answers_no_call_written_inside_it(
    tmp_path: Path,
) -> None:
    """A call inside `g`'s `requires` has its own precondition, checked in
    ITS callee's prologue.  `g`'s clause check holds `call_pre` among its
    kinds and spans the call, but it checks `g`'s precondition, not
    `first_len`'s: with `first_len`'s prologue checks gone the call's
    record must be unguarded, not paired with the clause around it."""
    path = tmp_path / "call_in_precondition.vera"
    path.write_text(_CALL_IN_A_PRECONDITION, encoding="utf-8")
    run = _run(path)
    assert run.reconciliation is not None
    record = next(r for r in run.verify_result.obligations  # type: ignore[union-attr]
                  if r.kind == "call_pre" and r.status == "tier3")
    checks = [c for c in run.compile_result.emitted_checks  # type: ignore[union-attr]
              if not c.function.startswith("first_len")]
    result = _rejoin(run, checks=checks)
    assert any(m.kind == "recorded_unguarded" and m.obligation == "call_pre"
               and (m.line, m.column) == (record.line, record.column)
               for m in result.mismatches), [
        (r.kind, r.line, r.column, c.function) for r, c in result.pairs]


_CALL_IN_A_DESTRUCTURE = """\
private fn h(@Nat -> @Nat)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Nat.0
}

public fn g(@Float64 -> @Nat)
  requires(true)
  ensures(true)
  effects(pure)
{
  let Tuple<@Nat, @Int> = Tuple(h(float_to_int(@Float64.0)), 1);
  @Nat.0
}
"""


def test_a_binder_check_answers_no_call_argument_inside_its_value(
    tmp_path: Path,
) -> None:
    """`h`'s argument narrows into `@Nat` inside the value a destructure
    takes apart, and is guarded at the call.  The destructure's `@Nat`
    binder check answers the narrowing of what it binds — the component —
    not a call's argument written inside it: with the call's guard gone the
    argument's record must be unguarded."""
    path = tmp_path / "call_in_destructure.vera"
    path.write_text(_CALL_IN_A_DESTRUCTURE, encoding="utf-8")
    run = _run(path)
    assert run.reconciliation is not None
    arg = next(r for r in run.verify_result.obligations  # type: ignore[union-attr]
               if r.kind == "nat_bind" and r.status == "tier3")
    checks = [c for c in run.compile_result.emitted_checks  # type: ignore[union-attr]
              if not (c.emitter.endswith("_emit_nat_bind_guard")
                      and (c.line, c.column) == (arg.line, arg.column))]
    result = _rejoin(run, checks=checks)
    assert any(m.kind == "recorded_unguarded" and m.obligation == "nat_bind"
               and (m.line, m.column) == (arg.line, arg.column)
               for m in result.mismatches), [
        (r.kind, r.line, r.column, c.emitter) for r, c in result.pairs]


_COMPONENT_OF_AN_ARGUMENT = """\
type Pos = { @Int | @Int.0 > 0 };

private fn f(@Tuple<Pos, Int> -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  7
}

public fn g(@Float64, @Bool -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  f(if @Bool.0 then { Tuple(float_to_int(@Float64.0), 1) } else { Tuple(2, 3) })
}
"""


def test_a_program_that_does_not_parse_stops_before_the_join(
    tmp_path: Path,
) -> None:
    """The pipeline is total: a parse error is the program's own refusal,
    reported as a stop, never an exception out of the gate."""
    path = tmp_path / "unparsable.vera"
    path.write_text("public fn f(@Int -> @Int)\n  requires(\n", encoding="utf-8")
    run = reconcile_file(path)
    assert run.check_errors and run.reconciliation is None


_SAME_NAMED_LIB = """\
module lib;

type Pos = { @Int | @Int.0 > 0 };

public fn f(@Pos -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  7
}
"""

_SAME_NAMED_MAIN = """\
import lib(f);

type Pos = { @Int | @Int.0 > 0 };

private fn f(@Pos -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  8
}

public fn g(@Float64 -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  lib::f(float_to_int(@Float64.0))
}

public fn h(@Pos -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  f(@Pos.0)
}
"""

_SAME_NAMED_HELPERS = """\
type Pos = { @Int | @Int.0 > 0 };

public fn a(@Float64 -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  g(float_to_int(@Float64.0))
}
where {
  fn g(@Pos -> @Int)
    requires(true)
    ensures(true)
    effects(pure)
  {
    7
  }
}

public fn b(@Pos -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  g(@Pos.0)
}
where {
  fn g(@Pos -> @Int)
    requires(true)
    ensures(true)
    effects(pure)
  {
    8
  }
}
"""


@pytest.mark.parametrize(("files", "entry", "callee"), [
    pytest.param({"lib.vera": _SAME_NAMED_LIB, "main.vera": _SAME_NAMED_MAIN},
                 "main.vera", "mod$lib$f", id="a module call beside a local f"),
    pytest.param({"helpers.vera": _SAME_NAMED_HELPERS}, "helpers.vera",
                 "a$where$g", id="two functions' helpers named g"),
])
def test_a_call_answers_only_the_declaration_it_reaches(
    tmp_path: Path, files: dict[str, str], entry: str, callee: str,
) -> None:
    """A parameter's prologue check answers the calls that reach ITS
    function, not every call to a function of the same name: with the
    reached function's check gone, the argument's record must be
    unguarded, whatever a same-named function elsewhere checks."""
    for name, source in files.items():
        (tmp_path / name).write_text(source, encoding="utf-8")
    run = _run(tmp_path / entry)
    assert run.reconciliation is not None
    record = next(r for r in run.verify_result.obligations  # type: ignore[union-attr]
                  if r.kind == "refine_bind" and r.status == "tier3")
    reached = [c for c in run.compile_result.emitted_checks  # type: ignore[union-attr]
               if c.function == callee and "refine_bind" in c.obligations]
    assert reached, run.compile_result.emitted_checks  # type: ignore[union-attr]
    checks = [c for c in run.compile_result.emitted_checks  # type: ignore[union-attr]
              if c not in reached]
    result = _rejoin(run, checks=checks)
    assert any(m.kind == "recorded_unguarded" and m.obligation == "refine_bind"
               and (m.line, m.column) == (record.line, record.column)
               for m in result.mismatches), [
        (r.kind, r.line, r.column, c.function) for r, c in result.pairs]


# =====================================================================
# One check per obligation site (PR #1630 review)
# =====================================================================
#
# Where one node holds several checks, each record is paired with the check
# of its own site, never a sibling's: removing one of several checks at a
# location leaves exactly that site's record unanswered.

def _written(tmp_path: Path, name: str, source: str) -> ReconcileRun:
    path = tmp_path / name
    path.write_text(source, encoding="utf-8")
    run = reconcile_file(path)
    assert run.reconciliation is not None, (
        run.check_errors or run.compile_errors)
    return run


def _unguarded(result: object, kind: str) -> set[tuple[int, int]]:
    return {(m.line, m.column) for m in result.mismatches  # type: ignore[attr-defined]
            if m.kind == "recorded_unguarded" and m.obligation == kind}


#: A `decreases` measure evaluated twice: on entry, which the verifier
#: records at the clause, and on the tail call's arguments, which it records
#: at the call (`ContractVerifier._evaluation_site`).  Code generation
#: evaluates both with the checks it spans at the measure's own nodes: the
#: entry's, and the copy it splices before the `return_call`.  `hop` holds a
#: measure written the same way and calls itself, so a check of one
#: function's measure must never answer the other's call.
_MEASURE_AT_A_TAIL_CALL = """\
private fn walk(@Nat, @Nat -> @Int)
  requires(@Nat.0 <= @Nat.1 + 1)
  ensures(@Int.result == 0)
  decreases(@Nat.1 + 1 - @Nat.0)
  effects(pure)
{
  if @Nat.0 > @Nat.1 then { 0 } else { walk(@Nat.1, @Nat.0 + 1) }
}

private fn hop(@Nat, @Nat -> @Int)
  requires(@Nat.0 <= @Nat.1 + 1)
  ensures(@Int.result == 0)
  decreases(@Nat.1 + 1 - @Nat.0)
  effects(pure)
{
  if @Nat.0 > @Nat.1 then { 0 } else { hop(@Nat.1, @Nat.0 + 1) }
}

public fn f(@Nat -> @Int)
  requires(@Nat.0 < 100)
  ensures(@Int.result == 0)
  effects(pure)
{
  walk(@Nat.0, 0) + hop(@Nat.0, 0)
}
"""


@pytest.mark.parametrize("gone", [(25, 58), (25, 74)])
def test_a_record_at_a_join_needs_the_check_on_every_arm(
    gone: tuple[int, int],
) -> None:
    """The closure's return narrows at the `if`, and code generation guards
    each arm: a return is one row, and one record, per value leaf (#1695),
    so with one arm's guard gone that arm's record is unguarded, whatever
    the other arm checks."""
    run, _pairs = _pair(
        "tests/conformance/ch05_closure_nat_return.vera", "nat_bind", 25)
    checks = [c for c in run.compile_result.emitted_checks  # type: ignore[union-attr]
              if not ("nat_bind" in c.obligations
                      and (c.line, c.column) == gone)]
    result = _rejoin(run, checks=checks)
    assert _unguarded(result, "nat_bind") == {gone}


_REFINED_FIELD_IN_A_REFINED_RETURN = """\
type Pos = { @Int | @Int.0 > 0 };

private data Box {
  MkBox(Pos)
}

type GoodBox = { @Box | true };

public fn mk(@Float64 -> @GoodBox)
  requires(true)
  ensures(true)
  effects(pure)
{
  MkBox(float_to_int(@Float64.0))
}
"""


_BINDERS = """\
type Pos = { @Int | @Int.0 > 0 };

private data Pair<A, B> {
  MkPair(A, B)
}

private forall<T> fn gid(@T -> @T)
  requires(true)
  ensures(true)
  effects(pure)
{
  @T.0
}

public fn visible(@Float64, @Float64 -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  match MkPair(float_to_int(@Float64.1), float_to_int(@Float64.0)) {
    MkPair(@Nat, @Nat) -> nat_to_int(@Nat.1)
  }
}

public fn opaque(@Float64, @Float64 -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  match gid(MkPair(float_to_int(@Float64.1), float_to_int(@Float64.0))) {
    MkPair(@Nat, @Nat) -> nat_to_int(@Nat.1)
  }
}

public fn destructure(@Float64 -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  let Tuple<@Pos, @Pos> = Tuple(float_to_int(@Float64.0), float_to_int(@Float64.0));
  7
}
"""


_SIGNATURE_GUARDS = """\
type Pos = { @Int | @Int.0 > 0 };
type PT = { @Tuple<Pos, Int> | true };

private forall<T> fn gid(@T -> @T)
  requires(true)
  ensures(true)
  effects(pure)
{
  @T.0
}

private fn refined_tuple(@PT -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  7
}

private fn nested(@Tuple<Tuple<Pos, Int>, Int> -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  7
}

public fn main(@Float64 -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Int = refined_tuple(gid(Tuple(float_to_int(@Float64.0), 1)));
  let @Int = nested(Tuple(gid(Tuple(float_to_int(@Float64.0), 2)), 1));
  let @Int = refined_tuple(Tuple(float_to_int(@Float64.0), 1));
  7
}
"""


_SAFE_ARMS = """\
type IntToNat = fn(Int -> Nat) effects(pure);

private fn literal_arm(@Unit -> @IntToNat)
  requires(true)
  ensures(true)
  effects(pure)
{
  fn(@Int -> @Nat) effects(pure) { if @Int.0 >= 0 then { @Int.0 } else { 0 } }
}

private fn nat_slot_arm(@Nat -> @IntToNat)
  requires(true)
  ensures(true)
  effects(pure)
{
  fn(@Int -> @Nat) effects(pure) { if @Int.0 >= 0 then { @Int.0 } else { @Nat.0 + 1 } }
}

private fn match_arm(@Unit -> @IntToNat)
  requires(true)
  ensures(true)
  effects(pure)
{
  fn(@Int -> @Nat) effects(pure) { match @Int.0 { 0 -> 7, _ -> @Int.0 } }
}
"""


def test_an_arm_that_cannot_narrow_needs_no_check(tmp_path: Path) -> None:
    """Code generation guards only the arms of a join that narrow: a
    non-negative literal and arithmetic over `@Nat` slots are left alone.
    The join's record is answered by the guard on the arm that narrows."""
    run = _written(tmp_path, "safe_arms.vera", _SAFE_ARMS)
    assert run.mismatches == [], run.mismatches
    joins = {r.line for r, _c in run.reconciliation.pairs  # type: ignore[union-attr]
             if r.kind == "nat_bind"}
    assert joins == {8, 16, 24}


_SELF_QUALIFIED = """\
module ma;

type Pos = { @Int | @Int.0 > 0 };

public fn f(@Pos -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  7
}

public fn g(@Float64 -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  ma::f(float_to_int(@Float64.0))
}
"""


def test_a_module_call_to_the_entry_modules_own_function_reaches_it(
    tmp_path: Path,
) -> None:
    """`ma::f(...)` written inside module `ma` reaches `ma`'s own `f`: its
    argument's record is answered by `f`'s prologue check (PR #1630 review,
    CodeRabbit), and nothing is left unpaired."""
    run = _written(tmp_path, "ma.vera", _SELF_QUALIFIED)
    assert run.mismatches == [], run.mismatches
    assert any(r.kind == "refine_bind" and r.line == 18
               for r, _c in run.reconciliation.pairs)  # type: ignore[union-attr]


_GENERIC_ARMS = """\
public fn builtin_arm(@Bool, @Float64, @Option<Nat> -> @Nat)
  requires(true)
  ensures(true)
  effects(pure)
{
  if @Bool.0 then { float_to_int(@Float64.0) } else { option_unwrap_or(@Option<Nat>.0, 0) }
}

private forall<T> fn gid(@T -> @T)
  requires(true)
  ensures(true)
  effects(pure)
{
  @T.0
}

public fn user_arm(@Bool, @Float64, @Nat -> @Nat)
  requires(true)
  ensures(true)
  effects(pure)
{
  if @Bool.0 then { float_to_int(@Float64.0) } else { gid(@Nat.0) }
}
"""


def test_an_arm_code_generation_leaves_unguarded_needs_no_check(
    tmp_path: Path,
) -> None:
    """A generic call instantiated at `@Nat` narrows nothing, so code
    generation guards only the other arm; the join's record is answered by
    that arm's guard (PR #1630 review, round 2: declared return types
    cannot see the instantiation)."""
    run = _written(tmp_path, "generic_arms.vera", _GENERIC_ARMS)
    assert run.mismatches == [], run.mismatches
    assert {r.line for r, _c in run.reconciliation.pairs  # type: ignore[union-attr]
            if r.kind == "nat_bind"} == {6, 22}


_MIXED_ARMS = """\
type Pos = { @Int | @Int.0 > 0 };

private forall<T> fn gid(@T -> @T)
  requires(true)
  ensures(true)
  effects(pure)
{
  @T.0
}

private fn takes(@Tuple<Pos, Int> -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  7
}

public fn argument(@Bool, @Float64, @Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  takes(if @Bool.0 then { Tuple(float_to_int(@Float64.0), 1) } else { gid(Tuple(@Int.0, 2)) })
}

public fn returned(@Bool, @Float64, @Int -> @Tuple<Pos, Int>)
  requires(true)
  ensures(true)
  effects(pure)
{
  if @Bool.0 then { Tuple(float_to_int(@Float64.0), 1) } else { gid(Tuple(@Int.0, 2)) }
}
"""


def test_a_record_of_a_kind_no_emitter_answers_is_no_mapping() -> None:
    run = _example("factorial.vera")
    record = next(r for r in run.verify_result.obligations  # type: ignore[union-attr]
                  if r.status == "tier3")
    records = [replace(r, kind="unmapped_kind")  # type: ignore[arg-type]
               if r is record else r
               for r in run.verify_result.obligations]  # type: ignore[union-attr]
    result = _rejoin(run, records=records)
    assert any(m.kind == "no_mapping" and m.obligation == "unmapped_kind"
               for m in result.mismatches), result.mismatches


def test_repro_a_check_naming_no_row_is_a_mismatch_at_any_line() -> None:
    """A check that names no row is a `no_mapping` mismatch, a W004, at
    line 0 too: the exemption that put a line-0 check out of scope went
    with the shared rendering check (#1978), so nothing the module holds
    goes unaccounted for."""
    run = _example("factorial.vera")
    real = run.compile_result.emitted_checks[0]  # type: ignore[union-attr]
    for line in (0, real.line):
        rowless = replace(real, row=None, line=line, column=0, prelude=False)
        checks = [rowless if c is real else c
                  for c in run.compile_result.emitted_checks]  # type: ignore[union-attr]
        result = _rejoin(run, checks=checks)
        found = [m for m in result.mismatches  # type: ignore[attr-defined]
                 if m.function == real.function and m.line == line]
        assert len(found) == 1, (line, result.mismatches)  # type: ignore[attr-defined]
        (m,) = found
        assert m.kind == "no_mapping", m
        assert m.detail == "the check names no row", m
        assert m.emitter == real.emitter, m
        assert m.obligation == ",".join(real.obligations), m
        diags = mismatch_diagnostics([m], {})
        assert [d.error_code for d in diags] == ["W004"], diags


def test_a_state_decl_record_is_excluded() -> None:
    """No runtime check stands for `state_decl`, so even a `tier3` one —
    which the verifier never records — would claim nothing to join."""
    run = _example("factorial.vera")
    record = next(r for r in run.verify_result.obligations  # type: ignore[union-attr]
                  if r.status == "tier3")
    records = [*run.verify_result.obligations,  # type: ignore[union-attr]
               replace(record, kind="state_decl")]
    result = _rejoin(run, records=records)
    assert not any(m.obligation == "state_decl" for m in result.mismatches)


def test_a_record_in_a_function_with_no_code_is_absent() -> None:
    """A generic its own module never instantiates is compiled into no
    function, so its E520 `ensures` has no code to be about."""
    run = _run(ROOT / "tests" / "conformance"
               / "ch08_cross_module_generic_lib.vera")
    assert run.reconciliation is not None
    assert [(r.kind, r.error_code) for r in run.reconciliation.absent] == [
        ("ensures", "E520")]
    assert run.mismatches == []


def test_an_imported_body_is_out_of_scope_here() -> None:
    """An imported module's body is verified by that module's own run, so
    its checks need no record in the importer's."""
    run = _run(ROOT / "tests" / "conformance" / "ch08_import_selective.vera")
    assert run.reconciliation is not None
    outside = run.reconciliation.out_of_scope
    assert any(c.file and Path(c.file).name == "math.vera" for c in outside)
    assert not any(m.file and Path(m.file).name == "math.vera"
                   for m in run.mismatches)


def test_each_mismatch_kind_has_its_diagnostic() -> None:
    """E541 for a claim the module does not answer, W004 for a check no
    record accounts for; both fully tagged, quoting the source line."""
    run = _example("factorial.vera")
    record, check = next((r, c) for r, c in run.reconciliation.pairs  # type: ignore[union-attr]
                         if r.kind == "int_overflow")
    lost_check = _rejoin(run, checks=[
        c for c in run.compile_result.emitted_checks if c is not check])  # type: ignore[union-attr]
    lost_record = _rejoin(run, records=[
        r for r in run.verify_result.obligations if r is not record])  # type: ignore[union-attr]
    source = run.path.read_text(encoding="utf-8")
    diags = mismatch_diagnostics(
        [*lost_check.mismatches, *lost_record.mismatches],
        {str(run.path): source})
    codes = {(d.error_code, d.severity) for d in diags}
    assert ("E541", "error") in codes and ("W004", "warning") in codes
    for d in diags:
        assert d.rationale and d.spec_ref and d.source_line.strip()
        if d.severity == "error":
            assert d.fix


# =====================================================================
# The command
# =====================================================================

def _cli_json(capsys: pytest.CaptureFixture[str], path: Path,
              **kwargs: object) -> tuple[int, dict[str, object]]:
    flags = {"reconcile": "--reconcile", "no_reconcile": "--no-reconcile",
             "quiet": "--quiet"}
    ran = pipeline.cli(
        "verify", "--json", *(flags[k] for k, v in kwargs.items() if v), path)
    return ran.returncode, ran.json()


#: The keys of the `reconciliation` object, compiled or not.
_REPORT_KEYS = {"compiled", "matched", "recorded_unguarded",
                "guarded_unrecorded", "no_mapping", "absent", "out_of_scope",
                "mismatches"}


def test_verify_json_carries_the_reconciliation_by_default(
    capsys: pytest.CaptureFixture[str],
) -> None:
    """The join runs unless `--no-reconcile`, and the envelope it gives is
    the one without it plus the `reconciliation` object, nothing else."""
    path = EXAMPLES_DIR / "absolute_value.vera"
    _rc, plain = _cli_json(capsys, path, no_reconcile=True)
    _rc, joined = _cli_json(capsys, path)
    assert "reconciliation" not in plain
    assert set(joined) == set(plain) | {"reconciliation"}
    assert {k: v for k, v in joined.items() if k != "reconciliation"} == plain
    report = joined["reconciliation"]
    assert isinstance(report, dict) and set(report) == _REPORT_KEYS
    assert report["compiled"] is True
    _rc, spelled = _cli_json(capsys, path, reconcile=True)
    assert spelled == joined


#: (program, the default's exit status, error codes and join warnings,
#: then `--no-reconcile`'s), for each outcome the join can add: nothing, an
#: E541, a W004, and a typed hole's skip (a refused compile is
#: `test_reconcile_reports_a_refused_compile`'s).
_DEFAULT_CELLS: dict[str, tuple[tuple[int, list[str], list[str]],
                                tuple[int, list[str], list[str]]]] = {
    "absolute_value": ((0, [], []), (0, [], [])),
    "repro_1607": ((0, [], []), (0, [], [])),
    "repro_1608": ((0, [], []), (0, [], [])),
    "typed_holes": ((0, [], ["W005"]), (0, [], [])),
}

#: The warnings only the join gives.
_JOIN_WARNINGS = ("W004", "W005")


def _default_cell_path(name: str, repro_dir: Path) -> Path:
    if name == "absolute_value":
        return EXAMPLES_DIR / "absolute_value.vera"
    if name == "typed_holes":
        return ROOT / "tests" / "conformance" / "ch03_typed_holes.vera"
    return repro_dir / f"{name}.vera"


@pytest.mark.parametrize("name", sorted(_DEFAULT_CELLS))
def test_the_default_and_no_reconcile_differ_by_the_join_alone(
    name: str, capsys: pytest.CaptureFixture[str], repro_dir: Path,
) -> None:
    """Exit status, error codes and the join's own warnings, with the join
    and without it: what `--no-reconcile` takes away is exactly what the
    join adds."""
    path = _default_cell_path(name, repro_dir)
    for flags, (code, errors, joined_warnings) in zip(
            ({}, {"no_reconcile": True}), _DEFAULT_CELLS[name]):
        rc, payload = _cli_json(capsys, path, **flags)
        assert rc == code and payload["ok"] is (code == 0), (flags, payload)
        assert sorted(d["error_code"] for d in payload["diagnostics"]) == (  # type: ignore[union-attr]
            errors)
        assert [w["error_code"] for w in payload["warnings"]  # type: ignore[union-attr]
                if w["error_code"] in _JOIN_WARNINGS] == joined_warnings
        assert ("reconciliation" in payload) is (not flags), (flags, payload)


def test_a_typed_hole_skips_the_join_and_says_so(
    capsys: pytest.CaptureFixture[str],
) -> None:
    """A program holding typed holes verifies as it does without the join:
    code generation refuses it (E614), so the join is skipped with W005 at
    the first hole, and the envelope's `reconciliation` says why, with no
    counts."""
    path = ROOT / "tests" / "conformance" / "ch03_typed_holes.vera"
    rc, payload = _cli_json(capsys, path)
    assert rc == 0 and payload["ok"] is True
    assert payload["reconciliation"] == {
        "skipped": "the program holds typed holes, which code generation "
                   "refuses (E614)"}
    (skip,) = [w for w in payload["warnings"]  # type: ignore[union-attr]
               if w["error_code"] == "W005"]
    first_hole = min(
        (w["location"]["line"], w["location"]["column"])
        for w in payload["warnings"] if w["error_code"] == "W001")  # type: ignore[union-attr]
    assert (skip["location"]["line"], skip["location"]["column"]) == first_hole
    assert skip["severity"] == "warning" and skip["fix"] and skip["spec_ref"]


_FILLED_HOLES = """\
public fn double(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{
  {hole}
}
"""


def test_filling_the_holes_as_the_w005_fix_says_clears_it(
    tmp_path: Path,
) -> None:
    """The fix applied literally: each hole filled with an expression of the
    type its W001 names, and the join runs with no W005."""
    holed_path = tmp_path / "holed.vera"
    holed_path.write_text(_FILLED_HOLES.replace("{hole}", "?"), encoding="utf-8")
    holed = pipeline.cli("verify", "--json", holed_path).json()
    assert [w["error_code"] for w in holed["warnings"]] == ["W001", "W005"]
    assert "expected Int" in holed["warnings"][0]["description"]
    filled_path = tmp_path / "filled.vera"
    filled_path.write_text(
        _FILLED_HOLES.replace("{hole}", "@Int.0 + @Int.0"), encoding="utf-8")
    filled = pipeline.cli("verify", "--json", filled_path)
    payload = filled.json()
    assert filled.returncode == 0 and payload["ok"] is True
    assert not [w for w in payload["warnings"] if w["error_code"] == "W005"]
    assert payload["reconciliation"]["compiled"] is True


def test_the_default_text_names_the_runtime_checks_it_found(
    capsys: pytest.CaptureFixture[str],
) -> None:
    """The summary line comes after the verification summary when the
    program claims a runtime check, and not when it claims none."""
    ran = pipeline.cli("verify", EXAMPLES_DIR / "factorial.vera")
    assert ran.returncode == 0
    assert ran.stdout.splitlines()[-1] == (
        "Reconciliation: 1 of 1 runtime checks (Tier 3) found in the "
        "compiled module")
    plain = pipeline.cli("verify", "--no-reconcile",
                         EXAMPLES_DIR / "factorial.vera")
    assert "Reconciliation" not in plain.stdout
    assert plain.stdout.splitlines() == ran.stdout.splitlines()[:-1]
    none = pipeline.cli("verify", EXAMPLES_DIR / "safe_divide.vera")
    assert none.stdout.splitlines() == [
        f"OK: {EXAMPLES_DIR / 'safe_divide.vera'}",
        "Verification: 9 verified (Tier 1)"]


@pytest.mark.parametrize("argv, refusal", [
    (("compile", "--no-reconcile"),
     "--no-reconcile is only accepted by `vera verify`, not `vera compile`."),
    (("run", "--no-reconcile"),
     "--no-reconcile is only accepted by `vera verify`, not `vera run`."),
    (("verify", "--reconcile", "--no-reconcile"),
     "`vera verify` takes --reconcile or --no-reconcile, not both."),
])
def test_no_reconcile_is_refused_where_it_cannot_be_honoured(
    argv: tuple[str, ...], refusal: str,
) -> None:
    ran = pipeline.cli(*argv, EXAMPLES_DIR / "absolute_value.vera")
    code = "E902" if "not both" in refusal else "E901"
    assert ran.returncode == 1, ran
    assert ran.stderr.startswith(f"[{code}] Error:\n\n"
                                 f"  {refusal}\n"), ran.stderr


_ECHO = """\
public fn one(@String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  @String.0
}

public fn two(@String, @String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  string_concat(@String.1, @String.0)
}
"""


@pytest.mark.parametrize("flags", [
    ("--no-reconcile",), ("--reconcile",), ("--reconcile", "--no-reconcile")])
def test_a_programs_own_arguments_may_spell_the_flags(
    flags: tuple[str, ...], tmp_path: Path,
) -> None:
    """What follows `--` is the called function's, never the command
    line's: `vera run` hands the flags to it rather than refusing them."""
    path = tmp_path / "echo.vera"
    path.write_text(_ECHO, encoding="utf-8")
    fn = "one" if len(flags) == 1 else "two"
    ran = pipeline.cli("run", path, "--fn", fn, "--", *flags)
    assert (ran.returncode, ran.stdout) == (0, "".join(flags) + "\n"), (
        ran.stderr)


def _join_without(monkeypatch: pytest.MonkeyPatch, *, checks: bool) -> None:
    """`vera.reconcile.join` over the module with every check (*checks*) or
    every record taken away, so the command meets each direction of the
    join on a program that reconciles: the corpus and the repros have no
    mismatch since the obligation table (#1695)."""
    import vera.reconcile as reconcile_module

    real = reconcile_module.join

    def without(verify_result, compile_result, **kwargs):  # type: ignore[no-untyped-def]
        if checks:
            compile_result = replace(compile_result, emitted_checks=[])
        else:
            verify_result = replace(verify_result, obligations=[
                o for o in verify_result.obligations if o.kind in ("requires",)])
        return real(verify_result, compile_result, **kwargs)

    monkeypatch.setattr(reconcile_module, "join", without)


def test_reconcile_reports_an_unanswered_claim_as_e541(
    capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch,
) -> None:
    _join_without(monkeypatch, checks=True)
    rc, payload = _cli_json(capsys, EXAMPLES_DIR / "factorial.vera",
                            reconcile=True)
    assert rc == 1 and payload["ok"] is False
    assert "E541" in {d["error_code"] for d in payload["diagnostics"]}  # type: ignore[index, union-attr]
    report = payload["reconciliation"]
    assert report["compiled"] is True and report["recorded_unguarded"] >= 1  # type: ignore[index, operator]


def test_reconcile_reports_an_unrecorded_check_as_w004(
    capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch,
) -> None:
    _join_without(monkeypatch, checks=False)
    rc, payload = _cli_json(capsys, EXAMPLES_DIR / "factorial.vera",
                            reconcile=True)
    assert "W004" in {w["error_code"] for w in payload["warnings"]}  # type: ignore[index, union-attr]
    assert payload["reconciliation"]["guarded_unrecorded"] >= 1  # type: ignore[index, operator]


def test_reconcile_text_mode_prints_its_summary(
    capsys: pytest.CaptureFixture[str],
) -> None:
    rc = cmd_verify(str(EXAMPLES_DIR / "factorial.vera"), reconcile=True)
    out = capsys.readouterr().out
    assert rc == 0
    assert "Reconciliation: 1 of 1 runtime checks (Tier 3) found in the " \
        "compiled module" in out


def test_reconcile_reports_a_refused_compile(
    capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A program that verifies but does not compile leaves nothing to join:
    the compile's own error is the answer.  No program the check accepts is
    refused at compile since the name-collision codes retired (#1694), so
    the compile is refused here, with an error added to its own result."""
    from vera import reconcile
    from vera.errors import Diagnostic, SourceLocation

    real = reconcile.compile_for_reconcile

    def refused(*args: object, **kwargs: object) -> object:
        result = real(*args, **kwargs)  # type: ignore[arg-type]
        result.diagnostics.append(Diagnostic(
            description="refused", location=SourceLocation(file=None),
            source_line="", rationale="", fix="", spec_ref="",
            severity="error", error_code="E699"))
        return result

    monkeypatch.setattr(reconcile, "compile_for_reconcile", refused)
    rc, payload = _cli_json(capsys, EXAMPLES_DIR / "absolute_value.vera")
    assert rc == 1
    assert "E699" in {d.get("error_code") for d in payload["diagnostics"]}  # type: ignore[union-attr]
    assert payload["reconciliation"]["compiled"] is False  # type: ignore[index]


def test_reconcile_is_refused_by_other_commands(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
) -> None:
    from vera.cli import main

    monkeypatch.setattr(sys, "argv", [
        "vera", "compile", "--reconcile",
        str(EXAMPLES_DIR / "absolute_value.vera")])
    with pytest.raises(SystemExit) as exc:
        main()
    assert exc.value.code == 1
    assert "--reconcile is only accepted by `vera verify`" in (
        capsys.readouterr().err)


def test_a_file_key_survives_an_unresolvable_path(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """`Path.resolve()` raises `RuntimeError` for a symlink loop on Python
    3.11 and 3.12 (`OSError` from 3.13): either way the join keys the file
    by its unresolved POSIX spelling rather than raising out of the
    reconciliation, and an empty name keys nothing."""
    from pathlib import Path

    from vera import reconcile

    for exc in (RuntimeError, OSError):
        def refuse(self: Path, strict: bool = False, _e: type = exc) -> Path:
            raise _e("symlink loop")
        monkeypatch.setattr(Path, "resolve", refuse)
        assert reconcile._file_key("a/b.vera") == "a/b.vera"
    monkeypatch.undo()
    assert reconcile._file_key("") is None
    assert reconcile._file_key(None) is None
