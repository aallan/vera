"""No corpus sweep hands the parser a program the manifest says it refuses.

A conformance negative may be refused at parse (``expected_error_stage:
parse``, the first being `ch01_whitespace_nbsp_rejected`, E006).  Every sweep
in `tests/` and `scripts/` that enumerates the conformance programs and then
parses, checks, formats or compiles what it finds assumed each one parses, and
the first such fixture broke eight of them.  Each now takes its list through
one place that leaves those programs out: `tests/corpus_helpers.py`'s
`parseable` in the suite, `scripts/conformance_golden.py`'s
`unparsed_programs` in a script.

The instrument has two halves.  The census finds every file that enumerates
the conformance directory (it names the directory and globs, or reads the
manifest) and requires each one to be held by that rule, or to be named in
`NOT_HELD` with the reason it needs no hold: it parses nothing, or its list
comes from the manifest by a level or an ``expected_error`` that no
parse-stage entry passes.  A new sweep fails here, by name, until it is one
or the other.  The second half imports every held suite module and reads
every corpus list it builds (a module-level list of paths, and the value of
each corpus function that takes no argument): none holds a program refused
at parse, and the parseable negatives are still there.
"""

from __future__ import annotations

import importlib
import inspect
import json
import re
from pathlib import Path

import pytest

from tests.corpus_helpers import CONFORMANCE, ROOT, UNPARSED, parseable

#: Files that enumerate the conformance programs and need no hold, each with
#: the reason.
NOT_HELD: dict[str, str] = {
    "scripts/build_site.py": "counts the manifest's entries; parses nothing",
    "scripts/render_status.py":
        "counts the manifest and asks `TestConformance`'s stages, which skip "
        "a parse-stage entry where they need a parse",
    "scripts/scorecard.py": "counts the manifest's entries; parses nothing",
    "scripts/check_conformance.py":
        "the harness: holds each entry at the stage it declares, a "
        "parse-stage one with `vera ast --json`",
    "scripts/check_e602_clean.py":
        "compiles the `verify` and `run` entries alone; a parse-stage "
        "negative is declared at `check`",
    "tests/test_check_changelog_updated.py":
        "names the manifest's path as a string; enumerates nothing",
    "tests/test_gate_placement.py":
        "names the manifest's path as a string; enumerates nothing",
    "tests/test_render_status.py": "builds a manifest of its own in a scratch tree",
    "tests/test_scorecard.py": "builds a manifest of its own in a scratch tree",
    "tests/test_conformance_run_reach.py": "reads the `run`-level entries alone",
    "tests/test_library_heads_1731.py":
        "names one program, which parses, as a command's argument; its glob "
        "is over vera/",
    "tests/test_distrust_corpus.py": "reads the `run`-level entries alone",
    "tests/test_wasi_target.py": "reads the `run`-level entries alone",
    "tests/test_obligations.py":
        "reads the `verify` and `run` entries, or every entry without an "
        "`expected_error`",
    "tests/test_state_exn_registration.py":
        "reads every entry without an `expected_error`",
    "tests/test_termination_rule.py":
        "reads every entry without an `expected_error`",
}

#: This file and the helper it holds the others to.
_SELF = {"tests/test_corpus_sweeps_parse.py", "tests/corpus_helpers.py"}

_NAMES_CONFORMANCE = re.compile(r"""["']conformance["']|tests/conformance""")
_ENUMERATES = re.compile(r"""\.r?glob\(|manifest\.json""")
_HELD = re.compile(r"\bparseable\(|\bparses\(|\bunparsed_programs\(")


def _sources() -> list[Path]:
    return sorted([*ROOT.glob("tests/**/*.py"), *ROOT.glob("scripts/*.py")])


def _enumerating() -> dict[str, str]:
    """Every file that enumerates the conformance programs, by its POSIX
    path, with its text."""
    found: dict[str, str] = {}
    for path in _sources():
        rel = path.relative_to(ROOT).as_posix()
        if rel in _SELF:
            continue
        text = path.read_text(encoding="utf-8")
        if _NAMES_CONFORMANCE.search(text) and _ENUMERATES.search(text):
            found[rel] = text
    return found


def _held() -> list[str]:
    return sorted(rel for rel, text in _enumerating().items()
                  if rel not in NOT_HELD)


# =====================================================================
# The census
# =====================================================================


def test_every_sweep_is_held_or_named() -> None:
    """Every file that enumerates the conformance programs takes its list
    through the rule, or `NOT_HELD` says why it needs none; and every name
    `NOT_HELD` keeps still enumerates, so the list only holds what is
    true."""
    found = _enumerating()
    unheld = sorted(rel for rel, text in found.items()
                    if rel not in NOT_HELD and not _HELD.search(text))
    assert unheld == [], (
        f"these enumerate tests/conformance and hand what they find on "
        f"without leaving out the programs refused at parse: {unheld}; take "
        f"the list through tests/corpus_helpers.parseable (a test) or "
        f"conformance_golden.unparsed_programs (a script), or name the file "
        f"in NOT_HELD with the reason it needs neither")
    stale = sorted(set(NOT_HELD) - set(found))
    assert stale == [], f"NOT_HELD names files that enumerate nothing: {stale}"
    assert all(NOT_HELD.values())


def test_the_census_finds_the_sweeps_it_holds() -> None:
    """The census is not vacuous: it finds the sweeps the first parse-stage
    fixture broke, in the suite and in the scripts."""
    held = set(_held())
    assert {
        "tests/test_conformance.py",
        "tests/test_formatter.py",
        "tests/test_check_implies_compile.py",
        "tests/test_typed_program_1679.py",
        "tests/test_type_renderer_1505.py",
        "scripts/check_corpus_canonical.py",
    } <= held, sorted(held)
    assert len(held) > 20, sorted(held)


# =====================================================================
# The lists the held suite modules build
# =====================================================================


def _paths(value: object) -> list[Path] | None:
    """*value*'s paths, when it is a list or tuple of them (or of tuples
    holding one), else None."""
    if not isinstance(value, (list, tuple)) or not value:
        return None
    paths: list[Path] = []
    for item in value:
        if isinstance(item, Path):
            paths.append(item)
        elif isinstance(item, tuple):
            paths.extend(p for p in item if isinstance(p, Path))
        else:
            return None
    return paths or None


def _corpus_lists(module: object) -> dict[str, list[Path]]:
    """Every list of corpus paths *module* holds or builds: a module-level
    value, and the value of each function whose name speaks of a corpus and
    that takes no argument."""
    lists: dict[str, list[Path]] = {}
    for name, value in vars(module).items():
        paths = _paths(value)
        if paths is not None:
            lists[name] = paths
        elif (inspect.isfunction(value) and "corpus" in name.lower()
              and not name.startswith("test")
              and value.__module__ == getattr(module, "__name__", None)
              and not inspect.signature(value).parameters):
            built = _paths(value())
            if built is not None:
                lists[f"{name}()"] = built
    return {name: paths for name, paths in lists.items()
            if any(p.resolve().is_relative_to(CONFORMANCE) for p in paths)}


_HELD_SUITE = [rel for rel in _held() if rel.startswith("tests/")]


@pytest.mark.parametrize("rel", _HELD_SUITE)
def test_no_corpus_list_holds_a_program_refused_at_parse(rel: str) -> None:
    """Each corpus list a held suite module builds leaves out every program
    refused at parse.  A module that builds its list inside a test body is
    held by the census alone."""
    module = importlib.import_module(rel.removesuffix(".py").replace("/", "."))
    for name, paths in _corpus_lists(module).items():
        refused = sorted(p.name for p in paths if p.resolve() in UNPARSED)
        assert refused == [], f"{rel}: {name} holds {refused}"


def test_the_rule_leaves_out_the_parse_stage_entries_alone() -> None:
    """`parseable` drops exactly the manifest's parse-stage entries: the
    negatives the parser accepts stay in every held sweep's coverage."""
    manifest = json.loads((CONFORMANCE / "manifest.json").read_text(encoding="utf-8"))
    every = [CONFORMANCE / e["file"] for e in manifest]
    kept = parseable(every)
    dropped = {p.resolve() for p in every} - {p.resolve() for p in kept}
    declared = {(CONFORMANCE / e["file"]).resolve() for e in manifest
                if e.get("expected_error_stage") == "parse"}
    assert dropped == declared == UNPARSED
    assert (CONFORMANCE / "ch01_whitespace_nbsp_rejected.vera").resolve() in UNPARSED
    negatives_kept = [p for p in kept
                      if any(e["file"] == p.name and e.get("expected_error")
                             for e in manifest)]
    assert len(negatives_kept) > 50, len(negatives_kept)
