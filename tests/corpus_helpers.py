"""The corpus a sweep reads, less the programs that do not parse.

A sweep over the corpus (`examples/`, `tests/conformance/`, `tests/probes/`)
that parses, checks, formats or compiles each program it finds takes its list
through :func:`parseable`, which leaves out the conformance programs the
manifest declares refused at parse (``expected_error_stage: parse``, read by
`scripts/conformance_golden.py`'s ``unparsed_programs``).  Every other
program stays, the negative fixtures the parser accepts among them, so a
sweep's coverage of the check- and compile-stage negatives is unchanged.

`tests/test_corpus_sweeps_parse.py` holds every corpus sweep in `tests/` and
`scripts/` to this, so the next parse-stage fixture needs no edit to any of
them.
"""

from __future__ import annotations

import importlib.util
from collections.abc import Iterable
from pathlib import Path
from types import ModuleType

ROOT = Path(__file__).resolve().parent.parent
CONFORMANCE = ROOT / "tests" / "conformance"


def _golden() -> ModuleType:
    """scripts/conformance_golden.py, the manifest's rules."""
    spec = importlib.util.spec_from_file_location(
        "conformance_golden", ROOT / "scripts" / "conformance_golden.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


#: The conformance programs the manifest declares refused at parse, resolved.
UNPARSED: frozenset[Path] = _golden().unparsed_programs(CONFORMANCE)


def parses(path: Path | str) -> bool:
    """Whether *path* is a program the manifest does not declare refused at
    parse."""
    return Path(path).resolve() not in UNPARSED


def parseable(paths: Iterable[Path]) -> list[Path]:
    """*paths*, in their order, less the programs refused at parse."""
    return [path for path in paths if parses(path)]
