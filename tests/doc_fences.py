"""The documentation gate's fence reader, for the tests that read a document's
fences: ``scripts/doc_annotations.py``, which is not in a package.

Every test that asks what a fence of a document holds reads it through
``READER.read_document`` or ``READER.scan_html``; tests/test_doc_fences_2135.py
holds that none has a reader of its own.
"""

from __future__ import annotations

import importlib.util
from pathlib import Path
from types import ModuleType


def _load() -> ModuleType:
    path = Path(__file__).resolve().parent.parent / "scripts" / "doc_annotations.py"
    spec = importlib.util.spec_from_file_location("doc_annotations", path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


READER = _load()
