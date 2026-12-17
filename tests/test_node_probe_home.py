"""Whether Node can run the browser harness is decided in one place.

``tests/node_helpers.py`` locates Node, names the flag the harness runs with
and probes for it once; every test file that runs Node reads the answer from
there.  A test file that locates Node itself, spells a Node feature flag or
builds the harness's path is a second answer, and second answers drift: nine
files once asked only whether ``node`` was on ``PATH``, so a Node without
``--experimental-wasm-exnref`` failed their browser cells instead of skipping
them, and five more carried a copy of the probe.

This file reads every test module's tokens and names each one that holds a
probe of its own.  The allow-list is empty.
"""

from __future__ import annotations

import ast
import io
import tokenize
from pathlib import Path

from tests.node_helpers import HARNESS

TESTS = Path(__file__).resolve().parent

#: The one module that decides it.
HOME = TESTS / "node_helpers.py"

#: The test files allowed a probe of their own, by path under ``tests/``.
ALLOWED: frozenset[str] = frozenset()

#: What every Node feature flag starts with, and the harness's file name:
#: spelt here without either literal, so this file passes its own scan.
_FLAG_PREFIX = "--experimental-" + "wasm"
_HARNESS_FILE = HARNESS.name

#: The token types that end or open a logical line, which a docstring or a
#: bare string statement sits between.
_LINE_EDGES = {tokenize.NEWLINE, tokenize.INDENT, tokenize.DEDENT, tokenize.ENCODING}

#: Token types whose text is the inside of a string literal: a plain string,
#: and from Python 3.12 the literal parts of an f-string.
_STRING_TYPES = {tokenize.STRING} | (
    {tokenize.FSTRING_MIDDLE} if hasattr(tokenize, "FSTRING_MIDDLE") else set())


def _value(token: tokenize.TokenInfo) -> str | None:
    """A plain string literal's value, or None for anything else."""
    if token.type != tokenize.STRING:
        return None
    try:
        value = ast.literal_eval(token.string)
    except (ValueError, SyntaxError):
        return None
    return value if isinstance(value, str) else None


def own_probes(text: str) -> list[str]:
    """Each place *text* decides for itself whether Node can run the harness:
    it locates Node (``which("node")``), spells a Node feature flag, or builds
    the harness's path from its file name.  A docstring or a comment that
    mentions the flag decides nothing, and is not counted."""
    tokens = [t for t in tokenize.generate_tokens(io.StringIO(text).readline)
              if t.type not in (tokenize.NL, tokenize.COMMENT)]
    finds = []
    for i, token in enumerate(tokens):
        line = token.start[0]
        after = tokens[i + 1:i + 3]
        if (token.type == tokenize.NAME and token.string == "which"
                and len(after) == 2 and after[0].string == "("
                and _value(after[1]) == "node"):
            finds.append(f"line {line}: locates Node")
        if token.type not in _STRING_TYPES:
            continue
        before = tokens[i - 1].type if i else tokenize.ENCODING
        nxt = tokens[i + 1].type if i + 1 < len(tokens) else tokenize.NEWLINE
        if token.type == tokenize.STRING and before in _LINE_EDGES and nxt == tokenize.NEWLINE:
            continue  # a docstring or a bare string statement
        if _FLAG_PREFIX in token.string:
            finds.append(f"line {line}: spells a Node feature flag")
        if _value(token) == _HARNESS_FILE:
            finds.append(f"line {line}: builds the harness's path")
    return finds


def _test_modules() -> list[Path]:
    return sorted(p for p in TESTS.rglob("*.py") if p != HOME)


def test_no_test_file_decides_for_itself_whether_node_can_run_the_harness() -> None:
    finds = {}
    for path in _test_modules():
        rel = path.relative_to(TESTS).as_posix()
        if rel in ALLOWED:
            continue
        own = own_probes(path.read_text(encoding="utf-8"))
        if own:
            finds[rel] = own
    assert finds == {}, (
        "these test files decide for themselves whether Node can run the browser "
        "harness; import NODE, HAS_EXNREF, needs_node, harness_command or "
        f"node_command from tests/node_helpers.py instead: {finds}")


def test_the_allow_list_is_empty() -> None:
    assert ALLOWED == frozenset()


def test_the_scan_finds_each_probe_the_home_holds() -> None:
    """The scan is not vacuous: run over ``node_helpers.py`` it finds the
    three things that module is the one home of."""
    kinds = {find.split(": ", 1)[1] for find in own_probes(HOME.read_text(encoding="utf-8"))}
    assert kinds == {"locates Node", "spells a Node feature flag", "builds the harness's path"}


def _fixture(text: str) -> str:
    """*text* with ``FLAG`` and ``HARNESS_FILE`` spelt out, so this file's own
    strings hold neither and the scan above passes over it like any other."""
    return (text.replace("FLAG", _FLAG_PREFIX + "-exnref")
            .replace("HARNESS_FILE", _HARNESS_FILE))


def test_the_scan_reads_code_not_prose() -> None:
    text = _fixture(
        '"""A module that runs node FLAG."""\n'
        "# shutil.which('node') in a comment\n"
        "def f():\n"
        '    """Runs HARNESS_FILE with FLAG."""\n'
        "    return 1\n"
    )
    assert own_probes(text) == []


def test_the_scan_finds_each_shape_in_code() -> None:
    text = _fixture(
        "import shutil\n"
        'NODE = shutil.which("node")\n'
        "HARNESS = ROOT / 'vera' / 'browser' / 'HARNESS_FILE'\n"
        'cmd = [NODE, "FLAG", str(HARNESS)]\n'
        'cmd2 = [NODE, f"FLAG-{feature}"]\n'
    )
    assert own_probes(text) == [
        "line 2: locates Node",
        "line 3: builds the harness's path",
        "line 4: spells a Node feature flag",
        "line 5: spells a Node feature flag",
    ]
