"""scripts/render_lists.py, which writes the lists that have one source.

Rendered between `render_lists` markers are the built-in effect names, from
the registry `vera effects --json` publishes, into the editor grammars and
the two extension READMEs; the built-in type and constructor names, from
`vera.types` and `vera.prelude`, into the grammars; and the limitation
tables, from `limitations.json`, into KNOWN_ISSUES.md and the documents that
repeat them.  Each renderer is checked on a synthetic tree whose names and orders
cannot coincide with the shipped ones: a fixture renders to the expected
block, `--check` is red on a stale block and green after `--write`, a
second `--write` changes nothing, and one more entry in a source changes
exactly the blocks that source feeds.  The regex grammars are held to the
property their rendering order exists for: no effect name is shadowed by
its prefix.
"""

from __future__ import annotations

import copy
import importlib.util
import json
import os
import plistlib
import re
import subprocess
import sys
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

from tests.unicode_spec_oracle import tables

ROOT = Path(__file__).resolve().parent.parent
_SCRIPT = ROOT / "scripts" / "render_lists.py"


def _load() -> Any:
    spec = importlib.util.spec_from_file_location("render_lists_under_test", _SCRIPT)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


RL = _load()

VSCODE = "editors/vscode/syntaxes/vera.tmLanguage.json"
TEXTMATE = "editors/textmate/Vera.tmbundle/Syntaxes/Vera.tmLanguage"
VIM = "editors/vim-veralang/syntax/veralang.vim"
VSCODE_README = "editors/vscode/README.md"
TEXTMATE_README = "editors/textmate/README.md"

# Not the files' stale names, not in sorted order, and with a shared
# prefix, so a renderer that kept the old list, sorted it for itself, or
# let `Http` shadow `HttpServer` gives a different answer.
EFFECTS = ["Beta", "Http", "Alpha", "HttpServer"]


# ---------------------------------------------------------------------------
# A synthetic tree
# ---------------------------------------------------------------------------

_PLIST_HEAD = (
    '<?xml version="1.0" encoding="UTF-8"?>\n'
    '<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN"'
    ' "http://www.apple.com/DTDs/PropertyList-1.0.dtd">\n'
    '<plist version="1.0">\n'
)

_EFFECT_FILES = {
    VSCODE: (
        "{\n"
        '\t"patterns": [\n'
        "\t\t{\n"
        '\t\t\t"comment": "render_lists:effects",\n'
        '\t\t\t"name": "entity.name.type.effect.vera",\n'
        '\t\t\t"match": "\\\\b(Stale|Old)\\\\b"\n'
        "\t\t},\n"
        + "".join(
            "\t\t{\n"
            f'\t\t\t"comment": "render_lists:{block}",\n'
            '\t\t\t"name": "stale.vera",\n'
            '\t\t\t"match": "\\\\b(Stale)\\\\b"\n'
            "\t\t},\n"
            for block in RL.BUILTIN_BLOCKS)
        + "\t\t{\n"
        '\t\t\t"name": "keyword.other.vera",\n'
        '\t\t\t"match": "\\\\b(fn)\\\\b"\n'
        "\t\t}\n"
        "\t]\n"
        "}\n"
    ),
    TEXTMATE: (
        _PLIST_HEAD
        + "<dict>\n"
        "\t<key>patterns</key>\n"
        "\t<array>\n"
        "\t\t<!-- Built-in effects -->\n"
        "\t\t<!-- render_lists:begin effects -->\n"
        "\t\t<dict>\n"
        "\t\t\t<key>name</key>\n"
        "\t\t\t<string>entity.name.type.effect.vera</string>\n"
        "\t\t\t<key>match</key>\n"
        "\t\t\t<string>\\b(Stale|Old)\\b</string>\n"
        "\t\t</dict>\n"
        "\t\t<!-- render_lists:end effects -->\n"
        + "".join(
            f"\t\t<!-- render_lists:begin {block} -->\n"
            "\t\t<dict>\n"
            "\t\t\t<key>name</key>\n"
            "\t\t\t<string>stale.vera</string>\n"
            "\t\t\t<key>match</key>\n"
            "\t\t\t<string>\\b(Stale)\\b</string>\n"
            "\t\t</dict>\n"
            f"\t\t<!-- render_lists:end {block} -->\n"
            for block in RL.BUILTIN_BLOCKS)
        + "\t</array>\n"
        "</dict>\n"
        "</plist>\n"
    ),
    VIM: (
        '" Built-in effects\n'
        '" render_lists:begin effects\n'
        "syntax keyword veraEffectType Stale Old\n"
        '" render_lists:end effects\n'
        + "".join(
            f'" render_lists:begin {block}\n'
            "syntax keyword veraStale Stale\n"
            f'" render_lists:end {block}\n'
            for block in RL.BUILTIN_BLOCKS)
        + "syntax match veraTypeRef '\\<[A-Z][A-Za-z0-9_]*\\>'\n"
    ),
    VSCODE_README: (
        "**Syntax highlighting**:\n\n"
        "- **Slots** — highlighted.\n"
        "  <!-- render_lists:begin effects -->\n"
        "- **Effects** — built-in effects (`Stale`, `Old`) and calls"
        " (`IO.print`, `Exn.throw`) are highlighted.\n"
        "  <!-- render_lists:end effects -->\n"
        "- **Holes** — highlighted.\n"
    ),
    TEXTMATE_README: (
        "## What gets highlighted\n\n"
        "<!-- render_lists:begin effects -->\n"
        "**Effects** — built-in effects (`Stale`, `Old`) are recognised.\n"
        "<!-- render_lists:end effects -->\n\n"
        "**Other features.**\n"
    ),
}

_LINK = "[#{n}](https://github.com/aallan/vera/issues/{n})"

_DATA: dict[str, Any] = {
    "about": "A fixture.",
    "tables": [
        {
            "table": "DOC.md#limitations",
            "header": "| Limitation | Issue |",
            "rule": "|---|---|",
            "issue_column": 1,
            "rows": ["10", "none"],
        },
        {
            "table": "sub/OTHER.md#limitations",
            "header": "| Limitation | Issue | Notes |",
            "rule": "|--|--|--|",
            "issue_column": 1,
            "rows": ["pair", "10"],
        },
    ],
    "limitations": [
        {
            "id": "10",
            "issues": [10],
            "rows": {
                "DOC.md#limitations": ["Ten, at length."],
                "sub/OTHER.md#limitations": ["Ten", "a note on ten"],
            },
        },
        {
            "id": "none",
            "issues": [],
            "rows": {"DOC.md#limitations": ["Deliberate behaviour, `a \\| b`."]},
        },
        {
            "id": "pair",
            "issues": [21, 22],
            "rows": {"sub/OTHER.md#limitations": ["Two at once", "both"]},
        },
    ],
}

_DOCS = {
    "DOC.md": (
        "# Doc\n\n"
        "## Limitations\n\n"
        "Prose before the table.\n\n"
        "<!-- render_lists:begin limitations -->\n"
        "| stale |\n"
        "<!-- render_lists:end limitations -->\n\n"
        "## After\n"
    ),
    "sub/OTHER.md": (
        "## Other\n\n"
        "<!-- render_lists:begin limitations -->\n"
        "<!-- render_lists:end limitations -->\n"
    ),
}

_DOC_BLOCK = (
    "| Limitation | Issue |\n"
    "|---|---|\n"
    f"| Ten, at length. | {_LINK.format(n=10)} |\n"
    "| Deliberate behaviour, `a \\| b`. | none |\n"
)
_OTHER_BLOCK = (
    "| Limitation | Issue | Notes |\n"
    "|--|--|--|\n"
    f"| Two at once | {_LINK.format(n=21)}, {_LINK.format(n=22)} | both |\n"
    f"| Ten | {_LINK.format(n=10)} | a note on ten |\n"
)


def _signature_tables() -> str:
    """Each signature block, one stale row naming an entry every registry
    the tests render from has: `abs`, or an effect's operation."""
    first = {"IO": "`print`", "State": "`get`", "Http": "`get`",
             "Inference": "`Inference.complete`"}
    parts = []
    for block, effect in RL.SIGNATURE_BLOCKS.items():
        head = "Operation" if effect else "Function"
        name = first[effect] if effect else "`abs`"
        parts.append(
            f"<!-- render_lists:begin {block} -->\n"
            f"| {head} | Signature | Description |\n"
            "|---|---|---|\n"
            f"| {name} | `stale` | Its own words, `a \\| b`. |\n"
            f"<!-- render_lists:end {block} -->\n\n")
    return "# Chapter nine\n\n" + "".join(parts)


#: The two blocks of the types an ability holds for and a collection is
#: keyed by, each stale.
_TYPE_RULES = "".join(
    f"\n<!-- render_lists:begin {block} -->\n- stale\n"
    f"<!-- render_lists:end {block} -->\n"
    for block in ("ability-types", "key-types"))

_UNICODE_VERSION = ("<!-- render_lists:begin unicode-version -->\nstale\n"
                    "<!-- render_lists:end unicode-version -->\n")

#: The roster and the signature tables, each block stale.
_REGISTRY_FILES = {
    RL.ROSTER: (
        "// The runtime.\n"
        "// render_lists:begin host-imports\n"
        "// stale\n"
        "// render_lists:end host-imports\n"
        "// render_lists:begin element-sizes\n"
        "// stale\n"
        "// render_lists:end element-sizes\n"
        "export function f() {}\n"
    ),
    RL.SPEC: _signature_tables() + _TYPE_RULES + _UNICODE_VERSION,
    "THIRD_PARTY_LICENSES.md": "# Notices\n\n" + _UNICODE_VERSION,
    **{path: ("# A document\n\n<!-- render_lists:begin reserved-names -->\n"
              "- stale\n<!-- render_lists:end reserved-names -->\n"
              + (_TYPE_RULES if path in RL.TYPE_RULE_TARGETS else "")
              + (_UNICODE_VERSION if path in RL.UNICODE_VERSION_TARGETS else ""))
       for path in RL.RESERVED_TARGETS},
    RL.COMMANDS_TARGET: ("# The toolchain\n\n<!-- render_lists:begin command-options -->\n"
                         "| stale |\n<!-- render_lists:end command-options -->\n"),
    RL.IO_LIBRARY: ("-- The library.\n\npublic fn f(@Unit -> @Nat)\n"
                    "  -- render_lists:begin heap-ceiling\n  -- stale\n"
                    "  -- render_lists:end heap-ceiling\n"),
    RL.HTML_LIBRARY: ("-- The library.\n\npublic fn f(@Unit -> @Nat)\n"
                      "  -- render_lists:begin named-references\n  -- stale\n"
                      "  -- render_lists:end named-references\n"),
}

_ALL_FILES = {**_EFFECT_FILES, **_DOCS, **_REGISTRY_FILES}


def _write(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")


def _tree(root: Path, data: dict[str, Any] | None = None) -> Path:
    for rel, text in _ALL_FILES.items():
        _write(root / rel, text)
    _write(root / "limitations.json", json.dumps(data or _DATA, indent=2) + "\n")
    return root


def _snapshot(root: Path) -> dict[str, bytes]:
    return {
        p.relative_to(root).as_posix(): p.read_bytes()
        for p in sorted(root.rglob("*")) if p.is_file()
    }


def _rendered(blocks: list[Any]) -> dict[tuple[str, str], str]:
    return {(b.path, b.name): b.new for b in blocks}


def _effect_rules(node: Any) -> list[str]:
    """Every `match` of a rule scoped `entity.name.type.effect.vera`."""
    found: list[str] = []
    if isinstance(node, dict):
        if node.get("name") == "entity.name.type.effect.vera" and "match" in node:
            found.append(str(node["match"]))
        for value in node.values():
            found += _effect_rules(value)
    elif isinstance(node, list):
        for value in node:
            found += _effect_rules(value)
    return found


def _effect_regex(path: str, text: str) -> str:
    """The effect rule's pattern, read the way the editor reads the file:
    as JSON, or as a property list (which the markers must leave valid)."""
    if path.endswith(".json"):
        tree = json.loads(text)
    else:
        tree = plistlib.loads(text.encode("utf-8"))
    (pattern,) = _effect_rules(tree)
    return pattern


def _assert_unshadowed(pattern: str, names: list[str]) -> None:
    """Each name matches as itself: through the whole pattern, and through
    its alternation alone, without the word boundaries around it, so the
    order is what keeps `Http` from taking the start of `HttpServer`."""
    group = re.fullmatch(r"\\b\((.*)\)\\b", pattern)
    assert group is not None, pattern
    bare = re.compile(f"(?:{group.group(1)})")
    for name in names:
        assert re.findall(pattern, name) == [name], (pattern, name)
        found = bare.match(name)
        assert found is not None and found.group(0) == name, (group.group(1), name)


# ---------------------------------------------------------------------------
# Markers
# ---------------------------------------------------------------------------


class TestMarkers:
    def test_a_block_is_the_lines_between_its_markers(self) -> None:
        text = "a\n<!-- render_lists:begin x -->\nb\nc\n<!-- render_lists:end x -->\nd\n"
        spans = RL.read_blocks(text, "f.md")
        assert isinstance(spans, dict)
        start, end = spans["x"]
        assert text[start:end] == "b\nc\n"

    def test_a_vim_block_uses_vim_comments(self) -> None:
        text = '" render_lists:begin x\nsyntax keyword K A\n" render_lists:end x\n'
        spans = RL.read_blocks(text, "f.vim")
        assert isinstance(spans, dict)
        start, end = spans["x"]
        assert text[start:end] == "syntax keyword K A\n"

    def test_the_json_anchor_block_is_the_rest_of_its_object(self) -> None:
        """JSON has no comments, so the marker is a TextMate `comment` key
        and the block runs from the key to the end of its rule."""
        text = _EFFECT_FILES[VSCODE]
        spans = RL.read_blocks(text, "g.json")
        assert isinstance(spans, dict)
        start, end = spans["effects"]
        assert text[start:end] == (
            '\t\t\t"name": "entity.name.type.effect.vera",\n'
            '\t\t\t"match": "\\\\b(Stale|Old)\\\\b"\n'
        )

    @pytest.mark.parametrize(
        ("text", "reason"),
        [
            ("<!-- render_lists:end x -->\n", "begin marker is missing"),
            ("<!-- render_lists:begin x -->\n", "end marker is missing"),
            (
                "<!-- render_lists:begin x -->\n<!-- render_lists:begin x -->\n"
                "<!-- render_lists:end x -->\n",
                "appears twice",
            ),
            ("<!-- render_lists:end x -->\n<!-- render_lists:begin x -->\n", "before"),
            ("prose naming render_lists:begin x inline\n", "line of its own"),
        ],
    )
    def test_markers_it_cannot_read_are_refused(self, text: str, reason: str) -> None:
        spans = RL.read_blocks(text, "f.md")
        assert isinstance(spans, str)
        assert reason in spans

    @pytest.mark.parametrize("suffix", [
        suffix for syntax in RL._SYNTAXES.values()
        for suffix in syntax.suffixes or (".md",)])
    def test_a_missing_block_names_its_own_begin_marker(
        self, suffix: str, tmp_path: Path,
    ) -> None:
        """A file of every suffix of every syntax the renderer reads,
        holding none of the block it must: the refusal shows the begin
        marker in that file's own syntax, a marker its own pattern reads as
        that block's begin.  When the examples were a second table, a
        `.vera` file raised `KeyError` here."""
        path = f"lib/f{suffix}"
        (tmp_path / "lib").mkdir()
        (tmp_path / path).write_text("nothing here\n", encoding="utf-8")
        read = RL._read(tmp_path, path, {"blk"})
        assert isinstance(read, str), read
        shown = re.search(r"opens with `(.*)`", read)
        assert shown is not None, read
        # Alone in a file, the begin marker opens `blk` and nothing closes it.
        spans = RL.read_blocks(shown.group(1) + "\n", path)
        assert spans in ("the `blk` block's end marker is missing",
                         "the `blk` block's rule never closes"), spans

    def test_a_block_the_renderer_does_not_know_is_refused(self, tmp_path: Path) -> None:
        """A misspelt or leftover block in a target file is an error, not a
        block nothing renders."""
        root = _tree(tmp_path)
        doc = root / "DOC.md"
        doc.write_text(
            doc.read_text(encoding="utf-8")
            + "<!-- render_lists:begin limitation -->\n"
            "<!-- render_lists:end limitation -->\n",
            encoding="utf-8",
        )
        _blocks, errors = RL.plan(root, effects=EFFECTS)
        assert any("`limitation`" in e and "DOC.md" in e for e in errors), errors


# ---------------------------------------------------------------------------
# The effect list
# ---------------------------------------------------------------------------


class TestEffects:
    def test_each_target_renders_the_registry(self, tmp_path: Path) -> None:
        root = _tree(tmp_path)
        blocks, errors = RL.effect_blocks(root, EFFECTS)
        assert errors == []
        assert _rendered(blocks) == {
            (VSCODE, "effects"): (
                '\t\t\t"name": "entity.name.type.effect.vera",\n'
                '\t\t\t"match": "\\\\b(Beta|HttpServer|Http|Alpha)\\\\b"\n'
            ),
            (TEXTMATE, "effects"): (
                "\t\t<dict>\n"
                "\t\t\t<key>name</key>\n"
                "\t\t\t<string>entity.name.type.effect.vera</string>\n"
                "\t\t\t<key>match</key>\n"
                "\t\t\t<string>\\b(Beta|HttpServer|Http|Alpha)\\b</string>\n"
                "\t\t</dict>\n"
            ),
            (VIM, "effects"): "syntax keyword veraEffectType Beta Http Alpha HttpServer\n",
            (VSCODE_README, "effects"): (
                "- **Effects** — built-in effects (`Beta`, `Http`, `Alpha`,"
                " `HttpServer`) and calls (`IO.print`, `Exn.throw`) are"
                " highlighted.\n"
            ),
            (TEXTMATE_README, "effects"): (
                "**Effects** — built-in effects (`Beta`, `Http`, `Alpha`,"
                " `HttpServer`) are recognised.\n"
            ),
        }

    @pytest.mark.parametrize(
        ("names", "order"),
        [
            (["Http", "HttpServer"], ["HttpServer", "Http"]),
            (["HttpServer", "Http"], ["HttpServer", "Http"]),
            (["A", "AB", "ABC", "B"], ["ABC", "AB", "A", "B"]),
            (["B", "A", "AB"], ["B", "AB", "A"]),
            (["Zed", "Alpha"], ["Zed", "Alpha"]),
        ],
    )
    def test_a_longer_name_comes_before_its_prefix(
        self, names: list[str], order: list[str]
    ) -> None:
        """And nothing else moves: the registry's order stands wherever no
        name is another's prefix."""
        assert RL.alternation_order(names) == order

    @pytest.mark.parametrize("path", [VSCODE, TEXTMATE])
    def test_no_name_is_shadowed_in_a_rendered_regex(self, path: str, tmp_path: Path) -> None:
        root = _tree(tmp_path)
        _files, errors = RL.write(root, effects=EFFECTS)
        assert errors == []
        pattern = _effect_regex(path, (root / path).read_text(encoding="utf-8"))
        _assert_unshadowed(pattern, EFFECTS)
        assert re.findall(pattern, "HttpServer.serve") == ["HttpServer"]
        assert re.findall(pattern, "Http.get") == ["Http"]

    @pytest.mark.parametrize("path", [VSCODE, TEXTMATE])
    def test_no_name_is_shadowed_in_a_shipped_grammar(self, path: str) -> None:
        """`Http` does not match inside `HttpServer`, `HttpServer` does not
        swallow `Http`, and every name the shipped grammar lists matches as
        itself.  The names are the grammar's own: whether they are the
        registry's is the release's freshness check, not this one's."""
        pattern = _effect_regex(path, (ROOT / path).read_text(encoding="utf-8"))
        group = re.fullmatch(r"\\b\((.*)\)\\b", pattern)
        assert group is not None, pattern
        names = group.group(1).split("|")
        assert {"Http", "HttpServer"} <= set(names)
        _assert_unshadowed(pattern, names)
        assert re.findall(pattern, "HttpServer") == ["HttpServer"]
        assert re.findall(pattern, "Http") == ["Http"]
        assert re.findall(pattern, "Https") == []

    @pytest.mark.parametrize(
        ("path", "old", "new"),
        [
            (VSCODE_README, "(`Stale`, `Old`)", "Stale and Old"),
            (TEXTMATE_README, "(`Stale`, `Old`)", "(`Stale`, `Old`) or (`Stale`)"),
            (VIM, "syntax keyword veraEffectType Stale Old", "syntax match veraEffectType 'Stale'"),
            (TEXTMATE, "<string>\\b(Stale|Old)\\b</string>", "<string>Stale</string>"),
            (VSCODE, '"match": "\\\\b(Stale|Old)\\\\b"', '"match": "Stale"'),
        ],
    )
    def test_a_block_without_one_effect_list_is_refused(
        self, path: str, old: str, new: str, tmp_path: Path
    ) -> None:
        root = _tree(tmp_path)
        target = root / path
        text = target.read_text(encoding="utf-8")
        assert old in text
        target.write_text(text.replace(old, new), encoding="utf-8")
        _blocks, errors = RL.effect_blocks(root, EFFECTS)
        assert any(path in e and "effect list" in e for e in errors), errors

    def test_one_more_effect_changes_each_effect_block_by_that_name(
        self, tmp_path: Path
    ) -> None:
        """The registry feeds five blocks: one more effect changes each of
        them, by that name and nothing else, and no limitation table."""
        root = _tree(tmp_path)
        before, errors = RL.plan(root, effects=EFFECTS)
        assert errors == []
        after, errors = RL.plan(root, effects=[*EFFECTS, "Gamma"])
        assert errors == []
        old, new = _rendered(before), _rendered(after)
        changed = {key for key in old if old[key] != new[key]}
        assert changed == {(p, "effects") for p in _EFFECT_FILES}
        for key in changed:
            assert "Gamma" in new[key]
            assert re.sub(r"\|Gamma|, `Gamma`| Gamma", "", new[key]) == old[key], key

    @pytest.mark.parametrize(
        "rel",
        [
            "editors/helix/syntax/vera.toml",
            "editors/emacs/vera-mode.el",
            "editors/zed/queries/highlights.scm",
            "editors/sublime/Vera.sublime-syntax",
            "editors/zed/vera.tmLanguage.json",
        ],
    )
    def test_an_unlisted_grammar_is_refused(self, rel: str, tmp_path: Path) -> None:
        """A new grammar nobody added to the targets would carry a list
        nothing renders, so it fails rather than shipping unrendered."""
        root = _tree(tmp_path)
        assert RL.effect_blocks(root, EFFECTS)[1] == []
        _write(root / rel, "no effect names here\n")
        _blocks, errors = RL.effect_blocks(root, EFFECTS)
        assert any(rel in e for e in errors), errors

    def test_discovery_finds_exactly_the_shipped_grammars(self) -> None:
        """Discovery must not flag every file under editors/ (the Vim
        ftplugin and ftdetect files, the READMEs, the extension's code)."""
        assert sorted(RL.discovered_grammars(ROOT)) == sorted(RL.GRAMMARS)

    def test_every_effect_target_is_in_the_tree(self) -> None:
        for rel in RL.EFFECT_TARGETS:
            assert (ROOT / rel).is_file(), rel

    def test_the_registry_is_read_from_the_tree_being_rendered(
        self, tmp_path: Path
    ) -> None:
        """`scripts/` is not a package, so a bare `import vera` resolves
        through site-packages, which from a worktree is another checkout.
        Run as a script inside a tree whose `vera` lists `Gamma`, the
        renderer must render `Gamma`.  In-process `vera` is already
        imported, so only a subprocess can show it."""
        root = _tree(tmp_path)
        _write(root / "scripts" / "render_lists.py", _SCRIPT.read_text(encoding="utf-8"))
        _write(root / "vera" / "__init__.py", "")
        _write(
            root / "vera" / "introspect.py",
            "def effects_payload():\n"
            f"    names = {[*EFFECTS, 'Gamma']!r}\n"
            '    return {"items": [{"name": n, "kind": "effect"} for n in names]\n'
            '            + [{"name": "Eq", "kind": "ability"}]}\n',
        )
        _write(root / "vera" / "builtins.py", _PLANTED_BUILTINS)
        _write(root / "vera" / "types.py", _PLANTED_TYPES)
        _write(root / "vera" / "prelude.py", _PLANTED_PRELUDE)
        _write(root / "vera" / "environment.py", _PLANTED_ENVIRONMENT)
        _write(root / "vera" / "abilities.py", _PLANTED_ABILITIES)
        _write(root / "scripts" / "unicode_tables.py", 'VERSION = "99.0.0"\n')
        env = {k: v for k, v in os.environ.items() if k != "PYTHONPATH"}
        env["PYTHONIOENCODING"] = "utf-8"

        def run(flag: str) -> subprocess.CompletedProcess[str]:
            return subprocess.run(
                [sys.executable, str(root / "scripts" / "render_lists.py"), flag],
                capture_output=True, text=True, encoding="utf-8", env=env,
                cwd=root, timeout=120, check=False,
            )

        stale = run("--check")
        assert stale.returncode == 1, stale.stdout + stale.stderr
        assert VSCODE in stale.stderr and "DOC.md" in stale.stderr
        written = run("--write")
        assert written.returncode == 0, written.stdout + written.stderr
        vim = (root / VIM).read_text(encoding="utf-8")
        assert "Gamma" in vim and "Eq" not in vim
        assert "syntax keyword veraPrimitiveType GammaPrimitive\n" in vim
        assert "syntax keyword veraAdtType GammaType\n" in vim
        assert "syntax keyword veraConstructor MkGamma\n" in vim
        roster = (root / RL.ROSTER).read_text(encoding="utf-8")
        assert '["gamma_op", "gamma", ""],' in roster
        spec = (root / RL.SPEC).read_text(encoding="utf-8")
        assert "| `abs` | `Gamma -> Gamma` |" in spec
        assert "- `Eq`: `Gamma`.\n" in spec and "- `Delta`.\n" in spec
        assert ("- `Show`: `Gamma` and `Beta`; `Zeta` or `Eta` of types that"
                " satisfy `Show`; a data type each of whose fields has a type"
                " that satisfies `Show`.\n") in spec
        fresh = run("--check")
        assert fresh.returncode == 0, fresh.stdout + fresh.stderr


#: A registry a planted `vera` package holds: one host import, one
#: built-in and each signature table's effect with one operation.
_PLANTED_BUILTINS = """\
class _Row:
    def __init__(self, name, family, instance=""):
        self.name, self.family, self.instance = name, family, instance


class _Signature:
    params = ("Gamma",)
    ret = "Gamma"
    forall = None


class _Spec:
    signature = _Signature()


HOST_IMPORTS = [_Row("gamma_op", "gamma")]
BUILTINS = {"abs": _Spec()}


def listed_builtins():
    return list(BUILTINS)
"""
_PLANTED_TYPES = """\
PRIMITIVES = {"GammaPrimitive": None}


class FunctionType:
    pass


def pretty_type(ty):
    return str(ty)
"""
_PLANTED_ABILITIES = """\
class _Ability:
    named, by_component, derives = ("Gamma",), (), False


class _Derived:
    named, by_component, derives = ("Gamma", "Beta"), ("Zeta", "Eta"), True


ABILITIES = {"Eq": _Ability(), "Show": _Derived()}
KEY_TYPES = ("Delta",)
"""
_PLANTED_PRELUDE = """\
def reserved_function_names():
    return frozenset({"gamma_map"})


def reserved_type_names():
    return frozenset({"GammaType"})


def builtin_constructor_names():
    return frozenset({"MkGamma", "GammaType"})
"""
_PLANTED_ENVIRONMENT = """\
class _Op:
    param_types = ("Gamma",)
    return_type = "Gamma"


class _Effect:
    def __init__(self, op):
        self.operations = {op: _Op()}


class TypeEnv:
    effects = {"IO": _Effect("print"), "State": _Effect("get"),
               "Http": _Effect("get"), "Inference": _Effect("complete")}
"""


# ---------------------------------------------------------------------------
# The built-in type and constructor names
# ---------------------------------------------------------------------------

_CAPITALISED = r"[A-Z][A-Za-z0-9_]*"

#: What each grammar scopes a name of each kind as (a highlight group, in
#: Vim), written out: the renderer's own table is what these hold.
_PRIMITIVE, _TYPE, _CONSTRUCTOR = "primitive", "type", "constructor"
_TEXTMATE_SCOPES = {
    "support.type.primitive.vera": _PRIMITIVE,
    "support.type.adt.vera": _TYPE,
    "entity.name.tag.constructor.vera": _CONSTRUCTOR,
}
_SCOPES = {
    VSCODE: _TEXTMATE_SCOPES,
    TEXTMATE: _TEXTMATE_SCOPES,
    VIM: {"veraPrimitiveType": _PRIMITIVE, "veraAdtType": _TYPE,
          "veraConstructor": _CONSTRUCTOR},
}
_EFFECT_SCOPES = {"entity.name.type.effect.vera", "veraEffectType"}


def _grammar(path: str, text: str) -> dict[str, Any]:
    """A TextMate grammar, read the way the editor reads the file."""
    tree = json.loads(text) if path.endswith(".json") else plistlib.loads(text.encode("utf-8"))
    assert isinstance(tree, dict)
    return tree


def _name_lists(path: str, text: str) -> list[tuple[str, list[str]]]:
    """Every list of capitalised names in a grammar, the effects' apart,
    with the scope (in Vim, the group) it is given."""
    found: list[tuple[str, list[str]]] = []
    if path == VIM:
        for line in re.findall(rf"^syntax keyword \w+(?: {_CAPITALISED})+$", text, re.M):
            _syntax, _keyword, group, *names = line.split()
            found.append((group, names))
    else:
        def walk(node: Any) -> None:
            if isinstance(node, dict):
                listed = re.fullmatch(
                    rf"\\b\(({_CAPITALISED}(?:\|{_CAPITALISED})*)\)\\b", str(node.get("match")))
                if listed:
                    found.append((str(node["name"]), listed.group(1).split("|")))
                for value in node.values():
                    walk(value)
            elif isinstance(node, list):
                for value in node:
                    walk(value)
        walk(_grammar(path, text))
    return [(scope, names) for scope, names in found if scope not in _EFFECT_SCOPES]


def _scope_at(path: str, text: str) -> Callable[[str, int], str | None]:
    """How the shipped grammar scopes the capitalised name at a column of a
    line: the first top-level rule that matches there, as a TextMate engine
    picks it, or Vim's last keyword list to hold the name (a keyword wins
    over every match and region)."""
    if path == VIM:
        groups = {name: group for group, names in _name_lists(path, text) for name in names}

        def vim_scope(line: str, column: int) -> str | None:
            word = re.compile(_CAPITALISED).match(line, column)
            return groups.get(word.group(0)) if word else None
        return vim_scope
    grammar = _grammar(path, text)
    repository = grammar.get("repository", {})
    rules: list[tuple[str | None, re.Pattern[str]]] = []

    def collect(patterns: list[dict[str, Any]]) -> None:
        for rule in patterns:
            if "include" in rule:
                included = repository[rule["include"].removeprefix("#")]
                collect(included.get("patterns", [included]))
            elif "match" in rule and not re.match(r"\(?@", rule["match"]):
                # A slot rule begins at its `@`, so it matches at no name.
                rules.append((rule.get("name"), re.compile(rule["match"])))
    collect(grammar["patterns"])

    def textmate_scope(line: str, column: int) -> str | None:
        return next((name for name, rule in rules if rule.match(line, column)), None)
    return textmate_scope


def _compiler_names() -> dict[str, set[str]]:
    """The names the compiler has built in, by kind, each constructor read
    off the type checker's environment.  A name that is a type and its own
    constructor (`UrlParts`) is a type: one word has one scope."""
    from vera.environment import TypeEnv
    from vera.prelude import reserved_type_names
    from vera.types import PRIMITIVES

    types = set(reserved_type_names())
    return {_PRIMITIVE: set(PRIMITIVES), _TYPE: types,
            _CONSTRUCTOR: set(TypeEnv().constructors) - types}


def _type_names_written(program: Any) -> list[tuple[str, int, int]]:
    """Every type name a program writes as a named type, with the line and
    column (from 1) it is written at."""
    from vera import ast

    found: list[tuple[str, int, int]] = []

    def walk(node: Any) -> None:
        if isinstance(node, ast.NamedType) and node.span is not None:
            found.append((node.name, node.span.line, node.span.column))
        if isinstance(node, (list, tuple)):
            for item in node:
                walk(item)
        elif hasattr(node, "__dataclass_fields__"):
            for field in node.__dataclass_fields__:
                walk(getattr(node, field))
    walk(program)
    return found


class TestBuiltinNames:
    """Each grammar's lists of built-in types and constructors are the
    compiler's: the class is a grammar restating a compiler fact."""

    def test_each_grammar_renders_the_names_and_their_scope(self, tmp_path: Path) -> None:
        """A stale list under a stale scope is written over, both of them."""
        root = _tree(tmp_path)
        names = {"primitive-types": ["Bit"], "builtin-types": ["Bag", "BagOf"],
                 "constructors": ["Mk", "MkBag"]}
        blocks, errors = RL.builtin_name_blocks(root, names)
        assert errors == []
        rendered = _rendered(blocks)
        assert set(rendered) == {(p, b) for p in RL.GRAMMARS for b in names}
        assert rendered[(VSCODE, "builtin-types")] == (
            '\t\t\t"name": "support.type.adt.vera",\n'
            '\t\t\t"match": "\\\\b(BagOf|Bag)\\\\b"\n'
        )
        assert rendered[(TEXTMATE, "primitive-types")] == (
            "\t\t<dict>\n"
            "\t\t\t<key>name</key>\n"
            "\t\t\t<string>support.type.primitive.vera</string>\n"
            "\t\t\t<key>match</key>\n"
            "\t\t\t<string>\\b(Bit)\\b</string>\n"
            "\t\t</dict>\n"
        )
        assert rendered[(VIM, "constructors")] == "syntax keyword veraConstructor Mk MkBag\n"

    @pytest.mark.parametrize("path", [VSCODE, TEXTMATE, VIM])
    def test_a_grammar_lists_the_compilers_names_and_no_other(self, path: str) -> None:
        """Every name once, whatever scope it is under: a word in two lists
        has two answers, and Vim takes the later."""
        lists = _name_lists(path, (ROOT / path).read_text(encoding="utf-8"))
        listed = [name for _scope, names in lists for name in names]
        compilers = set().union(*_compiler_names().values())
        assert (sorted(compilers - set(listed)), sorted(set(listed) - compilers)) == ([], [])
        assert len(listed) == len(set(listed))

    @pytest.mark.parametrize("path", [VSCODE, TEXTMATE, VIM])
    def test_each_kind_of_name_has_its_scope(self, path: str) -> None:
        """The primitives are `vera.types.PRIMITIVES`, and no built-in type
        is under `storage.type`, which many themes colour as a keyword."""
        text = (ROOT / path).read_text(encoding="utf-8")
        by_kind: dict[str, set[str]] = {}
        for scope, names in _name_lists(path, text):
            by_kind.setdefault(_SCOPES[path].get(scope, scope), set()).update(names)
        assert by_kind == _compiler_names()
        if path == VIM:
            for group in _SCOPES[VIM]:
                assert re.search(rf"^highlight default link {group} \w+$", text, re.M), group

    @pytest.mark.parametrize("path", [VSCODE, TEXTMATE, VIM])
    def test_check_fails_when_a_grammar_drops_a_name(
        self, path: str, tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        """`--check` over a copy of the shipped tree, rendered: green, and
        red naming the grammar for one name gone from any of its lists."""
        for rel in (*RL._targets(ROOT), RL.DATA):
            _write(tmp_path / rel, (ROOT / rel).read_text(encoding="utf-8"))
        assert RL.write(tmp_path)[1] == []
        monkeypatch.setattr(RL, "ROOT", tmp_path)
        monkeypatch.setattr(sys, "path", list(sys.path))
        assert RL.main(["--check"]) == 0, capsys.readouterr().err
        target = tmp_path / path
        text = target.read_text(encoding="utf-8")
        lists = _name_lists(path, text)
        assert len(lists) >= 3
        between = " " if path == VIM else "|"
        for _scope, names in lists:
            whole = between.join(names)
            assert text.count(whole) == 1
            target.write_text(
                text.replace(whole, between.join(names[1:])), encoding="utf-8")
            capsys.readouterr()
            assert RL.main(["--check"]) == 1, f"--check passed without {names[0]}"
            assert path in capsys.readouterr().err

    @pytest.mark.parametrize("path", [VSCODE, TEXTMATE, VIM])
    def test_the_corpus_built_in_types_get_their_scope(self, path: str) -> None:
        """Over every example and conformance program that parses: each
        built-in type name, where the program writes it, is matched by the
        rule for its kind and by no rule before it."""
        from tests.corpus_helpers import parseable
        from vera.parser import parse_to_ast

        compilers = _compiler_names()
        kinds = {name: kind for kind in (_PRIMITIVE, _TYPE) for name in compilers[kind]}
        scope_at = _scope_at(path, (ROOT / path).read_text(encoding="utf-8"))
        wrong: dict[tuple[str, str | None], str] = {}
        seen: set[str] = set()
        for program in parseable(sorted(
                [*(ROOT / "examples").rglob("*.vera"),
                 *(ROOT / "tests" / "conformance").rglob("*.vera")])):
            source = program.read_text(encoding="utf-8")
            lines = source.split("\n")
            for name, line, column in _type_names_written(parse_to_ast(source)):
                if name not in kinds:
                    continue
                assert lines[line - 1].startswith(name, column - 1), (program, line, name)
                seen.add(name)
                scope = scope_at(lines[line - 1], column - 1)
                if scope is None or _SCOPES[path].get(scope) != kinds[name]:
                    wrong.setdefault((name, scope), f"{program.name}:{line}")
        assert wrong == {}
        # The corpus reaches the two kinds, and the types the grammars lacked.
        assert {"Int", "Byte", "Array", "Request", "Response"} <= seen

    @pytest.mark.parametrize("path", [VSCODE, TEXTMATE])
    def test_a_name_the_compiler_lacks_is_scoped_as_any_other(self, path: str) -> None:
        """An example program's `Cons` is a user's constructor, and has the
        scope a user's constructor has."""
        scope_at = _scope_at(path, (ROOT / path).read_text(encoding="utf-8"))
        for name in ("Cons", "MkPositive", "Red", "Fn"):
            assert scope_at(f"{name}(", 0) == scope_at("Whatever(", 0) == "entity.name.tag.vera"

    @pytest.mark.parametrize("path", [VSCODE_README, TEXTMATE_README])
    def test_a_readme_names_the_scopes_the_grammar_has(self, path: str) -> None:
        """The README's scope table is hand-kept (a marker line would end
        the table), so its built-in rows are held to the grammar: each names
        built-ins of one kind, under that kind's scope."""
        rows = dict(re.findall(
            r"^\| (`[^|]*`) \| `([a-z.-]+)` \|$", (ROOT / path).read_text(encoding="utf-8"), re.M))
        kinds = {name: kind for kind, names in _compiler_names().items() for name in names}
        shown = {}
        for names, scope in rows.items():
            words = re.findall(rf"`({_CAPITALISED})`", names)
            if any(word in kinds for word in words):
                assert {_TEXTMATE_SCOPES.get(scope)} == {kinds.get(word) for word in words}, names
                shown[scope] = names
        assert set(shown) == set(_TEXTMATE_SCOPES)


# ---------------------------------------------------------------------------
# The limitation tables
# ---------------------------------------------------------------------------


def _edit_table(i: int, key: str, value: Any) -> Callable[[dict[str, Any]], None]:
    def edit(data: dict[str, Any]) -> None:
        data["tables"][i][key] = value
    return edit


def _edit_record(i: int, key: str, value: Any) -> Callable[[dict[str, Any]], None]:
    def edit(data: dict[str, Any]) -> None:
        data["limitations"][i][key] = value
    return edit


def _edit_top(key: str, value: Any) -> Callable[[dict[str, Any]], None]:
    def edit(data: dict[str, Any]) -> None:
        data[key] = value
    return edit


# (what is wrong, the edit, a phrase the error names)
_INVALID = [
    ("an unknown top-level key", _edit_top("extra", 1), "extra"),
    ("a row naming no record", _edit_table(0, "rows", ["10", "none", "ghost"]), "ghost"),
    ("a row listed twice", _edit_table(0, "rows", ["10", "10", "none"]), "twice"),
    ("a record a table does not list", _edit_table(1, "rows", ["pair"]), "does not list"),
    ("a table with no rows", _edit_table(0, "rows", []), "no rows"),
    ("a table id without a block", _edit_table(0, "table", "DOC.md"), "DOC.md"),
    ("an issue column off the table", _edit_table(0, "issue_column", 2), "issue_column"),
    ("a rule of the wrong width", _edit_table(0, "rule", "|---|"), "rule"),
    ("a header that is not a row", _edit_table(0, "header", "Limitation, Issue"), "header"),
    ("too few cells", _edit_record(1, "rows", {"DOC.md#limitations": []}), "cells"),
    ("an unescaped pipe in a cell", _edit_record(1, "rows", {"DOC.md#limitations": ["a | b"]}), "pipe"),
    (
        "cells for a table that does not exist",
        _edit_record(2, "rows", {"NOPE.md#limitations": ["x", "y"]}),
        "NOPE.md",
    ),
    ("an issue that is not a number", _edit_record(0, "issues", ["10"]), "issues"),
    ("an issue below one", _edit_record(0, "issues", [0]), "issues"),
    ("an issue twice", _edit_record(2, "issues", [21, 21]), "issues"),
    ("a record nothing carries", _edit_record(2, "rows", {}), "pair"),
    ("an id twice", _edit_record(1, "id", "10"), "twice"),
]


class TestLimitations:
    def test_each_table_renders_its_rows_in_its_own_order(self, tmp_path: Path) -> None:
        """A record two tables carry shows each its own cells, at each
        table's own position; no issue is a dash; two are joined."""
        root = _tree(tmp_path)
        blocks, errors = RL.limitation_blocks(root)
        assert errors == []
        assert _rendered(blocks) == {
            ("DOC.md", "limitations"): _DOC_BLOCK,
            ("sub/OTHER.md", "limitations"): _OTHER_BLOCK,
        }

    def test_one_more_record_changes_exactly_one_block(self, tmp_path: Path) -> None:
        root = _tree(tmp_path)
        before = _rendered(RL.limitation_blocks(root)[0])
        data = copy.deepcopy(_DATA)
        data["limitations"].append(
            {"id": "30", "issues": [30], "rows": {"sub/OTHER.md#limitations": ["Thirty", "new"]}}
        )
        data["tables"][1]["rows"].insert(1, "30")
        _write(root / "limitations.json", json.dumps(data, indent=2) + "\n")
        blocks, errors = RL.limitation_blocks(root)
        assert errors == []
        after = _rendered(blocks)
        assert after[("DOC.md", "limitations")] == before[("DOC.md", "limitations")]
        old = before[("sub/OTHER.md", "limitations")].splitlines()
        new = after[("sub/OTHER.md", "limitations")].splitlines()
        assert new == [*old[:3], f"| Thirty | {_LINK.format(n=30)} | new |", *old[3:]]

    @pytest.mark.parametrize(
        ("edit", "reason"),
        [(edit, reason) for _what, edit, reason in _INVALID],
        ids=[what for what, _edit, _reason in _INVALID],
    )
    def test_the_data_is_validated(
        self, edit: Callable[[dict[str, Any]], None], reason: str, tmp_path: Path
    ) -> None:
        data = copy.deepcopy(_DATA)
        edit(data)
        root = _tree(tmp_path, data)
        blocks, errors = RL.limitation_blocks(root)
        assert blocks == [] and errors, "the edit was accepted"
        assert any(reason in e for e in errors), errors

    def test_an_unreadable_data_file_is_one_error(self, tmp_path: Path) -> None:
        root = _tree(tmp_path)
        (root / "limitations.json").write_text("{ not json", encoding="utf-8")
        blocks, errors = RL.limitation_blocks(root)
        assert blocks == []
        assert len(errors) == 1 and "limitations.json" in errors[0]

    def test_a_table_whose_markers_are_missing_is_refused(self, tmp_path: Path) -> None:
        root = _tree(tmp_path)
        (root / "sub" / "OTHER.md").write_text("## Other\n", encoding="utf-8")
        _blocks, errors = RL.limitation_blocks(root)
        assert any("sub/OTHER.md" in e and "begin marker is missing" in e for e in errors), errors

    def test_a_table_whose_document_is_missing_is_refused(self, tmp_path: Path) -> None:
        root = _tree(tmp_path)
        (root / "sub" / "OTHER.md").rename(root / "sub" / "MOVED.md")
        _blocks, errors = RL.limitation_blocks(root)
        assert any("sub/OTHER.md" in e and "no such file" in e for e in errors), errors

    def test_the_shipped_data_names_only_tables_that_exist(self) -> None:
        """Every table the shipped file names is a block in its document,
        and every record is readable.  Whether a block is current is the
        release's question, not this one's."""
        blocks, errors = RL.limitation_blocks(ROOT)
        assert errors == []
        assert {b.path for b in blocks} == {
            "KNOWN_ISSUES.md", "vera/README.md", "spec/08-modules.md",
            "spec/09-standard-library.md", "spec/12-runtime.md", "SKILL.md",
            "LSP_SERVER.md",
        }


# ---------------------------------------------------------------------------
# --check and --write
# ---------------------------------------------------------------------------


class TestCheckAndWrite:
    def test_check_is_red_on_a_stale_tree_and_green_after_write(self, tmp_path: Path) -> None:
        root = _tree(tmp_path)
        stale = RL.stale_blocks(root, effects=EFFECTS)
        assert len(stale) == len(RL.plan(root, effects=EFFECTS)[0]), stale
        assert any(VSCODE in s for s in stale) and any("sub/OTHER.md" in s for s in stale)
        files, errors = RL.write(root, effects=EFFECTS)
        assert errors == [] and sorted(files) == sorted(_ALL_FILES)
        assert RL.stale_blocks(root, effects=EFFECTS) == []

    def test_one_stale_block_is_the_one_reported(self, tmp_path: Path) -> None:
        root = _tree(tmp_path)
        RL.write(root, effects=EFFECTS)
        doc = root / "DOC.md"
        doc.write_text(
            doc.read_text(encoding="utf-8").replace("Ten, at length.", "Ten, edited by hand."),
            encoding="utf-8",
        )
        (stale,) = RL.stale_blocks(root, effects=EFFECTS)
        assert "DOC.md" in stale and "`limitations`" in stale
        assert "Ten, edited by hand." in stale

    def test_a_second_write_changes_nothing(self, tmp_path: Path) -> None:
        root = _tree(tmp_path)
        RL.write(root, effects=EFFECTS)
        once = _snapshot(root)
        assert RL.write(root, effects=EFFECTS) == ([], [])
        assert _snapshot(root) == once
        for rel in _ALL_FILES:
            assert "render_lists:" in (root / rel).read_text(encoding="utf-8"), rel

    def test_only_the_blocks_change(self, tmp_path: Path) -> None:
        """Every line outside a block survives a write byte for byte."""
        root = _tree(tmp_path)
        blocks, errors = RL.plan(root, effects=EFFECTS)
        assert errors == [] and {b.path for b in blocks} == set(_ALL_FILES)
        RL.write(root, effects=EFFECTS)
        for rel, original in _ALL_FILES.items():
            spans = RL.read_blocks(original, rel)
            assert isinstance(spans, dict), spans
            expected = original
            here = sorted((b for b in blocks if b.path == rel), key=lambda b: -spans[b.name][0])
            for block in here:
                start, end = spans[block.name]
                assert original[start:end] == block.current
                expected = expected[:start] + block.new + expected[end:]
            assert (root / rel).read_text(encoding="utf-8") == expected

    def test_a_refused_block_writes_nothing(self, tmp_path: Path) -> None:
        """One error anywhere and no file is written, so a half-rendered
        tree never reaches a commit."""
        root = _tree(tmp_path)
        (root / VIM).write_text("no markers\n", encoding="utf-8")
        before = _snapshot(root)
        files, errors = RL.write(root, effects=EFFECTS)
        assert files == [] and errors
        assert _snapshot(root) == before

    def test_the_shipped_tree_is_readable(self) -> None:
        """Every target in the tree is found and rendered without an error,
        against the live registry."""
        blocks, errors = RL.plan(ROOT)
        assert errors == []
        data = RL.load_limitations(ROOT)
        assert not isinstance(data, list), data
        # The roster and the element size in the browser runtime are two
        # blocks; the command options, the heap's ceiling
        # and the named references one each; each grammar has the three
        # built-in lists, each document of the type rules shows two, and
        # three documents name the Unicode version.
        expected = (len(RL.EFFECT_TARGETS) + len(data.tables) + 2
                    + len(RL.GRAMMARS) * len(RL.BUILTIN_BLOCKS)
                    + len(RL.SIGNATURE_BLOCKS) + len(RL.RESERVED_TARGETS) + 3
                    + 2 * len(RL.TYPE_RULE_TARGETS) + len(RL.UNICODE_VERSION_TARGETS))
        assert len({(b.path, b.name) for b in blocks}) == len(blocks) == expected


# ---------------------------------------------------------------------------
# The host-import roster and the signature tables
# ---------------------------------------------------------------------------


class TestRegistryBlocks:
    def test_a_js_block_uses_line_comments(self) -> None:
        text = "a\n// render_lists:begin roster\nb\n// render_lists:end roster\nc\n"
        spans = RL.read_blocks(text, "x.mjs")
        assert isinstance(spans, dict)
        start, end = spans["roster"]
        assert text[start:end] == "b\n"

    def test_the_roster_renders_each_row(self, tmp_path: Path) -> None:
        root = _tree(tmp_path)
        rows = [("print", "io", ""), ("map_get", "map", "kv"), ("state_get", "state", "cell")]
        blocks, errors = RL.plan(root, host_rows=rows)
        assert errors == []
        roster = _rendered(blocks)[(RL.ROSTER, "host-imports")]
        assert re.findall(r'^  \[(.*)\],$', roster, re.MULTILINE) == [
            '"print", "io", ""', '"map_get", "map", "kv"', '"state_get", "state", "cell"']

    def test_one_more_row_changes_only_the_roster(self, tmp_path: Path) -> None:
        root = _tree(tmp_path)
        rows = [("print", "io", "")]
        before, _ = RL.plan(root, host_rows=rows)
        after, _ = RL.plan(root, host_rows=[*rows, ("gamma", "gamma", "")])
        moved = [b.name for b, c in zip(before, after) if b.new != c.new]
        assert moved == ["host-imports"]

    def test_the_element_size_renders_from_its_source_and_moves_alone(
            self, tmp_path: Path) -> None:
        """The browser runtime's `PAIR_BYTES` is the value it is given (the
        tree's own is `vera.heap_layout`'s), and a different value changes
        that block and no other."""
        root = _tree(tmp_path)
        before, errors = RL.plan(root, pair=8)
        assert errors == []
        assert "const PAIR_BYTES = 8;\n" in _rendered(before)[(RL.ROSTER, "element-sizes")]
        after, _ = RL.plan(root, pair=16)
        assert "const PAIR_BYTES = 16;\n" in _rendered(after)[(RL.ROSTER, "element-sizes")]
        moved = [b.name for b, c in zip(before, after) if b.new != c.new]
        assert moved == ["element-sizes"]

    def test_the_tree_element_size_is_heap_layouts(self) -> None:
        """The size the tree renders is the one `vera.heap_layout` holds."""
        from vera.heap_layout import PAIR_BYTES

        assert RL.pair_bytes() == PAIR_BYTES

    def test_the_named_references_render_from_their_table_and_move_alone(
            self, tmp_path: Path) -> None:
        """`html_parse`'s table is the one it is given: the records in the
        order of their names, where each starts and the last ends (three
        base-64 digits from "0"), and their count.  A different table changes
        that block and no other."""
        root = _tree(tmp_path)
        before, errors = RL.plan(root, references={"lt;": "<", "eacute;": "\xe9"})
        assert errors == []
        block = _rendered(before)[(RL.HTML_LIBRARY, "named-references")]
        assert '    "eacute;\xe9lt;<"\n' in block
        # 0, then 9 bytes ("eacute;" and two of UTF-8), then 13.
        assert '    "00000900="\n' in block
        assert "    2\n" in block
        after, _ = RL.plan(root, references={"lt;": "<"})
        moved = [b.name for b, c in zip(before, after) if b.new != c.new]
        assert moved == ["named-references"]

    def test_the_tree_named_references_are_the_standards(self) -> None:
        """The table the tree renders is `html.entities.html5`'s names that
        end in ";"; a name without one is read as text (spec 9.7.4)."""
        from html.entities import html5

        table = RL.named_references()
        assert table == {n: v for n, v in html5.items() if n.endswith(";")}
        assert table["amp;"] == "&" and "amp" in html5 and "amp" not in table

    def test_the_unicode_version_renders_from_its_source_and_moves_alone(
            self, tmp_path: Path) -> None:
        """The spec, SKILL.md and the licence notice name the version they
        are given (the tree's own is the one `scripts/unicode_tables.py`
        pins), and a different one changes the three lines and no other
        block."""
        root = _tree(tmp_path)
        before, errors = RL.plan(root, unicode="18.0.0")
        assert errors == []
        rendered = _rendered(before)
        assert {path: rendered[(path, "unicode-version")] for path in RL.UNICODE_VERSION_TARGETS} == {
            RL.SPEC: "The version is Unicode 18.0.0.\n",
            "SKILL.md": "The version is Unicode 18.0.0.\n",
            "THIRD_PARTY_LICENSES.md": "## Unicode Character Database 18.0.0\n"}
        after, _ = RL.plan(root, unicode="19.0.0")
        moved = [b.name for b, c in zip(before, after) if b.new != c.new]
        assert moved == ["unicode-version"] * 3

    def test_the_tree_unicode_version_is_the_tables(self) -> None:
        assert RL.unicode_version() == tables().VERSION

    def test_the_type_rules_render_from_their_source_and_move_alone(
            self, tmp_path: Path) -> None:
        """Each document shows the ability and the key lists it is given (the
        tree's own are `vera.abilities`'s, #1732), and a different list
        changes that block in each and no other."""
        root = _tree(tmp_path)
        rules = {"ability-types": "- `Eq`: `Int`.\n", "key-types": "- `Int`.\n"}
        before, errors = RL.plan(root, rules=rules)
        assert errors == []
        after, _ = RL.plan(root, rules={**rules, "key-types": "- `Nat`.\n"})
        for path in RL.TYPE_RULE_TARGETS:
            assert _rendered(before)[(path, "ability-types")] == rules["ability-types"]
            assert _rendered(after)[(path, "key-types")] == "- `Nat`.\n"
        moved = [(b.path, b.name) for b, c in zip(before, after) if b.new != c.new]
        assert moved == [(path, "key-types") for path in RL.TYPE_RULE_TARGETS]

    def test_the_tree_type_rules_name_every_type_the_module_lists(self) -> None:
        from vera.abilities import ABILITIES, KEY_TYPES

        rules = RL.type_rules()
        assert re.findall(r"`(\w+)`", rules["key-types"]) == list(KEY_TYPES)
        for line, (ability, rule) in zip(
                rules["ability-types"].splitlines(), ABILITIES.items(), strict=True):
            named = re.findall(r"`(\w+)`", line.split(";")[0])
            assert named == [ability, *rule.named]

    def test_a_row_gets_its_signature_and_keeps_its_words(self, tmp_path: Path) -> None:
        root = _tree(tmp_path)
        known = {None: {"abs": "Int -> Nat"}, "IO": {"print": "String -> Unit"},
                 "State": {"get": "Unit -> T"}, "Http": {"get": "String -> R"},
                 "Inference": {"complete": "String -> R"}}
        blocks, errors = RL.plan(root, known_signatures=known)
        assert errors == []
        rendered = _rendered(blocks)
        assert ("| `abs` | `Int -> Nat` | Its own words, `a \\| b`. |"
                in rendered[(RL.SPEC, "signatures-math")])
        assert ("| `Inference.complete` | `String -> R` |"
                in rendered[(RL.SPEC, "signatures-inference")])

    def test_a_row_naming_no_entry_is_refused(self, tmp_path: Path) -> None:
        root = _tree(tmp_path)
        known: dict[str | None, dict[str, str]] = {
            None: {}, "IO": {"print": "x"}, "State": {"get": "x"},
            "Http": {"get": "x"}, "Inference": {"complete": "x"}}
        _, errors = RL.plan(root, known_signatures=known)
        assert any("lists `abs`, which is no built-in" in e for e in errors), errors

    def test_the_signature_notation(self) -> None:
        assert RL.signature_text(["Map<K, V>", "K"], "Bool", ["K", "V"]) == (
            "forall<K, V> Map<K, V>, K -> Bool")
        assert RL.signature_text([], "Float64") == "() -> Float64"

    def test_no_rendered_signature_loses_a_constraint_or_an_effect(self) -> None:
        """A Signature cell writes a record's parameter and return types, and
        neither its effect nor its constraints: each built-in a table lists is
        pure, and its constraints are exactly the ones the table's section
        states in prose, `Eq` and `Hash` on a `Set`'s element and on a
        `Map`'s key.  A record carrying any other would lose it in its cell."""
        from vera.builtins import BUILTINS
        from vera.types import PureEffectRow

        stated = {"signatures-set": (("Eq", "T"), ("Hash", "T")),
                  "signatures-map": (("Eq", "K"), ("Hash", "K"))}
        read = RL._read(ROOT, RL.SPEC, set(RL.SIGNATURE_BLOCKS))
        assert not isinstance(read, str), read
        text, spans = read
        seen: dict[str, list[str]] = {}
        for block, kind in RL.SIGNATURE_BLOCKS.items():
            if kind is not None:
                continue
            start, end = spans[block]
            section = text[text.rfind("\n#", 0, start):start]
            constraints = stated.get(block, ())
            for ability, var in constraints:
                assert f"`{ability}`" in section and f"`{var}`" in section, (block, ability)
            rows = [line for line in text[start:end].splitlines() if line.startswith("|")]
            for line in rows[2:]:
                cells = RL._row_cells(line)
                named = RL._ROW_NAME.match(cells[0]) if cells else None
                assert named is not None, line
                signature = BUILTINS[named.group(1)].signature
                assert signature.effect == PureEffectRow(), named.group(1)
                assert signature.constraints == constraints, named.group(1)
                seen.setdefault(block, []).append(named.group(1))
        assert set(stated) <= set(seen), sorted(seen)
