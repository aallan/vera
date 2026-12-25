"""`<` and `>` are operators in Vera before they are brackets.

`->`, `>=`, `==>`, `|>`, and every comparison hold one of the two characters
with no partner.  An editor that declares them a bracket pair marks the `>` of
a signature's arrow as unmatched, jumps from it to an unrelated `<`, and types
a `>` after the `<` of a comparison.
"""

from __future__ import annotations

import json
import re
from pathlib import Path

_EDITORS = Path(__file__).parent.parent / "editors"
_VSCODE = _EDITORS / "vscode" / "language-configuration.json"
_VIM = _EDITORS / "vim-veralang" / "ftplugin" / "veralang.vim"


def test_vscode_declares_no_angle_bracket_pair() -> None:
    config = json.loads(_VSCODE.read_text(encoding="utf-8"))
    brackets = [tuple(pair) for pair in config["brackets"]]
    assert brackets == [("{", "}"), ("[", "]"), ("(", ")")]


def test_vscode_does_not_close_an_angle_bracket_as_it_is_typed() -> None:
    config = json.loads(_VSCODE.read_text(encoding="utf-8"))
    opens = [pair["open"] for pair in config["autoClosingPairs"]]
    assert "(" in opens  # the key is still the one VS Code reads
    assert "<" not in opens


def test_vim_does_not_match_angle_brackets() -> None:
    commands = [line for line in _VIM.read_text(encoding="utf-8").splitlines()
                if not line.startswith('"')]
    assert any(line.startswith("setlocal commentstring") for line in commands)
    assert not [line for line in commands if re.search(r"matchpairs|\bmps\b", line)]
