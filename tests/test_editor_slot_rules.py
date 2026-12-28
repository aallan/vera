"""The editors' slot rules match what Vera's lexer reads as a slot.

The VS Code grammar, the TextMate bundle, and the Vim syntax file each restate
the parser's ``@Type.n`` and bare ``@Type`` as a regular expression.  Here each
of the three is run over the corpus beside the compiler's own lexer.
"""

from __future__ import annotations

import json
import plistlib
import re
from functools import lru_cache
from pathlib import Path

import pytest

from tests.corpus_helpers import parseable
from tests.kept import kept
from vera.parser import _get_parser, read_source

_ROOT = Path(__file__).parent.parent
_VSCODE = _ROOT / "editors/vscode/syntaxes/vera.tmLanguage.json"
_TEXTMATE = _ROOT / "editors/textmate/Vera.tmbundle/Syntaxes/Vera.tmLanguage"
_VIM = _ROOT / "editors/vim-veralang/syntax/veralang.vim"

_SLOT = "variable.other.slot.vera"
_BINDING = "variable.other.slot-binding.vera"

#: How deep `\g<1>` is written out, as `re` has no recursion.
_DEPTH = 5

#: Every token the parser accepts after a bare ``@Type`` (vera/grammar.lark:
#: a signature or a match arm, a list of parameters, a parenthesis, a `let` or
#: a handler's state, a tuple destructure, a refinement type).
_FOLLOWERS = ("->", ",", ")", "=", ">", "|")

#: What can stand between the type and that token, the end of the line included.
_GAPS = ("", " ", "\n    ", " /* why */ ", " -- why\n")


def _unrolled(pattern: str) -> re.Pattern[str]:
    """*pattern* with its recursive group 1 written out `_DEPTH` deep."""
    call = r"\g<1>"
    if call not in pattern:
        return re.compile(pattern)
    start = pattern.index("(<")
    depth, end = 0, start
    while True:
        if pattern[end] == "\\":
            end += 2
            continue
        if pattern[end] == "[":
            end = pattern.index("]", end + 2)
        depth += {"(": 1, ")": -1}.get(pattern[end], 0)
        end += 1
        if depth == 0:
            break
    group = pattern[start:end]
    body = group
    for _ in range(_DEPTH):
        body = body.replace(call, group)
    return re.compile(pattern[:start] + body.replace(call, "(?!)") + pattern[end:])


def _from_vim(name: str) -> re.Pattern[str]:
    """A `syntax match` rule of the Vim file, in Python's spelling."""
    text = _VIM.read_text(encoding="utf-8")
    built = re.search(
        r"^let s:angles = '([^']*)'\nfor s:level in range\((\d+)\)\n"
        r"\tlet s:angles = '([^']*)' \. s:angles \. '([^']*)'\nendfor$", text, re.MULTILINE)
    assert built is not None
    angles = built.group(1)
    for _ in range(int(built.group(2))):
        angles = built.group(3) + angles + built.group(4)
    rule = re.search(rf"^execute 'syntax match {name} ' \.\n((?:\s*\\.*\n)+)", text, re.MULTILINE)
    assert rule is not None, name
    parts = re.findall(r"'([^']*)'|(s:angles)", rule.group(1))
    pattern = "".join(angles if ref else literal for literal, ref in parts)
    not_ahead = r"\@!"
    if pattern.endswith(not_ahead):
        start = pattern.rindex(r"\%(")
        pattern = pattern[:start] + "(?!" + pattern[start + 3:-len(not_ahead)]
    pattern = pattern.replace(r">\@!", "(?!>)")
    for vim, python in ((r"\%(", "(?:"), (r"\)", ")"), (r"\|", "|"), (r"\+", "+"),
                        (r"\=", "?")):
        pattern = pattern.replace(vim, python)
    return re.compile(pattern)


def _textmate_rules(grammar: dict[str, object]) -> dict[str, str]:
    patterns = grammar["patterns"]
    assert isinstance(patterns, list)
    return {rule["name"]: rule["match"] for rule in patterns
            if rule.get("name") in (_SLOT, _BINDING)}


@kept
def _rules(editor: str) -> tuple[re.Pattern[str], re.Pattern[str]]:
    """An editor's rule for a slot reference and its rule for a binding."""
    if editor == "vim":
        return _from_vim("veraSlotRef"), _from_vim("veraSlotBinding")
    if editor == "vscode":
        rules = _textmate_rules(json.loads(_VSCODE.read_text(encoding="utf-8")))
    else:
        rules = _textmate_rules(plistlib.loads(_TEXTMATE.read_bytes()))
    return _unrolled(rules[_SLOT]), _unrolled(rules[_BINDING])


def _slots(source: str) -> list[tuple[int, int, bool, str]]:
    """Each ``@Type`` the lexer reads on one line: where it starts and ends,
    whether it is a reference (``.n`` or ``.result``), and the next token."""
    tokens = list(_get_parser().lex(source))
    found = []
    for at, token in enumerate(tokens):
        if token != "@" or not re.match(r"[A-Z]", str(tokens[at + 1])):
            continue
        last = at + 1
        if tokens[last + 1] == "<":
            depth = 0
            while True:
                last += 1
                depth += {"<": 1, ">": -1}.get(str(tokens[last]), 0)
                if depth == 0:
                    break
        is_ref = tokens[last + 1] == "."
        if is_ref:
            last += 2
        start, end = token.start_pos, tokens[last].end_pos
        assert start is not None and end is not None
        if "\n" not in source[start:end]:
            found.append((start, end, is_ref, str(tokens[last + 1])))
    return found


@lru_cache(maxsize=None)
def _corpus() -> tuple[tuple[str, str, tuple[tuple[int, int, bool, str], ...]], ...]:
    paths = parseable(sorted([*(_ROOT / "examples").glob("*.vera"),
                              *(_ROOT / "tests/conformance").glob("*.vera")]))
    sources = [(path.name, read_source(path)) for path in paths]
    return tuple((name, source, tuple(_slots(source))) for name, source in sources)


@pytest.mark.parametrize("editor", ["vscode", "textmate", "vim"])
def test_every_corpus_slot_is_matched_whole(editor: str) -> None:
    reference, binding = _rules(editor)
    missed = []
    for name, source, slots in _corpus():
        for start, end, is_ref, _ in slots:
            match = (reference if is_ref else binding).match(source, start)
            if match is None or match.end() != end:
                missed.append((name, source[start:end], match and match.group()))
    assert not missed, (len(missed), missed[:10])


def test_the_corpus_reaches_every_follower_and_nested_arguments() -> None:
    """The sweep is over something: both kinds of slot, each token that can
    follow a binding, and arguments that nest less deep than the unrolling."""
    slots = [(source[start:end], is_ref, follower)
             for _, source, found in _corpus() for start, end, is_ref, follower in found]
    assert sum(is_ref for _, is_ref, _ in slots) > 1000
    assert {follower for _, is_ref, follower in slots if not is_ref} == set(_FOLLOWERS)
    nesting = max(max(text[:i].count("<") - text[:i].replace("->", "").count(">")
                      for i in range(len(text) + 1)) for text, _, _ in slots)
    assert 2 <= nesting < _DEPTH


@pytest.mark.parametrize("editor", ["vscode", "textmate", "vim"])
@pytest.mark.parametrize("follower", _FOLLOWERS)
@pytest.mark.parametrize("slot", ["@Int", "@Array<Int>", "@Map<String, Int>",
                                  "@Array<Option<Int>>", "@Map<Int, Array<Option<Int>>>",
                                  "@Result<Array<Array<Option<String>>>, String>"])
def test_a_binding_is_matched_before_every_follower(
        editor: str, follower: str, slot: str) -> None:
    _, binding = _rules(editor)
    for gap in _GAPS:
        match = binding.match(slot + gap + follower)
        assert match is not None and match.group() == slot


@pytest.mark.parametrize("editor", ["vscode", "textmate", "vim"])
@pytest.mark.parametrize("slot", ["@Option<fn(Int -> Int) effects(pure)>",
                                  "@Array<Option<fn(Array<Int> -> Int) effects(pure)>>"])
def test_an_arrow_inside_type_arguments_closes_nothing(editor: str, slot: str) -> None:
    reference, binding = _rules(editor)
    for suffix in (".0", ".result"):
        match = reference.match(slot + suffix)
        assert match is not None and match.group() == slot + suffix
    match = binding.match(slot + ")")
    assert match is not None and match.group() == slot


@pytest.mark.parametrize("editor", ["vscode", "textmate", "vim"])
@pytest.mark.parametrize("text", ["@Array<Int.0", "@Array<Option<Int>.0", "@int.0", "@Int.x"])
def test_what_is_no_slot_is_not_matched(editor: str, text: str) -> None:
    reference, binding = _rules(editor)
    assert reference.match(text) is None
    assert binding.match(text) is None


def test_vscode_and_textmate_state_one_rule() -> None:
    vscode = _textmate_rules(json.loads(_VSCODE.read_text(encoding="utf-8")))
    textmate = _textmate_rules(plistlib.loads(_TEXTMATE.read_bytes()))
    assert set(vscode) == {_SLOT, _BINDING}
    assert vscode == textmate


def test_vscode_selects_a_corpus_slot_as_one_word() -> None:
    """A double-click on a slot reference selects all of it."""
    config = _ROOT / "editors/vscode/language-configuration.json"
    word = re.compile(json.loads(config.read_text(encoding="utf-8"))["wordPattern"])
    references = {source[start:end] for _, source, slots in _corpus()
                  for start, end, is_ref, _ in slots if is_ref}
    assert any(text.count("<") > 1 for text in references)
    for text in sorted(references):
        match = word.match(text)
        assert match is not None and match.group() == text
