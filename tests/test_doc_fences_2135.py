"""The documentation gate reads every fence and compiles a fragment (#2135).

The gate compiled a block only when it was a whole program, and guessed an
untagged fence's language from its first word, so most of the Vera in the
specification was never parsed.  The rules these tests hold:

- a fence's language is its tag and nothing else, and a gated document holds
  no fence without one;
- a fragment names the template it is compiled inside, and the result goes
  through every stage a whole block does;
- every fence of a document ends in exactly one of three places: compiled,
  stopped by a marker it states, or in a declared other language;
- the fragments still unread are counted, and the count only falls.
"""

from __future__ import annotations

import importlib.util
import re
from pathlib import Path
from typing import Any

import pytest

ROOT = Path(__file__).parent.parent
pytestmark = pytest.mark.matrix(
    decides=["scripts/doc_annotations.py", "scripts/check_doc_examples.py"])


def _load(name: str) -> Any:
    spec = importlib.util.spec_from_file_location(name, ROOT / "scripts" / f"{name}.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


GATE = _load("check_doc_examples")


def _gate(tmp_path: Path, text: str, name: str = "doc.md") -> Any:
    doc = tmp_path / name
    doc.write_text(text, encoding="utf-8")
    scratch = tmp_path / "scratch"
    scratch.mkdir()
    return GATE.gate_file(ROOT, doc, name, GATE.Workspace(ROOT, scratch))


def _findings(tmp_path: Path, text: str, name: str = "doc.md") -> Any:
    return GATE.collect([_gate(tmp_path, text, name)])


# The Inference example of spec section 9.7.3 as it stood at 4abdd1d0, after
# `md_parse` had come to return an `MdBlock`.
STALE_MATCH = """\
match @Result<String, String>.0 {
  Ok(@String) -> match md_parse(@String.0) {
    Ok(@MdBlock) -> @MdBlock.0,
    Err(@String) -> MdDocument([MdParagraph([MdText(@String.0)])])
  },
  Err(@String) -> MdDocument([MdParagraph([MdText(@String.0)])])
}"""

REPORT_TEMPLATE = """\
<!-- vera:template name="report"
private fn report(@Result<String, String> -> @MdBlock)
  requires(true)
  ensures(true)
  effects(pure)
{
$fence
}
-->
"""


def test_repro_the_stale_match_fails_under_a_template(tmp_path: Path) -> None:
    text = (REPORT_TEMPLATE + '\nprose\n\n<!-- vera:in template="report" -->\n'
            f"```vera\n{STALE_MATCH}\n```\n")
    found = _findings(tmp_path, text)
    assert found.problems == []
    assert len(found.failures) == 1
    assert "[check]" in found.failures[0] and "[E314]" in found.failures[0]


def test_repro_an_untagged_fence_opening_with_match_is_reported(tmp_path: Path) -> None:
    found = _findings(tmp_path, f"prose\n\n```\n{STALE_MATCH}\n```\n")
    assert len(found.problems) == 1
    assert "doc.md line 3" in found.problems[0] and "no language tag" in found.problems[0]


# ---------------------------------------------------------------------------
# What a fence's language is
# ---------------------------------------------------------------------------


def test_an_untagged_program_is_reported_and_never_guessed_at(tmp_path: Path) -> None:
    """The first word says nothing: an untagged fence that opens with a
    program keyword is reported, and no stage reads it as Vera."""
    text = "```\nprivate fn f(@Int -> @Int)\n```\n"
    report = _gate(tmp_path, text)
    assert report.results == ()
    (problem,) = GATE.collect([report]).problems
    assert "doc.md line 1" in problem and "no language tag" in problem


def test_a_misspelt_tag_is_reported(tmp_path: Path) -> None:
    (problem,) = _findings(tmp_path, "```vrea\nlet @Int = 1;\n```\n").problems
    assert "'vrea'" in problem and "doc.md line 1" in problem


def test_an_html_block_states_its_language_as_a_class(tmp_path: Path) -> None:
    text = (
        '<pre class="mono language-text">match</pre>\n'
        '<pre>match</pre>\n'
        '<pre class="language-vera">\n\nprivate <b>fn</b> f(\n</pre>\n'
    )
    found = _findings(tmp_path, text, "page.html")
    (untagged,) = found.problems
    assert "page.html line 2" in untagged and "no language tag" in untagged
    (failure,) = found.failures
    assert failure.startswith("page.html line 3 [parse]: line 5: [E005]")


def test_every_language_is_in_use_and_every_tag_is_a_language() -> None:
    """LANGUAGES is what the gated documents hold, no more and no less, so a
    tag nobody uses cannot stay there and admit a typo."""
    used = {
        block.lang.lower()
        for doc in GATE.expand_gates(ROOT)[0]
        for block in GATE.scan_document(ROOT / doc)[0]
    }
    assert used == GATE.LANGUAGES


def test_an_untagged_block_in_an_ungated_document_is_an_error(tmp_path: Path) -> None:
    """The coverage rule asks whether a document has a Vera block, so a block
    that states no language would hide one."""
    (tmp_path / "gated.md").write_text("```vera\nx\n```\n", encoding="utf-8")
    (tmp_path / "guide.md").write_text(
        "text\n\n```\npublic fn f(@Int -> @Int)\n```\n", encoding="utf-8")
    (error,) = GATE.check_coverage(tmp_path, ["gated.md"], {}, ["gated.md", "guide.md"])
    assert error.startswith("guide.md line 3: a code block with no language tag")


# ---------------------------------------------------------------------------
# A fragment gets every stage, at its own lines
# ---------------------------------------------------------------------------


INT_TEMPLATE = """\
<!-- vera:template name="int"
public fn example(@Unit -> @Int)
  requires(true)
  ensures(@Int.result > 0)
  effects(pure)
{
$fence
}
-->
"""
_RUN_TWO = '<!-- vera:run fn="example" stdout="2" -->\n'
_IN_INT = '<!-- vera:in template="int" -->\n'


def test_a_fragment_that_only_verify_refuses_fails_there(tmp_path: Path) -> None:
    text = INT_TEMPLATE + _IN_INT + _RUN_TWO + "```vera\n0\n```\n"
    (failure,) = _findings(tmp_path, text).failures
    assert "[verify]" in failure and "[E500]" in failure


def test_a_fragment_runs_and_its_output_is_held(tmp_path: Path) -> None:
    text = INT_TEMPLATE + _IN_INT + _RUN_TWO + "```vera\n1 + 1\n```\n"
    (tmp_path / "right").mkdir()
    report = _gate(tmp_path / "right", text)
    assert GATE.collect([report]) == GATE.Findings([], [], [])
    assert GATE.tally([report]) == (1, 0, 0, 0)
    assert [error for _run, error in report.results[0].run_errors] == [None]
    (tmp_path / "wrong").mkdir()
    (failure,) = _findings(tmp_path / "wrong", text.replace("1 + 1", "1 + 2")).failures
    assert "[run" in failure and "'3\\n'" in failure


def test_an_exporting_template_needs_a_run_decision(tmp_path: Path) -> None:
    text = INT_TEMPLATE + _IN_INT + "```vera\n2\n```\n"
    (failure,) = _findings(tmp_path, text).failures
    assert "[run]" in failure and "names no invocation" in failure


def test_a_diagnostic_points_at_the_fences_own_line(tmp_path: Path) -> None:
    """The third line of the fragment is line 18 of the document, at the
    check stage and at the parse stage."""
    for name, bad, stage, code in (
        ("check", "@Bool.0", "check", "E130"), ("parse", "let", "parse", "E005"),
    ):
        fragment = f"let @Int = 1;\nlet @Int = 2;\n{bad} + @Int.0 + @Int.1"
        text = INT_TEMPLATE + "\nprose\n\n" + _IN_INT + _RUN_TWO + f"```vera\n{fragment}\n```\n"
        assert text.split("\n")[17].startswith(bad)
        (tmp_path / name).mkdir()
        (failure,) = _findings(tmp_path / name, text).failures
        assert failure.startswith(f"doc.md line 15 [{stage}]: line 18: [{code}]"), failure


def test_a_diagnostic_on_the_templates_text_points_at_the_fence(tmp_path: Path) -> None:
    """The postcondition is on line 4 of the document, in the template; what
    the reader is shown is the fence that broke it."""
    text = INT_TEMPLATE + "\nprose\n\n" + _IN_INT + _RUN_TWO + "```vera\n0\n```\n"
    (failure,) = _findings(tmp_path, text).failures
    assert failure.startswith(
        "doc.md line 15 [verify]: line 15, around the fence in its template 'int': [E500]")


def test_a_whole_blocks_diagnostic_is_a_document_line_too(tmp_path: Path) -> None:
    text = "one\n\n- item\n\n  ```vera\n  private fn f(@Int -> @Int)\n  oops\n  ```\n"
    (failure,) = _findings(tmp_path, text).failures
    assert failure.startswith("doc.md line 5 [parse]: line 7: ")


def test_a_fence_with_no_code_is_not_compiled_around(tmp_path: Path) -> None:
    text = INT_TEMPLATE.replace("$fence", "$fence\n  2") + _IN_INT + "```vera\n-- only a comment\n```\n"
    (problem,) = _findings(tmp_path, text).problems
    assert "holds no code" in problem


def test_one_template_serves_every_fence_that_names_it(tmp_path: Path) -> None:
    """Written once, after or before the fences that use it, and each fence
    is put in it alone."""
    use = _IN_INT + '<!-- vera:run fn="example" stdout="{0}" -->\n```vera\n{0}\n```\n\n'
    report = _gate(tmp_path, use.format(4) + INT_TEMPLATE + "\n" + use.format(5))
    assert GATE.collect([report]) == GATE.Findings([], [], [])
    assert GATE.tally([report]) == (2, 0, 0, 0)


@pytest.mark.parametrize("text, said", [
    (INT_TEMPLATE, "no block uses the vera:template 'int'"),
    (INT_TEMPLATE + INT_TEMPLATE + _IN_INT + "```vera\n1\n```\n", "a second vera:template named 'int'"),
    (INT_TEMPLATE.replace("\n-->", "") + "```vera\n1\n```\n", "is not closed"),
    (INT_TEMPLATE.replace("{\n$", "{ -->\n$"), "'-->' ends the vera:template comment"),
    ('<!-- vera:template name="int" -->\n', "malformed vera:template marker"),
    (INT_TEMPLATE.replace('"int"', '"Int One"'), "is not a template name"),
    (INT_TEMPLATE + _IN_INT + _IN_INT + "```vera\n1\n```\n", "a second vera:in marker"),
    (INT_TEMPLATE + _IN_INT + "\nprose\n", "dangling vera marker"),
], ids=["unused", "duplicate", "unclosed", "closed-early", "one-line", "bad-name",
        "two-uses", "dangling"])
def test_repro_a_template_written_wrong_is_a_problem(
    text: str, said: str, tmp_path: Path,
) -> None:
    assert any(said in p for p in _findings(tmp_path, text).problems)


def test_the_hole_is_no_vera_token() -> None:
    """No Vera program holds the hole as code: the parser refuses a program
    with it wherever a token can stand."""
    program = (ROOT / "examples" / "absolute_value.vera").read_text(encoding="utf-8")
    from vera.lexical import blank_comments

    code, hole = blank_comments(program), _load("doc_annotations").HOLE
    spots = [m.start() for m in re.finditer(r"(?<=\s)\S", code)][:40]
    assert len(spots) == 40
    assert GATE.parse_error(code) is None
    for at in spots:
        assert GATE.parse_error(f"{code[:at]}{hole} {code[at:]}") is not None


# ---------------------------------------------------------------------------
# One reader of fences
# ---------------------------------------------------------------------------


# A script that decides for itself where a fence starts or ends compares a
# line with the fence characters, or has a pattern of them.
_OWN_READER = re.compile(r"""startswith\(\s*[rf]*['"](?:```|~~~)|[`~]\{3,|\((?:```|~~~)\|""")


def test_one_module_reads_fences() -> None:
    readers = {
        path.name for path in (ROOT / "scripts").glob("*.py")
        if _OWN_READER.search(path.read_text(encoding="utf-8"))
    }
    assert readers == {"doc_annotations.py"}


# A four-backtick fence that quotes a three-backtick one: a reader that
# toggles on any run of three comes out of step on it.
_NESTED = "````{0}\nfn abs(\n```\nfn max(\n````\n## fn min(\n"


def test_the_gate_scripts_agree_on_a_nested_fence() -> None:
    shadowing = _load("check_doc_builtin_shadowing")
    names = shadowing.reject_names()
    assert shadowing.find_shadowing_defs(_NESTED.format("vera"), names) == [
        (2, "abs"), (4, "max")]
    assert shadowing.find_shadowing_defs(_NESTED.format("text"), names) == []
    grammar = _load("check_grammar_alignment")
    assert grammar.ebnf_fence_lines(_NESTED.format("ebnf")) == ["fn abs(", "```", "fn max("]
    limits = _load("check_limitations_sync")
    assert limits._section_body_lines(
        "## A\n" + _NESTED.format("text"), lambda line: line == "## A") == []
    site = _load("build_site")
    linked = "````text\n[a](b.md)\n```\n[a](b.md)\n````\n[a](b.md)\n"
    assert site._abs_links(linked).count("](b.md)") == 2


def test_the_site_carries_no_template_and_leaves_a_fence_alone() -> None:
    quoted = '````text\n<!-- vera:in template="int" -->\n````\n'
    text = "before\n" + INT_TEMPLATE + _IN_INT + "```vera\n1\n```\n" + quoted + "after\n"
    assert _load("doc_annotations").strip_annotations(text) == (
        "before\n```vera\n1\n```\n" + quoted + "after\n")


# ---------------------------------------------------------------------------
# What is still unread
# ---------------------------------------------------------------------------


# The count when #2135's first pull request merged.  Lower UNREAD_CEILING as
# fragments gain templates; these numbers stay, and it may never pass them.
_FIRST_CEILING = {"FRAGMENT": 218, "FUTURE": 1, "ILLUSTRATIVE": 5}


def test_the_unread_ceiling_only_falls() -> None:
    assert set(GATE.UNREAD_CEILING) <= set(_FIRST_CEILING)
    for category, held in GATE.UNREAD_CEILING.items():
        assert held <= _FIRST_CEILING[category], category


def test_the_documents_are_at_the_unread_ceiling() -> None:
    blocks = [
        block for doc in GATE.expand_gates(ROOT)[0]
        for block in GATE.scan_document(ROOT / doc)[0]
    ]
    assert GATE.ceiling_errors(GATE.unread(blocks), GATE.UNREAD_CEILING) == []


def test_a_count_off_the_ceiling_fails_either_way() -> None:
    from collections import Counter

    held = {"FRAGMENT": 2}
    assert GATE.ceiling_errors(Counter({"FRAGMENT": 2}), held) == []
    (over,) = GATE.ceiling_errors(Counter({"FRAGMENT": 3}), held)
    assert "names a template" in over
    (under,) = GATE.ceiling_errors(Counter({"FRAGMENT": 1}), held)
    assert "lower it to 1" in under
    (new,) = GATE.ceiling_errors(Counter({"FRAGMENT": 2, "ILLUSTRATIVE": 1}), held)
    assert "ILLUSTRATIVE" in new


def test_the_whole_run_holds_the_ceiling(monkeypatch: pytest.MonkeyPatch) -> None:
    from collections import Counter

    seen: list[str] = []
    monkeypatch.setattr(GATE, "run_gate", lambda root, docs: [
        GATE.DocReport("a.md", 0, (), (), 0, Counter({"FRAGMENT": 10_000}))])
    monkeypatch.setattr(
        GATE, "report",
        lambda reports, found, coverage, **kw: seen.extend(coverage) or 1)
    assert GATE.main([]) == 1
    assert any("10000 blocks marked vera:skip-parse FRAGMENT" in e for e in seen)


# ---------------------------------------------------------------------------
# The class: tag x first word x marker x stage outcome
# ---------------------------------------------------------------------------

STAGES = ("parse", "check", "verify", "run")

FIRST_WORDS = {
    "keyword": "private fn f(@Int -> @Int)",
    "let": "let @Int = 1;",
    "match": "match @Option<Int>.0 {",
    "clause": "requires(true)",
    "expression": "@Int.0 + 1",
    "prose": "plain words",
}


def _template(hole: str) -> str:
    return f'<!-- vera:template name="t"\nabove\n{hole}\nbelow\n-->\n'


_IN = '<!-- vera:in template="t" -->\n'
_RUN = '<!-- vera:run fn="main" stdout="1" -->\n'
_NO_RUN = '<!-- vera:no-run category="network" reason="r" -->\n'


def _skip(stage: str) -> str:
    return f'<!-- vera:skip-{stage} category="INCOMPLETE" code="E999" reason="r" -->\n'


class Marker:
    """The markers of a cell.  ``skip`` is the stage they mark, ``wraps``
    whether a usable template takes the fence, ``broken`` whether the fence
    names a template it cannot have, ``malformed`` whether a marker says
    nothing the gate can attach, ``runs`` whether an invocation is named."""

    def __init__(
        self, text: str, *, skip: str | None = None, wraps: bool = False,
        broken: bool = False, malformed: bool = False, runs: bool = False,
    ) -> None:
        self.text, self.skip, self.wraps = text, skip, wraps
        self.broken, self.malformed, self.runs = broken, malformed, runs


MARKERS = {
    "none": Marker(""),
    **{f"skip-{s}": Marker(_skip(s), skip=s) for s in STAGES[:3]},
    "run": Marker(_RUN, runs=True),
    "no-run": Marker(_NO_RUN),
    "template": Marker(_template("$fence") + _IN, wraps=True),
    "template-indented": Marker(_template("    $fence") + _IN, wraps=True),
    "template-run": Marker(_template("$fence") + _IN + _RUN, wraps=True, runs=True),
    **{f"template-skip-{s}": Marker(_template("$fence") + _IN + _skip(s), wraps=True, skip=s)
       for s in STAGES[:3]},
    "in-unnamed": Marker("<!-- vera:in -->\n", malformed=True),
    "template-unnamed": Marker(
        _template("$fence").replace(' name="t"', "") + _IN, broken=True),
    "template-missing": Marker(_IN, broken=True),
    "two-holes": Marker(_template("$fence\n$fence") + _IN, broken=True),
    "no-hole": Marker(_template("nothing") + _IN, broken=True),
    "hole-beside-code": Marker(_template("a $fence") + _IN, broken=True),
    "hole-in-comment": Marker(_template("{-\n$fence\n-}") + _IN, broken=True),
    "hole-in-string": Marker(_template('"\n$fence\n"') + _IN, broken=True),
}

OUTCOMES = ("pass", *STAGES)
_VERA_TAGS = ("vera", "Vera")
_OTHER_TAGS = tuple(sorted(GATE.LANGUAGES - {"vera"}))
_UNSTATED_TAGS = ("", "vrea", "python")

# A stage outcome is a dimension of a Vera fence alone: no stage reads any
# other, so those cells carry one outcome and assert that none ran.
CELLS = [
    pytest.param(tag, word, marker, outcome, id=f"{tag or 'untagged'}-{word}-{marker}-{outcome}")
    for tag in (*_VERA_TAGS, *_OTHER_TAGS, *_UNSTATED_TAGS)
    for word in FIRST_WORDS
    for marker in MARKERS
    for outcome in (OUTCOMES if tag in _VERA_TAGS else ("pass",))
]


def _expected(tag: str, marker: Marker, outcome: str) -> tuple[str, bool, tuple[str, ...]]:
    """Where the fence ends, whether the gate is red, and the stages that
    read it, stated from the rules."""
    if tag in _UNSTATED_TAGS:
        return "reported", True, ()
    if tag in _OTHER_TAGS:
        unmarked = marker.text == "" or marker.malformed
        return ("other" if unmarked else "reported"), marker.text != "", ()
    if marker.broken:
        return "reported", True, ()
    read: list[str] = []
    for stage in STAGES[:3]:
        read.append(stage)
        if stage == marker.skip:
            place = "stopped" if outcome == stage else "reported"
            return place, outcome != stage, tuple(read)
        if outcome == stage:
            return "reported", True, tuple(read)
    if marker.runs:
        read.append("run")
    failed_run = marker.runs and outcome == "run"
    return "compiled", failed_run or marker.malformed, tuple(read)


@pytest.fixture(scope="module")
def workspace(tmp_path_factory: pytest.TempPathFactory) -> Any:
    return GATE.Workspace(ROOT, tmp_path_factory.mktemp("scratch"))


@pytest.mark.parametrize("tag, word, marker, outcome", CELLS)
def test_every_fence_ends_in_one_place(
    tag: str, word: str, marker: str, outcome: str,
    workspace: Any, tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The stages are stubbed to the cell's outcome and record what they are
    handed, so the cell holds the gate's decisions: which fences reach which
    stages, holding what text, and where each ends."""
    read: list[tuple[str, str]] = []

    def stage(name: str, text: str) -> Any:
        read.append((name, text.rstrip("\n")))
        return GATE.StageFailure("refused", ("E999",), 1) if name == outcome else None

    monkeypatch.setattr(GATE, "parse_error", lambda text: stage("parse", text))
    for name in ("check", "verify"):
        monkeypatch.setattr(
            GATE, f"{name}_error",
            lambda path, name=name: stage(name, path.read_text(encoding="utf-8")))
    monkeypatch.setattr(
        GATE, "run_error", lambda root, path, run, cwd:
            stage("run", path.read_text(encoding="utf-8")) and "refused")
    monkeypatch.setattr(GATE, "_run_decision", lambda doc, block, problems: None)

    case, content = MARKERS[marker], FIRST_WORDS[word]
    place, red, stages = _expected(tag, case, outcome)
    doc = tmp_path / "doc.md"
    doc.write_text(f"{case.text}```{tag}\n{content}\n```\n", encoding="utf-8")
    report = GATE.gate_file(ROOT, doc, "doc.md", workspace)

    found = GATE.collect([report])
    assert any(found) == red, found
    places = dict(zip(("compiled", "stopped", "other", "reported"),
                      GATE.tally([report]), strict=True))
    assert places == {p: int(p == place) for p in places}, found
    text = f"above\n{content}\nbelow" if case.wraps else content
    assert read == [(name, text) for name in stages]
