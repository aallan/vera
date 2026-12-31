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
- a template passes every stage around the sample it states, so a failure
  inside it is the fragment's;
- the fragments still unread are counted, and the count is held.

The forms a block may take are tests/test_doc_block_forms_2135.py's.
"""

from __future__ import annotations

import ast
import importlib.util
import json
import re
from collections import Counter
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
<!-- vera:template name="report" sample="MdDocument([])"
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
        '<pre class="language-text">match</pre>\n'
        '<pre>match</pre>\n'
        '<pre class="language-vera">\n\nprivate <span class="kw">fn</span> f(\n</pre>\n'
    )
    found = _findings(tmp_path, text, "page.html")
    (untagged,) = found.problems
    assert "page.html line 2" in untagged and 'write <pre class="language-NAME">' in untagged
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
<!-- vera:template name="int" sample="1"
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
    ('<!-- vera:template name="int" sample="1" -->\n', "malformed vera:template marker"),
    (INT_TEMPLATE.replace('"int"', '"Int One"'), "is not a template name"),
    (INT_TEMPLATE.replace(' sample="1"', ""), "missing 'sample'"),
    (INT_TEMPLATE.replace('"1"', '"-- 1"'), "a sample with no code"),
    (INT_TEMPLATE + _IN_INT + _IN_INT + "```vera\n1\n```\n", "a second vera:in marker"),
    (INT_TEMPLATE + _IN_INT + "\nprose\n", "dangling vera marker"),
], ids=["unused", "duplicate", "unclosed", "closed-early", "one-line", "bad-name",
        "no-sample", "empty-sample",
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


# What a hand-written reader of fences does with the fence characters: compares
# a line with them, or searches for them.  An assertion that compares a result
# with them reads nothing.
_FENCE_TEXT = re.compile(r"```|~~~|[`~]\{3|<pre\b", re.IGNORECASE)
_SEARCHES = frozenset({
    "startswith", "endswith", "find", "index", "split", "rsplit", "partition",
    "rpartition", "compile", "match", "search", "fullmatch", "findall",
    "finditer", "removeprefix", "removesuffix",
})


def _reads_fences(source: str) -> list[int]:
    """The lines of *source* where code looks for fence characters."""
    found: list[int] = []

    def strings(node: ast.AST) -> bool:
        return any(isinstance(n, ast.Constant) and isinstance(n.value, str)
                   and _FENCE_TEXT.search(n.value) for n in ast.walk(node))

    def visit(node: ast.AST) -> None:
        if isinstance(node, ast.Assert):
            return
        if (
            isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)
            and node.func.attr in _SEARCHES and any(map(strings, node.args))
        ) or (isinstance(node, ast.Compare) and strings(node)):
            found.append(node.lineno)
        for child in ast.iter_child_nodes(node):
            visit(child)

    visit(ast.parse(source))
    return found


def test_one_module_reads_fences() -> None:
    """In scripts/ and in tests/: a second reader would decide for itself
    which fence is Vera, and the two could disagree."""
    readers = {
        path.relative_to(ROOT).as_posix()
        for top in ("scripts", "tests") for path in (ROOT / top).rglob("*.py")
        if _reads_fences(path.read_text(encoding="utf-8"))
    }
    # This file holds the pattern the search above uses.  The reader itself
    # asks its parsers, so it looks for no fence either: its one pattern is the
    # form that a <pre> the parser found is held to.
    assert readers == {"tests/test_doc_fences_2135.py", "scripts/doc_annotations.py"}
    source = (ROOT / "scripts" / "doc_annotations.py").read_text(encoding="utf-8")
    (forms,) = [node for node in ast.parse(source).body if isinstance(node, ast.Assign)
                and ast.unparse(node.targets[0]) == "_FORMS"]
    (line,) = _reads_fences(source)
    assert forms.end_lineno is not None and forms.lineno <= line <= forms.end_lineno
    # The form is matched from the "<" the parser gave, and never searched for.
    assert source.count("_FORMS[") == 1 and "form.match(source)" in source


@pytest.mark.parametrize("line", [
    'inside = line.lstrip().startswith("```")',
    'if line.strip() == "```text": pass',
    'blocks = re.findall(r"```json(.*?)```", text)',
    'FENCE = re.compile(r"^(`{3,}|~{3,})")',
    'match = re.search(r"<pre[^>]*>(.*?)</pre>", text)',
])
def test_a_reader_of_its_own_is_seen(line: str) -> None:
    assert _reads_fences(line) == [1]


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


# The count when #2135's first pull request merged.  UNREAD_CEILING is lowered
# as fragments gain templates; these numbers stay.  Raising it again, up to
# one of them, is a line of the diff that a reviewer sees and no test refuses.
_FIRST_CEILING = {"FRAGMENT": 218, "FUTURE": 1, "ILLUSTRATIVE": 5}


def test_the_unread_ceiling_never_exceeds_its_first_value() -> None:
    assert set(GATE.UNREAD_CEILING) <= set(_FIRST_CEILING)
    for category, held in GATE.UNREAD_CEILING.items():
        assert held <= _FIRST_CEILING[category], category


def test_the_unread_ceiling_is_the_count_the_gate_measures() -> None:
    blocks = [
        block for doc in GATE.expand_gates(ROOT)[0]
        for block in GATE.scan_document(ROOT / doc)[0]
    ]
    assert GATE.ceiling_errors(GATE.unread(blocks), GATE.UNREAD_CEILING) == []


def test_a_count_off_the_ceiling_fails_either_way() -> None:
    held = {"FRAGMENT": 2}
    assert GATE.ceiling_errors(Counter({"FRAGMENT": 2}), held) == []
    (over,) = GATE.ceiling_errors(Counter({"FRAGMENT": 3}), held)
    assert "names a template" in over
    (under,) = GATE.ceiling_errors(Counter({"FRAGMENT": 1}), held)
    assert "lower it to 1" in under
    (new,) = GATE.ceiling_errors(Counter({"FRAGMENT": 2, "ILLUSTRATIVE": 1}), held)
    assert "ILLUSTRATIVE" in new


@pytest.mark.parametrize("counts, said", [
    ((2, 1), None),
    ((3, 1), "4 blocks marked vera:skip-parse FRAGMENT"),
    ((1, 1), "lower it to 2"),
    ((3, 0), None),
], ids=["at", "above", "below", "in-one-document"])
def test_the_whole_run_holds_the_ceiling(
    counts: tuple[int, int], said: str | None, monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    """The gate itself, over every document's count together: a count above
    the ceiling fails it, and so does a ceiling left above the count.  The
    count it prints is the total."""
    monkeypatch.setattr(GATE, "UNREAD_CEILING", {"FRAGMENT": 3})
    monkeypatch.setattr(GATE, "check_coverage", lambda *a: [])
    monkeypatch.setattr(GATE, "run_gate", lambda root, docs: [
        GATE.DocReport(f"{n}.md", 0, (), (), 0, Counter({"FRAGMENT": count}))
        for n, count in enumerate(counts)])
    assert GATE.main([]) == (0 if said is None else 1)
    out, err = capsys.readouterr()
    assert f"still unread: {sum(counts)} (FRAGMENT {sum(counts)})" in out
    assert said is None or said in out + err


# ---------------------------------------------------------------------------
# A marker excuses the fragment, never its template
# ---------------------------------------------------------------------------


def _skip_check(code: str) -> str:
    return f'<!-- vera:skip-check category="WRONG" code="{code}" reason="r" -->\n'


def _under_a_fault(
    tmp_path: Path, hole: str, marker: str, *, brace: str = "{", sample: str = "1",
) -> list[str]:
    """What the gate says of the fragment `1`, right where an Int goes, in
    a template whose text around the hole is at fault."""
    text = (
        INT_TEMPLATE.replace("{\n$fence", f"{brace}\n{hole}").replace('"1"', f'"{sample}"')
        + _IN_INT + marker + "```vera\n1\n```\n")
    found = _findings(tmp_path, text)
    assert (found.failures, found.stale) == ([], [])
    return list(found.problems)


def test_repro_a_fault_typed_before_the_line_hole_satisfies_no_marker(tmp_path: Path) -> None:
    (said,) = _under_a_fault(tmp_path, "Tuple(\n()\n, true + $line\n);\n1", _skip_check("E140"))
    assert "'int' fails check around its own sample" in said and "[E140]" in said


def test_repro_a_binding_above_the_hole_satisfies_no_marker(tmp_path: Path) -> None:
    (said,) = _under_a_fault(tmp_path, "let @Bool =\n$fence\n;\n1", _skip_check("E170"))
    assert "'int' fails check around its own sample" in said and "[E170]" in said


def test_repro_a_template_with_no_brace_satisfies_no_marker(tmp_path: Path) -> None:
    marker = _skip_check("E005").replace("skip-check", "skip-parse")
    (said,) = _under_a_fault(tmp_path, "$fence", marker, brace="")
    assert "'int' fails parse around its own sample" in said and "[E005]" in said


def test_repro_a_templates_own_fault_satisfies_no_marker(tmp_path: Path) -> None:
    (said,) = _under_a_fault(tmp_path, "let @Bool = 1;\n$fence", _skip_check("E170"))
    assert "'int' fails check around its own sample" in said and "[E170]" in said


def test_a_template_that_only_verify_refuses_is_refused(tmp_path: Path) -> None:
    (said,) = _under_a_fault(tmp_path, "$fence", "", sample="0")
    assert "'int' fails verify around its own sample" in said and "[E500]" in said
    assert said.startswith("doc.md line 1: ")


def test_every_template_of_the_documents_is_sound(tmp_path: Path) -> None:
    workspace = GATE.Workspace(ROOT, tmp_path)
    templates = [
        (doc, template) for doc in GATE.expand_gates(ROOT)[0]
        for template in {
            block.template.name: block.template
            for block in GATE.scan_document(ROOT / doc)[0] if block.template
        }.values()
    ]
    assert len(templates) > 30
    assert [fault for doc, template in templates
            if (fault := GATE.unsound_template(template, doc, workspace))] == []


def test_a_fault_the_parser_reports_past_the_fence_is_the_fragments(tmp_path: Path) -> None:
    """A parenthesis the fragment leaves open is reported at the template's
    next line, and the marker that names it holds."""
    text = (INT_TEMPLATE + _IN_INT + _skip_check("E005").replace("skip-check", "skip-parse")
            + "```vera\n(1 + 2\n```\n")
    assert _findings(tmp_path, text) == GATE.Findings([], [], [])


def test_a_diagnostic_on_no_line_is_shown_at_the_fence(tmp_path: Path) -> None:
    template = GATE.Template(1, "t", ("a",), ("b",), "x")
    block = GATE.CodeBlock(7, "vera", "x\ny", (), template=template)
    assert block.where(None) == "line 7"
    assert [block.where(n) for n in (2, 3)] == ["line 8", "line 9"]
    assert {block.where(n) for n in (1, 4)} == {
        "line 7, around the fence in its template 't'"}


def test_the_fragments_own_fault_satisfies_its_marker(tmp_path: Path) -> None:
    text = (INT_TEMPLATE + _IN_INT + _skip_check("E170")
            + "```vera\nlet @Bool = 1;\n1\n```\n")
    assert _findings(tmp_path, text) == GATE.Findings([], [], [])


def test_a_marker_does_not_excuse_a_fault_of_each(tmp_path: Path) -> None:
    text = (INT_TEMPLATE.replace("$fence", "$fence\nlet @Bool = 1;\n1")
            .replace('"1"', '"let @Int = 1;"')
            + _IN_INT + _skip_check("E170 E170")
            + "```vera\nlet @Bool = 1;\n```\n")
    (problem,) = _findings(tmp_path, text).problems
    assert "'int' fails check around its own sample" in problem


# ---------------------------------------------------------------------------
# A fence that lists entries
# ---------------------------------------------------------------------------


_LISTED = INT_TEMPLATE.replace("$fence", "Tuple(\n()\n, $line\n);\n2")


def test_a_line_hole_takes_each_line_of_code(tmp_path: Path) -> None:
    """The author writes the separator in the template, and the fence shows
    none: a comment and a blank line take nothing."""
    text = _LISTED + _IN_INT + _RUN_TWO + "```vera\n1 -- one\n-- a, note\n\ntrue\n```\n"
    assert _findings(tmp_path, text) == GATE.Findings([], [], [])


def test_a_line_hole_keeps_the_fences_lines(tmp_path: Path) -> None:
    text = _LISTED + _IN_INT + _RUN_TWO + "```vera\n1\n-- note\n@Bool.0\n```\n"
    (failure,) = _findings(tmp_path, text).failures
    line = text.split("\n").index("@Bool.0") + 1
    assert f"line {line}: [E130]" in failure


# ---------------------------------------------------------------------------
# What a failure says
# ---------------------------------------------------------------------------


def _envelope(
    path: Path, code: int, diagnostics: list[tuple[str, int]],
    warnings: list[tuple[str, int]],
) -> Any:
    def told(found: list[tuple[str, int]]) -> list[dict[str, Any]]:
        return [{"error_code": c, "description": f"about {c}",
                 "location": {"file": str(path), "line": n, "column": 1}}
                for c, n in found]

    def command(*args: Any, **kwargs: Any) -> int:
        print(json.dumps({"ok": code == 0, "diagnostics": told(diagnostics),
                          "warnings": told(warnings)}))
        return code

    return command


def test_the_first_error_is_shown_at_its_own_line(tmp_path: Path) -> None:
    path = tmp_path / "p.vera"
    failure = GATE.cli_stage_error(
        _envelope(path, 1, [("E130", 3), ("E170", 7)], [("W999", 9)]), path, ())
    assert failure.message == "[E130] about E130"
    assert (failure.codes, failure.lines) == (("E130", "E170", "W999"), (3, 7, 9))


def test_a_failing_warning_keeps_its_line(tmp_path: Path) -> None:
    path = tmp_path / "p.vera"
    failure = GATE.cli_stage_error(_envelope(path, 0, [], [("W999", 5)]), path, ())
    assert "[W999] about W999" in failure.message
    assert failure.lines == (5,)


def test_a_diagnostic_in_another_file_is_on_no_line(tmp_path: Path) -> None:
    path = tmp_path / "p.vera"
    failure = GATE.cli_stage_error(
        _envelope(tmp_path / "imported.vera", 1, [("E130", 3)], []), path)
    assert failure.lines == (None,)


def test_every_untagged_block_of_an_ungated_document_is_an_error(tmp_path: Path) -> None:
    (tmp_path / "gated.md").write_text("```vera\nx\n```\n", encoding="utf-8")
    (tmp_path / "guide.md").write_text("```\na\n```\n\n```\nb\n```\n", encoding="utf-8")
    errors = GATE.check_coverage(tmp_path, ["gated.md"], {}, ["gated.md", "guide.md"])
    assert [e.split(":")[0] for e in errors] == ["guide.md line 1", "guide.md line 5"]


def test_a_tag_is_read_in_any_case_by_every_reader() -> None:
    assert _load("doc_annotations").fenced_lines("```Vera\nx\n```\n", "vera") == [(2, "x")]


def test_a_template_written_wrong_takes_no_text_after_it() -> None:
    """The gate refuses either comment, and neither takes text a reader sees
    out of the site: what follows a comment that never closes is the comment's,
    and stays as it is written."""
    strip = _load("doc_annotations").strip_annotations
    opened = '<!-- vera:template name="t" sample="x"'
    rest = "```vera\nx\n```\nafter\n"
    assert strip(f"before\n{opened} -->\n{rest}") == f"before\n{rest}"
    assert strip(f"before\n{opened}\n{rest}") == f"before\n{opened}\n{rest}"


def test_a_diagnostic_pair_marks_the_block_the_reader_gives_it(tmp_path: Path) -> None:
    """By the line of its fence, wherever between the two comments that is."""
    path = tmp_path / "doc.md"
    for gap in ("", "\n", "\n\n"):
        path.write_text(
            f'<!-- vera:diagnostic file="f.vera" error_code="E170" -->\n{gap}```vera\nx\n```\n'
            "<!-- /vera:diagnostic -->\n```text\ny\n```\n", encoding="utf-8")
        ((block, _output), problems) = GATE.scan_markdown(path)
        assert problems == []
        assert set(GATE.diagnostic_markers(path)[0]) == {block.line}, gap


def test_a_diagnostic_comment_inside_a_paragraph_is_refused(tmp_path: Path) -> None:
    path = tmp_path / "doc.md"
    path.write_text('text <!-- vera:diagnostic file="f.vera" -->\n', encoding="utf-8")
    assert GATE.refused_blocks(path) != []


@pytest.mark.parametrize("marker", [
    '<!-- vera:run fn="main" stdout="7" -->',
    '<!-- vera:template name="t" sample="7"\n$fence\n-->',
], ids=["marker", "template"])
@pytest.mark.parametrize("first, rest", [
    ("- ", "  "), ("> ", "> "), ("1. ", "   "), ("12) ", "    "), ("> - ", ">   "),
    ("- > ", "  > "), ("-\n  ", "  "),
])
@pytest.mark.parametrize("gap", [0, 1])
def test_repro_a_stripped_marker_leaves_its_container(
    first: str, rest: str, gap: int, marker: str,
) -> None:
    """The site's text has the block where the document has it."""
    reader = _load("doc_annotations")
    below = [*marker.split("\n"), *[""] * gap, "```vera", "x", "```", "text"]
    text = first + ("\n" + rest).join(below) + "\n"
    stripped = reader.strip_annotations(text)
    assert "vera:" not in stripped and "$fence" not in stripped

    def shape(document: str) -> list[tuple[str, int, str]]:
        return [(t.type, t.level, t.content) for t in reader._parsed(document)[1]
                if t.type != "html_block"]

    assert shape(stripped) == shape(text), stripped


def test_a_template_closed_on_its_line_takes_that_line_alone() -> None:
    text = 'before\n<!-- vera:template name="t" sample="x" -->\nafter\n'
    assert _load("doc_annotations").strip_annotations(text) == "before\nafter\n"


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


def _template(hole: str, sample: str = "sample") -> str:
    return f'<!-- vera:template name="t" sample="{sample}"\nabove\n{hole}\nbelow\n-->\n'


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
    "template-unsound": Marker(_template("$fence", "unsound") + _IN + _skip("parse"), broken=True),
    "line-hole": Marker(_template(", $line") + _IN, wraps=True),
    "line-hole-alone": Marker(_template("$line") + _IN, broken=True),
    "line-hole-not-last": Marker(_template(", $line x") + _IN, broken=True),
    "line-hole-in-comment": Marker(_template("-- $line") + _IN, broken=True),
    "both-holes": Marker(_template("$fence\n, $line") + _IN, broken=True),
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
        if re.search(r"^(, )?sample$", text, re.MULTILINE):
            return None
        if "\nunsound\n" in text:
            return GATE.StageFailure("refused", ("E999",), (2,))
        read.append((name, text.rstrip("\n")))
        return GATE.StageFailure("refused", ("E999",), (2,)) if name == outcome else None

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
    each = ", " if marker == "line-hole" else ""
    text = f"above\n{each}{content}\nbelow" if case.wraps else content
    assert read == [(name, text) for name in stages]
