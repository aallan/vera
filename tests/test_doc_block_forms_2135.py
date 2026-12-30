"""A code block is read, or its document is refused (#2135).

The documentation gate reads a closed list of forms: a Markdown fence on lines
of its own, and an HTML ``<pre>``.  Any other line that could begin a code block
fails the document (``could_begin_code`` in scripts/doc_annotations.py).  The
matrix plants one Vera line that does not parse in every form a block opens in,
after every context that could hide it, in Markdown and in HTML, and asks for a
finding on the block's own lines.
"""

from __future__ import annotations

import re
from pathlib import Path
from typing import Any

import pytest

from tests.test_doc_fences_2135 import GATE, ROOT

pytestmark = pytest.mark.matrix(
    decides=["scripts/doc_annotations.py", "scripts/check_doc_examples.py"])

BAD = "let @Int = ;"


@pytest.fixture(scope="module")
def workspace(tmp_path_factory: pytest.TempPathFactory) -> Any:
    return GATE.Workspace(ROOT, tmp_path_factory.mktemp("scratch"))


def _pre(tag: str) -> str:
    return f"{tag}{BAD}</pre>"


# The forms a block opens in.  A tag form can also open on a line that holds
# something else.
FENCES = {
    "fence": f"```vera\n{BAD}\n```",
    "tildes": f"~~~vera\n{BAD}\n~~~",
    "long-fence": f"`````vera\n{BAD}\n`````",
    "fence-at-3": f"   ```vera\n   {BAD}\n   ```",
    "fence-at-4": f"    ```vera\n    {BAD}\n    ```",
    "fence-on-an-item": f"- ```vera\n  {BAD}\n  ```",
    "fence-on-a-plus-item": f"+ ~~~vera\n  {BAD}\n  ~~~",
    "fence-on-a-number": f"12) ```vera\n    {BAD}\n    ```",
    "fence-in-a-quote": f"> ```vera\n> {BAD}\n> ```",
    "fence-in-a-tight-quote": f">```vera\n>{BAD}\n>```",
    "fence-in-a-quoted-item": f"> - ```vera\n>   {BAD}\n>   ```",
    "fence-in-an-item-quote": f"- > ```vera\n  > {BAD}\n  > ```",
    "fence-in-a-footnote": f"[^1]: ```vera\n    {BAD}\n    ```",
    "fence-left-of-its-opener": f"  ```text\n  x\n\nout\n\n```vera\n{BAD}\n```",
    "fence-closed-too-deep": f"```vera\n1\n     ```\n{BAD}\n```",
}
INDENTED = {
    "indented": f"    {BAD}",
    "indented-by-a-tab": f"\t{BAD}",
    "indented-further": f"        {BAD}",
}
DEEP = {
    "indented-on-an-item": f"-     {BAD}",
    "indented-on-a-number": f"1.     {BAD}",
    "indented-in-a-quote": f">     {BAD}",
    "indented-in-a-quote-by-tabs": f">\t\t{BAD}",
    "indented-in-a-quoted-item": f"> -     {BAD}",
}
TAGS = {
    "pre": _pre('<pre class="language-vera">'),
    "pre-over-two-lines": _pre('<pre\nclass="language-vera">'),
    "pre-tab": _pre('<pre\tclass="language-vera">'),
    "pre-upper-case": _pre('<PRE CLASS="language-vera">').replace("</pre>", "</PRE>"),
    "pre-single-quotes": _pre("<pre class='language-vera'>"),
    "pre-no-quotes": _pre("<pre class=language-vera>"),
    "pre-other-attribute": _pre("<pre data-class='language-text' class='language-vera'>"),
    "pre-two-classes": _pre('<pre class="language-text language-vera">'),
    "pre-no-class": _pre("<pre>"),
    "pre-around-code": f'<pre class="language-text"><code class="language-vera">{BAD}</code></pre>',
    "pre-second-on-a-line": '<pre class="language-text">x</pre>' + _pre('<pre class="language-vera">'),
    "pre-never-closed": f'<pre class="language-vera">{BAD}',
    "code-with-a-class": f'<code class="language-vera">{BAD}</code>',
    "code-over-two-lines": f'<code\nclass="language-vera">{BAD}</code>',
    "code-of-two-lines": f"<code>\n{BAD}</code>",
    "samp": f"<samp>{BAD}</samp>",
    "xmp": f"<xmp>{BAD}</xmp>",
    "div-with-a-class": f'<div class="mono language-vera">{BAD}</div>',
}

# What stands before the block, and whether its last line is paragraph text,
# which an indented line below it continues.
CONTEXTS: dict[str, dict[str, tuple[str, bool]]] = {
    "doc.md": {
        "start": ("", False),
        "paragraph": ("some text", True),
        "long-paragraph": ("some text\nand more", True),
        "open-code-span": ("a span ` that opens", True),
        "quote": ("> quoted", True),
        "item": ("- item", True),
        "nested-item": ("- item\n  - nested", True),
        "bare-item": ("-", False),
        "table": ("| a |\n|---|\n| b |", False),
        "table-row-with-no-bar": ("| a |\n|---|\nb", False),
        "heading": ("# Title", False),
        "underlined-heading": ("Title\n===", False),
        "rule": ("text\n\n***", False),
        "open-comment": ("text <!-- open", False),
        "quoted-open-comment": ("> <!-- open", False),
        "open-comment-of-two-lines": ("<!-- open\ntext", True),
        "closed-comment": ("<!-- closed -->", False),
        "comment-of-two-lines": ("<!-- open\nclosed -->", False),
        "html-block": ("<div>", False),
        "fence": ("```text\nx\n```", False),
        "text-and-a-fence": ("text\n```text\nx\n```", False),
        "template": ('<!-- vera:template name="t" sample="1"\n$fence\n-->', False),
        "text-and-a-template": (
            'text\n<!-- vera:template name="t" sample="1"\n$fence\n-->', False),
        "template-never-closed": ('<!-- vera:template name="t" sample="1"\n$fence', True),
    },
    "page.html": {
        "start": ("", False),
        "paragraph": ("<p>some text", False),
        "quote": ("<blockquote>quoted", False),
        "item": ("<ul><li>item", False),
        "table": ("<table><tr><td>b", False),
        "open-comment": ("<!-- open", False),
        "closed-comment": ("<!-- closed -->", False),
        "comment-with-a-pre": ('<!-- <pre class="language-text"> -->', False),
        "html-block": ("<div>", False),
        "inline-code": ("<code>x</code>", False),
        "pre": ('<pre class="language-text">x</pre>', False),
    },
}


def _cells() -> list[Any]:
    cells = []
    for name, contexts in CONTEXTS.items():
        page = name.endswith(".html")
        # Indentation makes no block in HTML.
        forms = {**FENCES, **TAGS} if page else {**FENCES, **INDENTED, **DEEP, **TAGS}
        for context, (before, plain) in contexts.items():
            for form in forms:
                for join in ("below", "after-a-blank", "beside"):
                    if join != "below" and not before:
                        continue
                    if join == "beside" and (form not in TAGS or context.endswith("fence")):
                        continue  # beside other text it opens no block, and
                        # a fence's closing run closes nothing with text beside it
                    if join == "below" and form in INDENTED and plain:
                        continue  # it continues the paragraph
                    cells.append(pytest.param(
                        name, context, form, join, id=f"{name}-{context}-{form}-{join}"))
    return cells


CELLS = _cells()
_FORMS = {**FENCES, **INDENTED, **DEEP, **TAGS}


def _plant(name: str, context: str, form: str, join: str) -> tuple[str, range]:
    """The document of a cell, and the lines its block is on."""
    before = CONTEXTS[name][context][0]
    glue = {"below": "\n", "after-a-blank": "\n\n", "beside": " "}[join] if before else ""
    block = _FORMS[form]
    first = (before + glue).count("\n") + 1
    return f"{before}{glue}{block}\n", range(first, first + block.count("\n") + 1)


def _said(workspace: Any, path: Path) -> list[str]:
    found = GATE.collect([GATE.gate_file(ROOT, path, path.name, workspace)])
    return [*found.problems, *found.failures]


def _on(said: list[str], lines: range) -> bool:
    return any(int(n) in lines for text in said for n in re.findall(r"\bline (\d+)", text))


@pytest.mark.parametrize("name, context, form, join", CELLS)
def test_a_block_is_read_or_its_document_is_refused(
    name: str, context: str, form: str, join: str, workspace: Any, tmp_path: Path,
) -> None:
    """In a document the gate reads, and in one it does not, which is held
    to have no block that could be Vera."""
    text, lines = _plant(name, context, form, join)
    path = tmp_path / name
    path.write_text(text, encoding="utf-8")
    said = _said(workspace, path)
    assert _on(said, lines), (text, said)
    (tmp_path / "gated.md").write_text("```vera\nx\n```\n", encoding="utf-8")
    errors = GATE.check_coverage(tmp_path, ["gated.md"], {}, ["gated.md", name])
    assert _on(errors, lines) or any("has Vera blocks" in e for e in errors), (text, errors)


# ---------------------------------------------------------------------------
# The instances, on every pull request
# ---------------------------------------------------------------------------


def _silent(workspace: Any, tmp_path: Path, text: str, name: str = "doc.md") -> bool:
    path = tmp_path / name
    path.write_text(text, encoding="utf-8")
    return _said(workspace, path) == []


def test_repro_an_open_comment_turns_no_refusal_off(workspace: Any, tmp_path: Path) -> None:
    for block in (f"> ```vera\n> {BAD}\n> ```\n", f"    {BAD}\n"):
        for before in ("text <!-- x\n\n", "> <!-- x\n\n"):
            path = tmp_path / "doc.md"
            path.write_text(before + block, encoding="utf-8")
            said = _said(workspace, path)
            assert _on(said, range(1, 2)) and _on(said, range(3, 4)), said


def test_repro_a_tag_after_a_comments_end_is_refused(workspace: Any, tmp_path: Path) -> None:
    path = tmp_path / "doc.md"
    path.write_text(f'<!-- x\n--> <pre class="language-vera">{BAD}</pre>\n', encoding="utf-8")
    assert _on(_said(workspace, path), range(2, 3))


def test_repro_a_code_tag_over_two_lines_is_refused(workspace: Any, tmp_path: Path) -> None:
    assert not _silent(workspace, tmp_path, f'<code\nclass="language-vera">{BAD}</code>\n')


def test_repro_an_indented_line_under_a_table_is_refused(workspace: Any, tmp_path: Path) -> None:
    assert not _silent(workspace, tmp_path, f"| a |\n|---|\n| b |\n    {BAD}\n")


def test_repro_the_class_is_the_class_attribute(workspace: Any, tmp_path: Path) -> None:
    assert not _silent(
        workspace, tmp_path,
        _pre("<pre data-class='language-text' class='language-vera'>"), "page.html")


def test_an_indented_line_continues_only_a_paragraph(workspace: Any, tmp_path: Path) -> None:
    """Under a comment, an underline, a rule and a bare marker it is code;
    under text it is the text's."""
    for above in ("<!-- x -->", "Title\n===", "Title\n---", "***", "-", "1.", "# Title"):
        assert not _silent(workspace, tmp_path, f"{above}\n    {BAD}\n"), above
    for above in ("text", "- item", "> quoted", "1. item", "- item\n\n  more of it"):
        assert _silent(workspace, tmp_path, f"{above}\n    goes on\n"), above


def test_a_fence_ends_the_paragraph_above_it(workspace: Any, tmp_path: Path) -> None:
    assert not _silent(workspace, tmp_path, f"text\n```text\nx\n```\n    {BAD}\n")


def test_a_block_that_never_closes_is_refused_in_any_document(tmp_path: Path) -> None:
    """A closing run four columns past its fence closes nothing, so the rest
    of the file is code; gated or not, the document fails."""
    (tmp_path / "gated.md").write_text("```vera\nx\n```\n", encoding="utf-8")
    for name, text, said in (
        ("deep.md", f"```text\n1\n    ```\n{BAD}\n", "indented four columns past it"),
        ("open.md", f"```text\n{BAD}\n", "unterminated code fence"),
        ("open.html", f'<pre class="language-text">{BAD}\n', "unterminated <pre> block"),
    ):
        (tmp_path / name).write_text(text, encoding="utf-8")
        (error,) = GATE.check_coverage(tmp_path, ["gated.md"], {}, ["gated.md", name])
        assert error.startswith(f"{name} line 1: ") and said in error
    (tmp_path / "ends.md").write_text("```text\n1\n   ```\n", encoding="utf-8")
    assert GATE.refused_blocks(tmp_path / "ends.md") == []


def test_code_starts_five_columns_after_a_marker(workspace: Any, tmp_path: Path) -> None:
    for marker in ("-", "1.", ">", "> -"):
        assert not _silent(workspace, tmp_path, f"{marker}     {BAD}\n"), marker
        assert _silent(workspace, tmp_path, f"{marker}    text\n"), marker


def test_a_fence_holds_blank_lines_and_none_to_its_left(workspace: Any, tmp_path: Path) -> None:
    """Whatever items the document opened and left before it."""
    items = "- one\n  - two\n\nout of both\n\n"
    fence = "  ```text\n  a\n\n   b\n  ```\n"
    assert _silent(workspace, tmp_path, items + fence)
    assert _silent(workspace, tmp_path, "- one\n\n" + fence + "\nout\n\n```text\nc\n```\n")
    assert not _silent(workspace, tmp_path, items + fence.replace("  a\n", "  a\n b\n"))


@pytest.mark.parametrize("text", [
    "- item\n\n  more of the item\n\n  - nested\n\n    ".rstrip() + "\n",
    "a paragraph\n    goes on\n",
    "1. item\n   goes on\n\n   more\n",
    "<!-- a comment -->\n\ntext\n",
    "a `<pre>` in prose, and `` `<pre class=\"language-vera\">` ``\n",
    "| a | b |\n|---|---|\n| `<!--` | the `<plaintext>` tag |\n",
    "| <code>a &lt; b</code> | c |\n",
    "> quoted\n> text\n",
    "* * *\n\n**bold** text, and a ``` in the middle\n",
    '<!-- vera:template name="t" sample="1"\n\n    $fence\n-->\n',
], ids=["items", "lazy", "numbered", "comment", "code-span", "table-spans", "code-element",
        "quote", "break", "template"])
def test_prose_is_not_refused(text: str, tmp_path: Path) -> None:
    path = tmp_path / "doc.md"
    path.write_text(text, encoding="utf-8")
    assert GATE.refused_blocks(path) == []


def test_a_span_in_doubt_excuses_no_tag(tmp_path: Path) -> None:
    """Where a backtick might open or close another span, the tag beside it
    may be markup."""
    path = tmp_path / "doc.md"
    for text in (
        "a ` b\n` <pre> `\n", "a ` b\nc\n` <pre> `\n", "\\` <pre> `\n",
        "| a ` | <pre> ` |\n", "a ` | `<pre>` b\n", '<a href="`"> <pre> `</a>\n',
    ):
        path.write_text(text, encoding="utf-8")
        assert GATE.refused_blocks(path) != [], text


def test_no_tracked_document_holds_a_block_the_gate_would_pass_over() -> None:
    """Every document outside NOT_GATED, whether the gate reads it or not."""
    tracked = set(GATE.tracked_documents(ROOT)) - set(GATE.NOT_GATED)
    assert {doc: refused for doc in tracked
            if (refused := GATE.refused_blocks(ROOT / doc))} == {}


def test_a_refused_form_in_an_ungated_document_is_an_error(tmp_path: Path) -> None:
    (tmp_path / "gated.md").write_text("```vera\nx\n```\n", encoding="utf-8")
    (tmp_path / "guide.md").write_text("> ```vera\n> x\n> ```\n", encoding="utf-8")
    errors = GATE.check_coverage(tmp_path, ["gated.md"], {}, ["gated.md", "guide.md"])
    assert errors and all(e.startswith("guide.md line") for e in errors)
