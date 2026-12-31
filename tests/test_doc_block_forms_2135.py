"""A code block is read, or its document is refused (#2135).

A CommonMark parser says which lines of a document are code
(scripts/doc_annotations.py).  Two instruments hold the gate to what a page
shows, each planting one Vera line that does not parse:

- a generator crosses the containers a fence stands in, the line above it and
  the columns of its opening and closing runs, and puts each odd character in
  each place of a fence.  tests/fixtures/doc_block_forms_pandoc.json says for each of
  its documents whether pandoc's GitHub reader has the planted line in a code
  block, and where it does the gate must have something to say.  CI reads the
  file and has no pandoc; after a change to the generator, write it again with
  ``python -m tests.test_doc_block_forms_2135``;
- a second generator puts a block in each region of HTML that a parser gives
  no element for, or that a browser reads as text.
  tests/fixtures/doc_block_regions_main.json names the documents in which the
  reader before the parser (main at 1cc152c0) saw the block, and the gate must
  see it in each.  ``python -m tests.test_doc_block_forms_2135 TREE`` writes it
  from a checkout of that commit;
- a matrix of every form a block opens in, after every context that could hide
  it, in Markdown and in HTML.
"""

from __future__ import annotations

import json
import re
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

import pytest

from tests.doc_fences import READER
from tests.test_doc_fences_2135 import GATE, ROOT

pytestmark = pytest.mark.matrix(
    decides=["scripts/doc_annotations.py", "scripts/check_doc_examples.py"])

BAD = "let @Int = ;"
# A program that passes, with a blank line in it: an HTML block ends there.
GOOD = """private fn f(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)

{
  @Int.0
}"""


@pytest.fixture(scope="module")
def workspace(tmp_path_factory: pytest.TempPathFactory) -> Any:
    return GATE.Workspace(ROOT, tmp_path_factory.mktemp("scratch"))


# ---------------------------------------------------------------------------
# The forms a block opens in, and what can stand before one
# ---------------------------------------------------------------------------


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
    **{tag: f"<{tag}>{BAD}</{tag}>" for tag in (
        "samp", "kbd", "tt", "textarea", "xmp", "listing", "plaintext")},
    "div-with-a-class": f'<div class="mono language-vera">{BAD}</div>',
}

# What stands before the block.
CONTEXTS = {
    "doc.md": {
        "start": "",
        "paragraph": "some text",
        "long-paragraph": "some text\nand more",
        "open-code-span": "a span ` that opens",
        "quote": "> quoted",
        "item": "- item",
        "nested-item": "- item\n  - nested",
        "bare-item": "-",
        "table": "| a |\n|---|\n| b |",
        "table-row-with-no-bar": "| a |\n|---|\nb",
        "heading": "# Title",
        "underlined-heading": "Title\n===",
        "rule": "text\n\n***",
        "open-comment": "text <!-- open",
        "quoted-open-comment": "> <!-- open",
        "open-comment-of-two-lines": "<!-- open\ntext",
        "closed-comment": "<!-- closed -->",
        "comment-of-two-lines": "<!-- open\nclosed -->",
        "html-block": "<div>",
        "fence": "```text\nx\n```",
        "text-and-a-fence": "text\n```text\nx\n```",
        "template": '<!-- vera:template name="t" sample="1"\n$fence\n-->',
        "text-and-a-template":
            'text\n<!-- vera:template name="t" sample="1"\n$fence\n-->',
        "template-never-closed": '<!-- vera:template name="t" sample="1"\n$fence',
    },
    "page.html": {
        "start": "",
        "paragraph": "<p>some text",
        "quote": "<blockquote>quoted",
        "item": "<ul><li>item",
        "table": "<table><tr><td>b",
        "open-comment": "<!-- open",
        "closed-comment": "<!-- closed -->",
        "html-block": "<div>",
        "inline-code": "<code>x</code>",
        "pre": '<pre class="language-text">x</pre>',
    },
}


def _planted(name: str, context: str, form: str, join: str) -> str:
    before = CONTEXTS[name][context]
    glue = {"below": "\n", "after-a-blank": "\n\n", "beside": " "}[join] if before else ""
    return f"{before}{glue}{form}\n"


# ---------------------------------------------------------------------------
# The generator
# ---------------------------------------------------------------------------

# A container: what its first line begins with, and what each later one does.
CONTAINERS = {
    "top": ("", ""),
    "quote": ("> ", "> "),
    "tight-quote": (">", ">"),
    "dash-2": ("- ", "  "),
    "dash-3": ("-  ", "   "),
    "dash-4": ("-   ", "    "),
    "dash-5": ("-    ", "     "),
    "number-3": ("1. ", "   "),
    "number-4": ("10. ", "    "),
    "number-5": ("123) ", "     "),
    "quote-in-quote": ("> > ", "> > "),
    "dash-in-quote": ("> - ", ">   "),
    "number-in-quote": ("> 1. ", ">    "),
    "quote-in-dash": ("- > ", "  > "),
    "dash-in-dash": ("- - ", "    "),
    "number-in-dash": ("- 1. ", "     "),
    "dash-in-number": ("1. - ", "     "),
}
# What stands directly above the block: nothing, text, a line that begins an
# HTML block by each of CommonMark's seven conditions, and a comment.
ABOVE = {
    "marker-line": None,  # the block opens on the container's own first line
    "blank": "",
    "paragraph": "some text",
    "html-1-pre": '<pre class="language-text">',
    "html-1-script": "<script>",
    "html-1-style": "<style>",
    "html-1-textarea": "<textarea>",
    "html-2": "<!-- open",
    "html-3": "<?open",
    "html-4": "<!OPEN",
    "html-5": "<![CDATA[",
    "html-6": "<div>",
    "html-6-details": "<details><summary>x</summary>",
    "html-7": "<x-y>",
    "comment": "<!-- closed -->",
    "marker": '<!-- vera:no-run category="network" reason="r" -->',
}
COLUMNS = range(6)
ODD = (
    "\ufeff", "\u00a0", "\u00ad", "\u1680", "\u180e", "\u2003", "\u2028",
    "\u2029", "\u200b", "\u3000", "\x85", "\0", "\t", "\v", "\f", "\r",
    "\x1c", "\x1d", "\x1e", "\x1f",
)
# Where the character goes, as a format of a fence and what is below it.
PLACES = {
    "above": "{c}\n```vera\n{bad}\n```\n",
    "before-the-opener": "{c}```vera\n{bad}\n```\n",
    "before-the-tag": "```{c}vera\n{bad}\n```\n",
    "after-the-tag": "```vera{c}\n{bad}\n```\n",
    "before-the-closer": "```vera\n{good}\n{c}```\n{bad}\n\n```text\nend\n```\n",
    "after-the-closer": "```vera\n{good}\n```{c}\n{bad}\n\n```text\nend\n```\n",
    "closer-on-a-line-of-text": "```vera\n{good}\n-- x{c}```\n{bad}\n-- x{c}```text\nend\n```\n",
    "a-line-of-the-block": "```vera\n{good}\n{c}\n{bad}\n```\n",
    "indented": "    {c}{bad}\n",
    "indents": "text\n\n{c}   {bad}\n",
}


# A comment round a block, and the forms that are code in it.  No page shows
# them, and an agent reads the file: none may be silent, whatever
# pandoc's page holds.  Text straight above a block takes in an indented line
# and a number other than 1; past "--!>", where HTML ends the comment, a page
# shows the rest as raw HTML, in which indentation makes no code.
_IN_TEXT = {**{name: text for name, text in FENCES.items()
               if name not in ("fence-at-4", "fence-on-a-number")}, **DEEP, **TAGS}
COMMENTS = {
    "bare": ("<!--\n{}\n-->", {**FENCES, **INDENTED, **DEEP, **TAGS}),
    "apart": ("<!--\n\n{}\n\n-->", {**FENCES, **INDENTED, **DEEP, **TAGS}),
    "under-text": ("<!-- some text\n{}\n-->", _IN_TEXT),
    "past-its-html-end": ("<!-- a --!>\n{}\n-->", {
        name: text for name, text in _IN_TEXT.items()
        if name not in DEEP and name != "fence-in-a-footnote"}),
    "after-another": ("<!-- closed -->\n<!--\n{}\n-->", {**FENCES, **INDENTED, **DEEP, **TAGS}),
    "never-closed": ("<!--\n{}", {**FENCES, **INDENTED, **DEEP, **TAGS}),
}


def _indent(text: str, by: str) -> str:
    return "\n".join((by + line).rstrip(" ") for line in text.split("\n"))


def _in_container(container: str, above: str | None, block: str) -> str:
    first, rest = CONTAINERS[container]
    if above is None:
        head, *tail = block.split("\n")
        return "\n".join([first + head, *(_indent(line, rest) for line in tail)]) + "\n"
    return f"{first}item\n{_indent(chr(10) + above + chr(10) + block, rest)}\n"


def _columns() -> Iterator[tuple[str, str]]:
    """The planted line inside a fence at each column, and below a fence at
    each column closed at each column."""
    for opener in COLUMNS:
        by = " " * opener
        yield f"in-{opener}", _indent(f"```vera\n{BAD}\n```", by)
        for closer in COLUMNS:
            yield f"below-{opener}-{closer}", (
                f"{_indent('```vera' + chr(10) + GOOD, by)}\n{' ' * closer}```\n{BAD}\n\n"
                f"```text\nend\n```")


def generated() -> dict[str, dict[str, str]]:
    """Every document of the generator, by group and by its name in it."""
    groups = {
        f"{container}/{above}": {
            name: _in_container(container, line, block) for name, block in _columns()}
        for container in CONTAINERS for above, line in ABOVE.items()
    }
    for container in ("top", "quote", "dash-2"):
        for c in ODD:
            groups[f"{container}/U+{ord(c):04X}"] = {
                place: _in_container(
                    container, None if container == "top" else "",
                    form.format(c=c, bad=BAD, good=GOOD).removesuffix("\n"))
                for place, form in PLACES.items()
            }
    for context in CONTEXTS["doc.md"]:
        groups[f"forms/{context}"] = {
            f"{form}-{join}": _planted("doc.md", context, block, join)
            for form, block in {**FENCES, **INDENTED, **DEEP}.items()
            for join in ("below", "after-a-blank")
        }
    for container in CONTAINERS:
        groups[f"comment/{container}"] = {
            f"{wrapper}-{form}": _in_container(container, "", text.format(block))
            for wrapper, (text, forms) in COMMENTS.items() for form, block in forms.items()
        }
    return groups


GENERATED = generated()
VERDICTS = ROOT / "tests" / "fixtures" / "doc_block_forms_pandoc.json"


# A region of HTML round a block, by what a parser makes of the region.
_TEMPLATE = '<!-- vera:template name="t" sample="1"\n{}\n$fence\n-->\n\n' \
    '<!-- vera:in template="t" -->\n```vera\n1\n```'
REGIONS = {
    "pi": "<?\n{}\n?>", "pi1": "<? {} ?>",
    "doctype": "<!DOCTYPE html {} >", "doctype2": "<!DOCTYPE\n{}\n>",
    "cdata": "<![CDATA[\n{}\n]]>", "cdata1": "<![CDATA[ {} ]]>",
    "decl": "<!X\n{}\n>", "bogus-end": "</ {}", "end": "</b {}>",
    "attr": "<div title='{}'>x</div>", "attr-on-a-closed-tag": "<br title='{}'/>",
    **{tag: f"<{tag}>\n{{}}\n</{tag}>" for tag in (
        "script", "style", "textarea", "div", "details", "iframe", "svg")},
    **{f"{tag}-comment": f"<{tag}>\n<!--\n{{}}\n-->\n</{tag}>" for tag in (
        "script", "style", "title", "noscript", "details", "iframe")},
    "comment": "<!--\n{}\n-->", "comment-bang": "<!--\n{}\n--!>\n\n-->",
    "empty1": "<!-->\n{}\n-->", "empty2": "<!--->\n{}\n-->",
    "unclosed": "<!--\n{}", "past": "<!-- a --!>\n{}\n-->",
    "same-line": "text <!-- {} -->", "after-text": "text\n<!--\n{}\n-->",
    "cell": "| a |\n|---|\n| <!-- {} --> |",
    "comment-pi": "<!--\n<?\n{}\n?>\n-->",
    "comment-cdata": "<!--\n<![CDATA[\n{}\n]]>\n-->",
    "comment-script": "<!--\n<script>\n{}\n</script>\n-->",
    "comment-attr": "<!--\n<div title='{}'>x</div>\n-->",
    "attr-comment": "<div title='<!-- {} -->'>x</div>",
    "render": "<!-- render_lists:begin {} -->",
    "render-ml": "<!-- render_lists:begin\n{}\n-->",
    "render-after": "<!-- render_lists:begin a -->\n<!--\n{}\n-->",
    "render-between": "<!-- render_lists:begin a --> {} <!-- n -->",
    "no-run-ml": '<!-- vera:no-run category="network" reason="r"\n{}\n-->\n\n```vera\n1\n```',
    "diagnostic": "<!-- vera:diagnostic\n{}\n-->",
    "template": _TEMPLATE,
    "template-comment": _TEMPLATE.replace("{}", "{{-\n{}\n-}}"),
}
REGION_BLOCKS = {
    "pre": f'<pre class="language-vera">{BAD}</pre>',
    "pre-code": f'<pre><code class="language-vera">{BAD}</code></pre>',
    "pre-no-class": f"<pre>{BAD}</pre>",
    "pre-upper-case": f'<PRE class="language-vera">{BAD}</PRE>',
    "pre-never-closed": f'<pre class="language-vera">{BAD}',
    "samp": f"<samp>{BAD}</samp>",
    "fence": f"```vera\n{BAD}\n```",
    "indented": f"\n    {BAD}",
}
REGION_DOCUMENTS = {
    region: {
        f"{block}{suffix}": wrapper.format(text) + "\n"
        for block, text in REGION_BLOCKS.items() for suffix in (".md", ".html")
    } for region, wrapper in REGIONS.items()
}
SEEN_BY_MAIN = ROOT / "tests" / "fixtures" / "doc_block_regions_main.json"


def _pandoc_shows_code(text: str) -> bool:
    """Whether pandoc's GitHub reader has the planted line in a code block.
    GitHub drops a byte-order mark that opens the file and pandoc does not."""
    read = subprocess.run(
        ["pandoc", "-f", "gfm", "-t", "json"], input=text.removeprefix("\ufeff").encode(),
        capture_output=True, check=True, timeout=60)

    def held(node: Any) -> bool:
        if isinstance(node, dict):
            if node.get("t") == "CodeBlock":
                return BAD in node["c"][1]
            return any(map(held, node.values()))
        return isinstance(node, list) and any(map(held, node))

    return held(json.loads(read.stdout))


def _is_seen(reader: Any, path: Path) -> bool:
    """Whether *reader* gives a problem, or a block that holds the line."""
    scan = reader.scan_html if path.suffix == ".html" else reader.scan_markdown
    blocks, problems = scan(path)
    return bool(problems) or any(BAD in block.content for block in blocks)


def _is_silent(path: Path) -> bool:
    """Whether the gate passes over the planted line: no problem reported, and
    no block that holds the line in Vera that does not parse, or in a language
    the gate does not know."""
    blocks, problems = READER.scan_markdown(path)
    return not problems and not any(
        BAD in block.content and (
            block.lang not in GATE.LANGUAGES
            or block.lang == "vera" and GATE.parse_error(block.content) is not None)
        for block in blocks)


def test_the_verdicts_are_of_the_documents_the_generator_makes() -> None:
    verdicts = json.loads(VERDICTS.read_text(encoding="utf-8"))
    assert list(verdicts) == list(GENERATED)
    for group, documents in GENERATED.items():
        assert set(verdicts[group].split()) <= set(documents), group
    shown = {group: names for group, names in verdicts.items() if "comment/" not in group}
    code = sum(len(names.split()) for names in shown.values())
    assert code > sum(len(GENERATED[group]) for group in shown) // 3
    # A page shows nothing of a comment, so its groups have a test of their own.
    assert not any(verdicts[group] for group in set(verdicts) - set(shown))


@pytest.mark.parametrize("group", GENERATED)
def test_no_code_block_of_a_page_is_passed_over(group: str, tmp_path: Path) -> None:
    code = json.loads(VERDICTS.read_text(encoding="utf-8"))[group].split()
    path = tmp_path / "doc.md"
    silent = []
    for name in code:
        path.write_bytes(GENERATED[group][name].encode())
        if _is_silent(path):
            silent.append(name)
    assert silent == []


@pytest.mark.parametrize("container", CONTAINERS)
def test_no_code_in_a_comment_is_passed_over(container: str, tmp_path: Path) -> None:
    path = tmp_path / "doc.md"
    silent = []
    for name, text in GENERATED[f"comment/{container}"].items():
        path.write_text(text, encoding="utf-8")
        if _is_silent(path):
            silent.append(name)
    # This quote's marker takes one of the four columns, so nothing is code.
    assert silent == ([
        "bare-indented", "apart-indented", "after-another-indented"]
        if container == "tight-quote" else [])


# What a parser can meet inside a <pre> that is neither text nor a <span> in the
# one form (tests/test_doc_pre_form_2135.py holds the form).  Each holds the planted line where it can.
IN_A_PRE = {
    "comment": f"<!-- {BAD} -->", "end-of-nothing": f"</ {BAD}>", "empty-end": "</>",
    "declaration": f"<!{BAD}>", "instruction": f"<?{BAD}>", "cdata": f"<![CDATA[{BAD}]]>",
    "value-with-a-gt": f'<i title="a > {BAD}">b</i>',
    "value-with-an-lt": f'<i title="a < {BAD}">b</i>',
    "value-in-single-quotes-with-a-gt": f"<i title='a > {BAD}'>b</i>",
    "value-in-single-quotes-with-an-lt": f"<i title='a < {BAD}'>b</i>",
    "value-with-no-quotes": "<i title=a>b</i>", "name-that-is-no-name": "<i @Int>b</i>",
    "end-with-text": f"<i>b</i {BAD}>", "end-of-the-block-with-text": f"</pre {BAD}>",
    "slash": "<i/>", "other-tag": "<p>", "other-end": "</p>", "break": "<br>",
    "never-closed": '<i title="a',
}


@pytest.mark.parametrize("construct", IN_A_PRE)
@pytest.mark.parametrize("name", ["doc.md", "page.html"])
def test_a_pre_holds_text_and_spans_alone(
    name: str, construct: str, tmp_path: Path,
) -> None:
    """At each place in the block, and at the line the construct is on."""
    path = tmp_path / name
    for at in range(3):
        lines = ["one", "two", "three"]
        lines[at] = {0: "{} one", 1: "tw {} o", 2: "three {}"}[at].format(IN_A_PRE[construct])
        path.write_text(
            'Text.\n\n<pre class="language-text">\n' + "\n".join(lines) + "</pre>\n",
            encoding="utf-8")
        refused = READER.refused_blocks(path)
        assert any(why.startswith(f"line {4 + at}: ") for why in refused), (at, refused)


def test_what_main_saw_is_of_the_documents_of_the_regions() -> None:
    seen = json.loads(SEEN_BY_MAIN.read_text(encoding="utf-8"))
    assert list(seen) == list(REGION_DOCUMENTS)
    for region, documents in REGION_DOCUMENTS.items():
        assert set(seen[region].split()) <= set(documents), region
    assert sum(len(names.split()) for names in seen.values()) > 200


@pytest.mark.parametrize("region", REGIONS)
def test_no_block_that_main_saw_is_passed_over(region: str, tmp_path: Path) -> None:
    """And no tag of code at all, whichever region it is in."""
    seen = json.loads(SEEN_BY_MAIN.read_text(encoding="utf-8"))[region].split()
    silent = []
    for name, text in REGION_DOCUMENTS[region].items():
        path = tmp_path / name
        path.write_text(text, encoding="utf-8")
        tag = "fence" not in name and "indented" not in name
        if (name in seen or tag) and not _is_seen(READER, path):
            silent.append(name)
    # A template is a program: its parser reads this text, and main's problem
    # was that it knew no such marker.
    if region.startswith("template"):
        silent = [name for name in silent if not name.endswith(".md")]
    assert silent == []


# ---------------------------------------------------------------------------
# The matrix of tags
# ---------------------------------------------------------------------------

_TWO_LINES = {"pre-over-two-lines", "code-over-two-lines"}


def _cells() -> list[Any]:
    cells = []
    for name, contexts in CONTEXTS.items():
        for context in contexts:
            for form in TAGS:
                for join in ("below", "after-a-blank", "beside"):
                    if join != "below" and context == "start":
                        continue
                    if join == "beside" and context.endswith("fence"):
                        continue  # a run with text beside it closes nothing
                    if join == "beside" and context == "table":
                        continue  # a cell past the last column is not shown
                    if name == "doc.md" and form in _TWO_LINES and (
                        (context.startswith("table") and join == "below")
                        or (context in ("heading", "table-row-with-no-bar")
                            and join == "beside")
                    ):
                        continue  # a row or a heading ends inside the tag
                    cells.append(pytest.param(
                        name, context, form, join, id=f"{name}-{context}-{form}-{join}"))
    return cells


def _said(workspace: Any, path: Path) -> list[str]:
    found = GATE.collect([GATE.gate_file(ROOT, path, path.name, workspace)])
    return [*found.problems, *found.failures]


def _on(said: list[str], lines: range) -> bool:
    return any(int(n) in lines for text in said for n in re.findall(r"\bline (\d+)", text))


@pytest.mark.parametrize("name, context, form, join", _cells())
def test_a_block_is_read_or_its_document_is_refused(
    name: str, context: str, form: str, join: str, workspace: Any, tmp_path: Path,
) -> None:
    """In a document the gate reads, and in one it does not, which is held
    to have no block that could be Vera."""
    text = _planted(name, context, TAGS[form], join)
    path = tmp_path / name
    path.write_text(text, encoding="utf-8")
    assert _said(workspace, path), text
    (tmp_path / "gated.md").write_text("```vera\nx\n```\n", encoding="utf-8")
    assert GATE.check_coverage(tmp_path, ["gated.md"], {}, ["gated.md", name]), text


# ---------------------------------------------------------------------------
# The instances, on every pull request
# ---------------------------------------------------------------------------


def test_repro_every_document_the_reviews_found_silent(workspace: Any, tmp_path: Path) -> None:
    """The documents two reviews of the hand-written reader wrote against it:
    each shows a reader a broken program, and the gate says so."""
    found = json.loads(
        (ROOT / "tests" / "fixtures" / "doc_block_reviews.json").read_text(encoding="utf-8"))
    silent = []
    for name, documents in found.items():
        for title, text in documents.items():
            (tmp_path / name).write_bytes(text.encode())
            if not _said(workspace, tmp_path / name):
                silent.append(title)
    assert silent == []


def test_a_block_is_read_however_deep_it_is(tmp_path: Path) -> None:
    """The parser as it comes drops a block nested past twenty, and says
    nothing."""
    path = tmp_path / "doc.md"
    deep = "> " * 60
    path.write_text(f"{deep}```vera\n{deep}x\n{deep}```\n", encoding="utf-8")
    ((block,), problems) = READER.scan_markdown(path)
    assert (block.content, problems) == ("x", [])


def test_a_comment_inside_a_block_or_a_marker_inside_text_is_refused(tmp_path: Path) -> None:
    path = tmp_path / "doc.md"
    marker = '<!-- vera:skip-parse category="FRAGMENT" reason="r" -->'
    for text in (f"text {marker}\n", '<pre class="language-text">x<!-- y --></pre>\n'):
        path.write_text(text, encoding="utf-8")
        assert READER.refused_blocks(path) != [], text


def test_repro_the_reviewers_mutants_of_the_reader(tmp_path: Path) -> None:
    """One document for each line of the reader that a change to would have
    gone unseen."""
    path = tmp_path / "doc.md"
    for text, words in (
        ("---\na: |\n  ```vera\n  x\n  ```\n...\n", "front matter"),
        ('---\n<pre class="language-text">\n---\nx</pre>\n', "front matter"),
        ("```text\n````vera\nx\n```\n", "holds the opening of another"),
        ("> " * 5000 + "x\n", "nested too deep"),
        *((f"a{c}b\n", "a white-space character") for c in ODD
          if c.isspace() and c not in "\t\r"),
    ):
        path.write_text(text, encoding="utf-8")
        assert any(words in why for why in READER.refused_blocks(path)), (text[:40], words)
    path.write_text("```&#118;era\nx\n```\n", encoding="utf-8")
    assert [block.lang for block in READER.scan_markdown(path)[0]] == ["vera"]


def test_repro_the_reviewers_mutants_of_a_page(tmp_path: Path) -> None:
    path = tmp_path / "page.html"
    pre = '<pre class="language-vera">x</pre>'
    marker = '<!-- vera:run fn="main" stdout="7" -->'

    def scan(text: str) -> tuple[list[Any], list[str]]:
        path.write_text(text, encoding="utf-8")
        blocks, problems = READER.scan_html(path)
        return blocks, problems

    ((block,), problems) = scan(f"<!-- a --!>{pre}<!-- b -->\n")
    assert (block.content, problems) == ("x", [])
    ((block,), problems) = scan('<pre class="language-vera">\n\nx</pre>\n')
    assert (block.line, block.content_line, problems) == (1, 3, [])
    ((block,), problems) = scan(f"{marker}<!x>{pre}\n")
    assert block.runs == () and "dangling" in problems[0]
    # A browser takes no comment out of a script, so no marker is there.
    assert scan(f"<script>{marker}</script>\n{pre}\n")[1] == []


def test_a_page_with_windows_line_ends_reads_the_same(tmp_path: Path) -> None:
    page = '<p>a\n<pre class="language-vera">\nx\ny\n</pre>\n'
    path = tmp_path / "page.html"
    for text in (page, page.replace("\n", "\r\n"), page.replace("\n", "\r")):
        path.write_bytes(text.encode())
        ((block,), problems) = READER.scan_html(path)
        assert (block.content, block.line, block.content_line, problems) == ("x\ny", 2, 3, [])


def _entry_points_agree(path: Path, text: str) -> list[Any]:
    """The blocks of a Markdown document, which every entry point of the reader
    gives alike, beside each line that is outside them, once and in order."""
    path.write_text(text, encoding="utf-8")
    blocks = [e for e in READER.read_path(path).events if isinstance(e, READER.FencedBlock)]
    parts = list(READER.read_document(text))
    assert [p for p in parts if isinstance(p, READER.FencedBlock)] == blocks, text
    assert [(b.line, b.lang, b.content, b.content_line) for b in READER.scan_markdown(path)[0]] == [
        (b.line, b.lang, b.content, b.content_line) for b in blocks if b.closed], text
    lines: list[str] = []
    for part in parts:
        if isinstance(part, READER.TextLine):
            assert part.line == len(lines) + 1, text
            lines.append(part.text)
        else:
            assert part.line <= len(lines) + 1, text
            lines += part.source
    assert lines == list(READER._parsed(text)[0]), text
    return blocks


@pytest.mark.parametrize("context", CONTEXTS["doc.md"])
def test_every_entry_point_gives_the_same_blocks(context: str, tmp_path: Path) -> None:
    """Every form a block opens in, after every context: the gate reads a path,
    and the other scripts a text."""
    found = 0
    for form in (*FENCES.values(), *INDENTED.values(), *DEEP.values(), *TAGS.values()):
        for join in ("below", "after-a-blank", "beside"):
            found += len(_entry_points_agree(
                tmp_path / "doc.md", _planted("doc.md", context, form, join) + "after\n"))
    # A comment that nothing closes takes in what is below it.
    assert found or context in ("open-comment-of-two-lines", "template-never-closed")


def test_repro_every_entry_point_reads_a_pre(tmp_path: Path) -> None:
    path = tmp_path / "doc.md"
    pre = '<pre class="language-vera">'
    assert READER.fenced_lines(f"{pre}x</pre>\n", "vera") == [(1, "x")]
    for text, lines in (
        (f"# a\n\n{pre}\nx\n\n# y\n</pre>\n# b\n", [(4, "x"), (5, ""), (6, "# y")]),
        (f"> {pre}\n> x\n> </pre>\n\nb\n", [(2, "x")]),
        # Two on a line, and one that begins where another ends.
        (f"{pre}x</pre>{pre}y</pre> b\n", [(1, "x"), (1, "y")]),
        (f"<div>\n{pre}x\ny</pre>{pre}\nz</pre>\n</div>\n", [(2, "x"), (3, "y"), (4, "z")]),
        (f"<div>\n{pre}x</pre>\n<p>b\n{pre}y</pre>\n</div>\n", [(2, "x"), (4, "y")]),
        (f"```vera\nx\n```\n{pre}y</pre>\n", [(2, "x"), (4, "y")]),
    ):
        blocks = _entry_points_agree(path, text)
        assert all(block.closed for block in blocks), text
        assert READER.fenced_lines(text, "vera") == lines, text
    # What the gate refuses is a block to both.  One that never closes states
    # its language, as a fence does, and one in another form states none.
    for text, lang, at, held in (
        (f"{pre}\nx\n\n", "vera", 2, 3), (f"{pre}\nx\n\n<b>y</b></pre>\nb\n", "", 1, 4),
        (f"{pre}&#10;x</pre>\n", "", 1, 1), ("    x\n\nb\n", "", 1, 1),
        (f"> {pre}x\n\nb\n", "vera", 1, 1),
    ):
        (block,) = _entry_points_agree(path, text)
        assert (block.closed, block.lang, block.content_line, len(block.source)) == (
            False, lang, at, held), text
    parts = list(READER.read_document(f"# a\n{pre}\n# y\n</pre>\n# b\n"))
    assert [p.text for p in parts if isinstance(p, READER.TextLine)] == ["# a", "# b"]


def test_repro_a_reference_to_a_line_end_in_a_block_is_refused(tmp_path: Path) -> None:
    """A page shows a line end there and the file has none, so a line of the
    block would be no line of the document."""
    pre = '<pre class="language-vera">'
    for name in ("page.html", "doc.md"):
        path = tmp_path / name
        for reference in (
            "&#10;", "&#10 ", "&#010;", "&#xA;", "&#Xa;", "&#x000a;", "&NewLine;", "&#13;", "&#xD;", "&#13",
        ):
            for text, line in (
                (f"{pre}{reference}x</pre>\n", 1),
                (f"{pre}x{reference}y</pre>\n", 1),
                (f"<p>a</p>\n\n{pre}\nx &lt; y\nz{reference}\n</pre>\n", 5),
                (f'{pre}\nx <span class="k">y{reference}</span></pre>\n', 2),
                (f"{pre}x\n&amp;{reference}<b>y</b></pre>\n", 2),
                (f"<p>\n<code>a{reference}b</code></p>\n", 2),
                (f"{pre}x\ny{reference}\nz{reference}</pre>\n", 2),
            ):
                path.write_text(text, encoding="utf-8")
                blocks, problems = READER._scan(path, "a block")
                assert blocks == [] and len(problems) == 1, text
                assert problems[0].startswith(f"line {line}: '{reference.strip()}"), (text, problems)
                assert "no reference to a line end" in problems[0], text
        # What else a reference decodes to, and one that is written out.
        for held, content, line in (
            ("&#32;\nx", "x", 2), ("&#9;x", "x", 1), ("&amp;#10;x", "&#10;x", 1), ("x&#100;", "xd", 1),
            ("&amp;NewLine;", "&NewLine;", 1), ("a & b\n&#38;", "a & b\n&", 1),
        ):
            path.write_text(f"{pre}{held}</pre>\n", encoding="utf-8")
            ((block,), problems) = READER._scan(path, "a block")
            assert (block.content, block.content_line, problems) == (content, line, []), held
            assert block.where(1) == f"line {line}"


def test_repro_code_in_a_comment_is_refused(tmp_path: Path) -> None:
    """An agent reads the file and not the page.  A comment's text goes through
    the reader its document does."""
    fence = f"```vera\n{BAD}\n```"
    pre = f'<pre><code class="language-vera">{BAD}</code></pre>'
    for name, text in (
        ("doc.md", f"Text.\n\n<!--\n{fence}\n-->\n"),
        ("doc.md", f"- item\n\n  <!--\n{_indent(fence, '  ')}\n  -->\n"),
        ("doc.md", f"> <!--\n{_indent(fence, '> ')}\n> -->\n"),
        ("doc.md", f"Text.\n\n<!-- a --!>\n{fence}\n-->\n"),
        ("doc.md", f"Text.\n\n<!--\n{pre}\n-->\n"),
        ("doc.md", f"Text.\n\n<!--\n\n    {BAD}\n\n-->\n"),
        ("doc.md", f"<div>\n<!--\n{fence}\n-->\n</div>\n"),
        ("page.html", f"<p>Text.\n<!--\n{pre}\n-->\n"),
        ("doc.md", f'<!--\n<pre class="language-vera">{BAD}</pre>\n-->\n'),
        ("page.html", f'<!--\n<pre class="language-vera">{BAD}</pre>\n-->\n'),
        ("doc.md", f'<!-- vera:template name="t" sample="1"\n{fence}\n-->\n'),
    ):
        path = tmp_path / name
        path.write_text(text, encoding="utf-8")
        assert any("comment" in why for why in READER.refused_blocks(path)), text


def test_repro_a_tag_the_reader_did_not_read_is_refused(tmp_path: Path) -> None:
    """Whatever kind of text hides it, at the line it is on."""
    pre = f'<pre class="language-vera">{BAD}</pre>'
    for name, text, line in (
        ("doc.md", f"Text.\n\n<?\n{pre}\n?>\n", 4),
        ("doc.md", f"Text.\n\n<![CDATA[\n{pre}\n]]>\n", 4),
        ("doc.md", f"Text.\n\n<!DOCTYPE\n{pre}\n>\n", 4),
        ("doc.md", f"Text.\n\n<div\ntitle='{pre}'>x</div>\n", 4),
        ("page.html", f"<p>Text.\n<script>\n<!--\n{pre}\n-->\n</script>\n", 4),
        ("page.html", f"<p>Text.\n</ {pre}\n", 2),
        ("page.html", f"<p title='<PRE>{BAD}</PRE>'>Text.\n", 1),
        ("page.html", f"<p title='<pre>{BAD}'>Text.\n", 1),
        ("page.html", f"<p title='<b>'>x</p>\n<p title='{pre}'>y</p>\n", 2),
        ("page.html", f"<!--\n{pre}\n-->\n<!-- render_lists:begin a -->\n", 2),
        ("page.html", "<script>\n'<b>'\n<!-- vera:template name=\"t\" sample=\"1\"\n"
         f"{pre}\n-->\n</script>\n", 4),
        ("page.html", f"<p>Text.\n<!--\n<b>x</b> <i\ntitle='{pre}'>x</i>\n-->\n", 4),
    ):
        path = tmp_path / name
        path.write_text(text, encoding="utf-8")
        refused = READER.refused_blocks(path)
        assert [why.split(":")[0] for why in refused] == [f"line {line}"], (text, refused)
    path = tmp_path / "doc.md"
    path.write_text(f"Text.\n\n<!--\n<?\n{pre}\n?>\n-->\n", encoding="utf-8")
    assert READER.refused_blocks(path)


def test_repro_nothing_in_a_pre_is_dropped(tmp_path: Path) -> None:
    """A line of a program that the reader left out of the block, so that the
    rest of it passed every stage."""
    path = tmp_path / "page.html"
    below = GOOD.count("\n") + 3
    for text, line in (
        (f'<pre class="language-vera">\n{GOOD}\n-- <i title="a > {BAD}"></i>\n</pre>\n', below),
        (f'<pre class="language-vera">\n{GOOD}\n</ and then\n{BAD}\n</pre>\n</pre>\n', below),
        (f'<pre class="language-text">\none <i title="a > {BAD}">two</i>\n</pre>\n', 2),
        (f'<pre class="language-text">\n<![CDATA[\n{BAD}\n</pre>\n<p>Text.\n</pre>\n', 2),
        (f'<pre class="language-text">\none </ two\n{BAD}\n</pre>\n</pre>\n', 2),
        (f'<pre class="language-text">\none <?\n{BAD}\n</pre>\n</pre>\n', 2),
        (f'<pre class="language-vera">\n-- one <i title="a > {BAD}">two</i>\n</pre>\n', 2),
        ('<pre class="language-text">\none</>\n</pre>\n', 2),
        (f'<pre class="language-text">\none\n</pre {BAD}>\n', 3),
    ):
        path.write_text(text, encoding="utf-8")
        refused = READER.refused_blocks(path)
        assert any(why.startswith(f"line {line}: ") for why in refused), (text, refused)


def test_a_pre_holds_text_and_spans(tmp_path: Path) -> None:
    path = tmp_path / "page.html"
    path.write_text(
        '<pre class="language-text">1 &lt; 2 -> &lt;IO&gt; & <span class="kw">a</span> '
        '<span class="err-head">b\n<span class="k">c</span></span></pre>\n',
        encoding="utf-8")
    ((block,), problems) = READER.scan_html(path)
    assert (block.content, problems) == ("1 < 2 -> <IO> & a b\nc", [])


def test_a_part_the_parser_gives_no_position_for_is_refused(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The block is judged by its whole source, whatever the parser says of
    the parts."""
    path = tmp_path / "page.html"
    whole = READER._HtmlReader.updatepos
    for text, skipped in (("one <?x> two", "<?"), ("one <b>two</b>", "<b")):
        path.write_text(f'<pre class="language-text">{text}</pre>\n', encoding="utf-8")

        def skips(self: Any, i: int, j: int, skipped: str = skipped) -> int:
            return j if self.rawdata.startswith(skipped, i) else int(whole(self, i, j))

        monkeypatch.setattr(READER._HtmlReader, "updatepos", skips)
        assert READER.refused_blocks(path), text


def test_a_tag_that_no_reader_reads_is_refused(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The parser may give a tag as text.  Such a tag is refused, and the
    search for the others ends."""
    path = tmp_path / "page.html"
    path.write_text("<p>Text.\n<odd x='1'>\n", encoding="utf-8")
    assert READER.refused_blocks(path) == []
    whole = READER._HtmlReader.parse_starttag

    def as_text(self: Any, i: int) -> int:
        if self.rawdata.startswith("<odd", i):
            return int(self.rawdata.index(">", i)) + 1
        return int(whole(self, i))

    monkeypatch.setattr(READER._HtmlReader, "parse_starttag", as_text)
    assert [why.split(":")[0] for why in READER.refused_blocks(path)] == ["line 2"]


def test_markup_that_hides_no_code_is_not_refused(tmp_path: Path) -> None:
    path = tmp_path / "page.html"
    for text in (
        "<p title='a <b>'>x</p>\n<pre class=\"language-text\">x</pre>\n",
        "<!DOCTYPE html>\n<p title='Array<Int>, a <b>'>x\n",
        "<script>\nif (a < b) { x.innerHTML = '<div>' + y + '</div>'; }\n</script>\n",
        "<!-- a <b>note</b> -->\n<?xml version='1.0'?>\n",
        "<p>the word pre, 1 < 2, &lt;pre>\n",
        '<!-- vera:run fn="main" stdout="<pre>" -->\n<pre class="language-text">x</pre>\n',
    ):
        path.write_text(text, encoding="utf-8")
        assert READER.refused_blocks(path) == [], text


def test_repro_a_marker_is_one_whole_comment(tmp_path: Path) -> None:
    path = tmp_path / "doc.md"
    path.write_text(
        f'<!-- render_lists:begin <pre class="language-vera">{BAD}</pre> -->\n',
        encoding="utf-8")
    assert READER.refused_blocks(path)
    pre = '<pre class="language-text">kept</pre>'
    for text in (
        f"<!-- render_lists:begin a --> {pre} <!-- n -->\n",
        f'<!-- vera:run fn="f" --> {pre} <!-- n -->\n',
        f"<!-- render_lists:begin a b --> {pre}\n",
    ):
        assert pre in READER.strip_annotations(text), text
    for text in ("<!-- render_lists:begin a -->\n", "<!--render_lists:end key-types-->\n"):
        assert READER.strip_annotations(text).strip() == "", text


def test_a_refused_comment_says_where_it_is_and_what_it_holds(tmp_path: Path) -> None:
    path = tmp_path / "doc.md"
    path.write_text("Text.\n\n<!--\n\n[^1]: a note\n-->\n", encoding="utf-8")
    (why,) = READER.refused_blocks(path)
    assert why.startswith("line 3: a comment that holds what the gate refuses outside one, ")
    path.write_text("Text.\n\n<!--\n\n```text\nx\n```\n-->\n", encoding="utf-8")
    assert READER.refused_blocks(path)[0].startswith(
        "line 3: a comment that holds a code block")


def test_a_comment_of_prose_or_a_marker_is_not_refused(tmp_path: Path) -> None:
    path = tmp_path / "doc.md"
    for text in (
        "<!-- a note -->\n", "<!-- a note\n     that goes on -->\n",
        "<!-- one\n\ntwo `x` -->\n", "<!-- a note\n\n    -->\n",
        "<!-- a note\n\n    --!>\n", "text <!-- a note --> text\n",
        '<!-- vera:run fn="main" stdout="``` <pre> $$" -->\n',
        '<!-- vera:template name="t" sample="1"\n    $fence\n-->\n',
        "<!-- render_lists:begin effects -->\n",
    ):
        path.write_text(text, encoding="utf-8")
        assert READER.refused_blocks(path) == [], text
    page = tmp_path / "page.html"  # indentation makes no code in HTML
    page.write_text("<!--\n\n    <p>a note</p>\n-->\n", encoding="utf-8")
    assert READER.refused_blocks(page) == []


def test_every_rule_of_the_parser_has_a_handler() -> None:
    """The rules by name, so one the parser gains is a decision made here."""
    rules = READER._PARSER.get_active_rules()
    assert set(rules["block"]) | set(rules["inline"]) == set(READER.HANDLED)
    assert set(rules["inline2"]) == {"balance_pairs", "emphasis", "fragments_join"}
    assert set(rules["core"]) == {"normalize", "block", "inline", "text_join"}


def test_a_token_with_no_handler_fails_the_document(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path,
) -> None:
    path = tmp_path / "doc.md"
    path.write_text("some text\n\n---\n", encoding="utf-8")
    assert READER.refused_blocks(path) == []
    READER._read_markdown.cache_clear()
    monkeypatch.setattr(READER, "_HANDLED_TYPES", READER._HANDLED_TYPES - {"text", "hr"})
    said = READER.refused_blocks(path)
    READER._read_markdown.cache_clear()
    assert any(why.startswith("line 1: ") and "'text' token" in why for why in said)
    assert any(why.startswith("line 3: ") and "'hr' token" in why for why in said)


def test_what_github_reads_otherwise_is_refused(tmp_path: Path) -> None:
    """One document for each difference that can move a block, the words of
    its refusal, and its nearest neighbour, which is read."""
    path = tmp_path / "doc.md"
    fence = "```vera\nx\n```\n"
    for text, words, neighbour in (
        ("a[^1]\n\n[^1]: note\n\n        x\n", "a footnote definition", "a[^1]\n"),
        ("a[^1]\n\n[^1]: two words\n", "a footnote definition", "a[^1]: two words\n"),
        ("[^1]: /url\n", "a footnote definition", "[a]: /url\n"),
        ("$$\nx\n$$\n", "a formula", "`$$`\n"),
        ("a $`x`$ b\n", "a formula", "a $ `x` $5 b\n"),
        ("> [!NOTE]\n>     x\n", "an alert", "> [!NOTE]\n>\n> ```vera\n> x\n> ```\n"),
        ("---\na: |\n  ```vera\n  x\n  ```\n---\n", "front matter", f"---\na: b\n---\n{fence}"),
        ("a\u00a0b\n", "a white-space character", "a b\n"),
        ("a\rb\n", "a carriage return with no line feed", "a\r\nb\r\n"),
        (f"<div>\n{fence}</div>\n", "a fence inside an HTML block",
         f"<div>\n\n{fence}\n</div>\n"),
        ("```text\n```vera\nx\n```\n", "holds the opening of another",
         "````text\n```vera\nx\n```\n````\n"),
        ("a <!-- <b> --> b\n", "markup inside a comment", "a <!-- b --> b\n"),
        ('<script>\n<pre class="language-text">x</pre>\n</script>\n',
         "depends on whether", '<div>\n<pre class="language-text">x</pre>\n</div>\n'),
    ):
        path.write_bytes(text.encode())
        said = READER.refused_blocks(path)
        assert any(words in why for why in said), (text, said)
        path.write_bytes(neighbour.encode())
        assert READER.refused_blocks(path) == [], neighbour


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
            assert _on(said, range(3, 5)), said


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
    """Under a comment, an underline and a rule it is code;
    under text it is the text's."""
    for above in ("<!-- x -->", "Title\n===", "Title\n---", "***", "# Title"):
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
        ("deep.md", f"```text\n1\n    ```\n{BAD}\n", "unterminated code fence"),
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


def test_a_line_left_of_its_list_item_ends_the_items_fence(
    workspace: Any, tmp_path: Path,
) -> None:
    """A blank line does not, and a fence outside the items holds either."""
    items = "- one\n  - two\n\nout of both\n\n"
    fence = "  ```text\n  a\n\n   b\n  ```\n"
    assert _silent(workspace, tmp_path, items + fence)
    assert _silent(workspace, tmp_path, "- one\n\n" + fence + "\nout\n\n```text\nc\n```\n")
    left = fence.replace("  a\n", "  a\n b\n")
    assert _silent(workspace, tmp_path, items + left)
    assert not _silent(workspace, tmp_path, "- one\n\n" + left)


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
        "| a | b |\n|---|---|\n| ` | <pre> ` |\n", "a ` | `<pre>` b\n", '<a href="`"> <pre> `</a>\n',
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
    (tmp_path / "guide.md").write_text("> text\n\n    x\n", encoding="utf-8")
    errors = GATE.check_coverage(tmp_path, ["gated.md"], {}, ["gated.md", "guide.md"])
    assert errors and all(e.startswith("guide.md line") for e in errors)


def write_verdicts() -> None:
    """Ask pandoc about every document of the generator."""
    assert shutil.which("pandoc"), "pandoc is not installed"
    documents = [(g, n, text) for g, group in GENERATED.items() for n, text in group.items()]
    with ThreadPoolExecutor(2) as pool:
        shown = list(pool.map(lambda d: _pandoc_shows_code(d[2]), documents))
    verdicts: dict[str, list[str]] = {group: [] for group in GENERATED}
    for (group, name, _text), code in zip(documents, shown, strict=True):
        if code:
            verdicts[group].append(name)
    VERDICTS.write_text(
        json.dumps({g: " ".join(names) for g, names in verdicts.items()}, indent=1) + "\n",
        encoding="utf-8")
    print(f"{len(documents)} documents, {sum(shown)} with the line in a code block")


def write_what_main_saw(tree: Path) -> None:
    """Ask the reader of *tree*, a checkout of main at 1cc152c0."""
    sys.path.insert(0, str(tree / "scripts"))
    for name in ("doc_annotations", "check_doc_examples"):
        sys.modules.pop(name, None)
    import doc_annotations as main
    assert Path(main.__file__).is_relative_to(tree)
    seen = {}
    with tempfile.TemporaryDirectory() as directory:
        for region, documents in REGION_DOCUMENTS.items():
            names = []
            for name, text in documents.items():
                path = Path(directory) / name
                path.write_text(text, encoding="utf-8")
                if _is_seen(main, path):
                    names.append(name)
            seen[region] = " ".join(names)
    SEEN_BY_MAIN.write_text(json.dumps(seen, indent=1) + "\n", encoding="utf-8")
    print(f"{sum(map(len, REGION_DOCUMENTS.values()))} documents, "
          f"{sum(len(names.split()) for names in seen.values())} seen")


if __name__ == "__main__":
    if len(sys.argv) > 1:
        write_what_main_saw(Path(sys.argv[1]).resolve())
    else:
        write_verdicts()
