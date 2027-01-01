"""A <pre> has one written form, from the "<" of its opening tag to the ">" of
its end tag, and `_judge_source` in scripts/doc_annotations.py alone holds it to
that form (#2135).

The class instrument is a generator.  It puts each construct of HTML at each
place of a page that holds a block: before the block, in its opening tag, in its
text, in its end tag and after it.  Every slot of the page holds a mark of its
own, which names the place.  A reader who knows of tags only that a block goes
from its opening to the next "</pre>", as an agent who reads the file does, has
some of the marks in the block.  Each of those must be in a block the gate
reads, or the page must be refused.
"""

from __future__ import annotations

import html
import itertools
import random
import re
from collections import Counter
from collections.abc import Iterator
from pathlib import Path
from typing import Any

import pytest

from tests.doc_fences import READER
from tests.test_doc_fences_2135 import GATE, ROOT

pytestmark = pytest.mark.matrix(decides=["scripts/doc_annotations.py"])

GOOD = """private fn one(@Unit -> @Int)
  requires(true)
  ensures(@Int.result == 1)
  effects(pure)
{
  1
}"""

# ---------------------------------------------------------------------------
# The generator
# ---------------------------------------------------------------------------

# Every "@" becomes a mark.
CONSTRUCTS = (
    # What a parser gives no element for.
    "<!-- @ -->", "<!--@", "<!-->@-->", "<!--@--!>", "</ @>", "</ @", "</>@", "</@>",
    "<!@>", "<!@", "<!DOCTYPE @>", "<?@>", "<?@", "<![CDATA[@]]>", "<![CDATA[@", "<![if @]>",
    # Tags that style, in each spelling.
    '<span class="kw">@</span>', '<span class="kw" title="a > @">@</span>',
    '<i title="a > @">@</i>', "<i title='a > @'>@</i>", '<i title="a < @">@</i>',
    '<i title="@">@</i>', "<i title=@>@</i>", "<i @>@</i>", "<i>@</i @>", "<i>@</i\n>",
    '<i\ntitle="@"\n>@</i>', "<I>@</I>", "<i/>@", '<i title="@', "<i title='@", "<i @", "</i",
    '<i title="a""@">@</i>', '<i ="@">@</i>', '<i title = "@">@</i>', "<i <b>@</b>",
    "<<i>@</i>", "<i>>@</i>", "<b><i>@</b></i>", "<i:x @>@", "<\u00e9 @>@",
    # The ends of a block, and blocks in it.
    "</pre>@", "</pre >@", "</PRE>@", "</pre\n>@", "</pre\t>@", "</pre/>@", "</pre @>@", "</pre",
    "</pre></pre>@", "<pre>@</pre>", '<pre class="language-text">@</pre>', "<PRE>@", "<pre @>@",
    # Other elements.
    "<br>@", "<br/>@", "<p>@</p>", "</p>@", "<code>@</code>", "<code>@\n@</code>", "<code>@",
    "<samp>@</samp>", "<template>@</template>", "<script>@</script>", "<script>@",
    "<style>@</style>", "<title>@</title>", "<textarea>@</textarea>", "<textarea>@",
    "<xmp>@</xmp>", "<svg>@</svg>", "<math>@</math>", "<plaintext>@",
    # Text.
    "@", "<", "< @", "<@", "<3 @", "a<b @", "a > @", "&", "&@", "&lt;@&gt;", "&lt@", "&#60;@",
    "&#x3c;@>", "&amp;lt;@", "&#0;@", "&lt;!-- @ --&gt;", '"@', "'@", '">@', "]]>@", "-->@",
    "\0@", "\f@", "\r\n@", "\r@", "\t@", "\n@", "\n\n@\n", "\u00a0@", "\u2028@", "```@",
    "\n```vera\n@\n```\n", "\n~~~\n@\n~~~\n",
)
OPENING = '<pre class="language-text">'
OPENINGS = (
    OPENING, "<pre class='language-text'>", "<pre class=language-text>",
    '<PRE class="language-text">', '<pre\nclass="language-text">', '<pre  class="language-text">',
    '<pre class="language-text" >', '<pre class="language-text"/>', '<pre class="mono language-text">',
    '<pre class="language-text" title="a > @">', '<pre title=\'a > @\' class="language-text">',
    '<pre class="language-text" title="<@">', '<pre class="language-text" @>', "<pre>",
)
# Where a construct goes in an opening tag, an end tag, and a text.
IN_AN_OPENING = (
    '<pre{}class="language-text">', '<pre {} class="language-text">',
    '<pre class="language-text"{}>', '<pre class="language-text" {}>',
    '<pre class="language-text" title="{}">', "<pre title='{}' class=\"language-text\">",
    '<pre class="language-text" title={}>', '<pre class="language-text{}">',
)
IN_AN_END = ("</pre{}>", "</pre {}>", "</pre{}", "</PRE{}>", "</{}pre>", "<{}/pre>", "</pr{}e>")
IN_A_TEXT = ("{}", "@{}@", "@\n{}\n@", "{} @\n@", "@\n@ {}")
ENDS = (
    "</pre>", "</pre >", "</PRE>", "</pre\n>", "</pre @>", "</pre", "",
    "</pre></pre>", "</PRE><pre>",
)
# What stands below the block: another end is what a careless reader stops at.
BELOW = ("\n", "\n@\n</pre>\n", "\n<p>@</p>\n<pre class=\"language-text\">@</pre>\n")
# Plain names: pytest must find a test again by its id, whatever the construct.
_IDS = [f"{n}-{re.sub(r'[^a-zA-Z]+', '-', text).strip('-')}" for n, text in enumerate(CONSTRUCTS)]
PLACES = ("before", "opening", "text", "end", "after")

# A page: what stands before the block, its opening tag, its text, its end tag
# and what is after it.
Page = tuple[str, str, str, str, str]


def _pages(construct: str, place: str) -> Iterator[Page]:
    # Not str.format: a construct may hold a brace.
    def within(forms: tuple[str, ...]) -> list[str]:
        return [form.replace("{}", construct) for form in forms]

    if place == "before":
        for join, opening, end in itertools.product(("", " ", "\n", "\n\n"), OPENINGS[:4], ENDS):
            yield construct + join, opening, "@ a\n@", end, "\n"
    elif place == "opening":
        for opening, end, below in itertools.product(within(IN_AN_OPENING), ENDS, BELOW):
            yield "", opening, "@ a\n@", end, below
    elif place == "text":
        for opening, text, end in itertools.product(OPENINGS, within(IN_A_TEXT), ENDS[:7]):
            yield "", opening, text, end, "\n"
    elif place == "end":
        for opening, end, below in itertools.product(OPENINGS[:4], within(IN_AN_END), BELOW):
            yield "", opening, "@ a\n@", end, below
    else:
        for opening, end, below in itertools.product(OPENINGS[:4], ENDS, BELOW):
            yield "", opening, "@ a\n@", end + construct, below


def _random_page(rng: random.Random, name: str) -> Page:
    """Constructs at every place of one page at once.  In Markdown the block
    opens on a line of its own: beside text, a "<pre" that is not a whole tag
    is text of the paragraph by CommonMark, and opens nothing."""
    def some(most: int) -> str:
        return "".join(
            rng.choice(("@", " @", "\n@", "@\n", "")) + rng.choice(CONSTRUCTS)
            for _ in range(rng.randint(0, most)))

    def one(plain: tuple[str, ...], forms: tuple[str, ...]) -> str:
        return rng.choice(plain) if rng.random() < 0.7 else (
            rng.choice(forms).replace("{}", rng.choice(CONSTRUCTS)))

    return (
        some(1) + ("\n" if name == "doc.md" else ""), one((OPENING, *OPENINGS), IN_AN_OPENING), "@" + some(3),
        one(("</pre>", *ENDS), IN_AN_END), some(1) + rng.choice(BELOW))


def _marked(page: Page) -> Page:
    """*page* with each "@" a mark: the name of its place and a number."""
    count = itertools.count()
    before, opening, text, end, after = (
        re.sub("@", lambda _: f"{place}{next(count)};", part)
        for place, part in zip(PLACES, page, strict=True))
    return before, opening, text, end, after


_MARK_RE = re.compile(rf"({'|'.join(PLACES)})\d+;")


def _marks(text: str) -> set[str]:
    return {m.group() for m in _MARK_RE.finditer(text)}


def _look(path: Path, page: Page) -> tuple[set[str], set[str], bool]:
    """The marks an agent sees in the block, those in the blocks the gate
    reads, and whether the gate refuses the page."""
    text = "".join(page)
    path.write_bytes(text.encode())
    blocks, problems = (READER.scan_html if path.suffix == ".html" else READER.scan_markdown)(path)
    # In HTML a tag's name goes on to the next white space, "/" or ">", so
    # "<pre&lt;>" and the like open another element, which is no block.
    opens = page[1][4] in " \t\n\f\r/>"
    seen = _marks("".join(page[1:]).split("</pre>")[0]) if opens else set()
    return seen, set().union(*(_marks(b.content) for b in blocks)), bool(problems)


def lost(path: Path, pages: Iterator[Page]) -> tuple[Counter[str], dict[str, str]]:
    """How many marks of each place are in no block of a page that is not
    refused, with a page for each, and how many pages were read and refused."""
    count: Counter[str] = Counter({place: 0 for place in PLACES})
    shown = {}
    for page in map(_marked, pages):
        seen, held, refused = _look(path, page)
        count["pages"] += 1
        count["refused" if refused else "read"] += 1
        if refused:
            continue
        for mark in seen - held:
            place = _MARK_RE.fullmatch(mark)
            assert place is not None
            count[place[1]] += 1
            shown[place[1]] = "".join(page)
    return count, shown


@pytest.mark.parametrize("name", ["page.html", "doc.md"])
@pytest.mark.parametrize("place", PLACES)
@pytest.mark.parametrize("construct", CONSTRUCTS, ids=_IDS)
def test_nothing_in_a_block_is_lost(
    construct: str, place: str, name: str, tmp_path: Path,
) -> None:
    count, shown = lost(tmp_path / name, _pages(construct, place))
    assert count["pages"] >= 80
    assert shown == {}


@pytest.mark.parametrize("name", ["page.html", "doc.md"])
@pytest.mark.parametrize("seed", range(20))
def test_nothing_in_a_random_page_is_lost(seed: int, name: str, tmp_path: Path) -> None:
    rng = random.Random(seed)
    count, shown = lost(tmp_path / name, (_random_page(rng, name) for _ in range(400)))
    assert shown == {}
    assert count["read"] and count["refused"]


@pytest.mark.parametrize("name", ["page.html", "doc.md"])
@pytest.mark.parametrize("seed", range(10))
def test_a_block_in_the_form_is_read_whole(seed: int, name: str, tmp_path: Path) -> None:
    """The form is not refused, and the text of the block is all of its text."""
    rng = random.Random(seed)
    path = tmp_path / name
    for _ in range(100):
        parts = [rng.choice((
            "fn", " ", "\n", "\n\n", "->", "a > b", '"&q="', "``", "~", "&lt;IO&gt;", "&amp;lt;",
            "&#96;&#96;&#96;", "<!-- x -->".replace("<", "&lt;"),
        )) for _ in range(rng.randint(1, 12))]
        if any(run in "".join(parts) for run in ("`" * 3, "~" * 3)):
            continue
        styled = "".join(
            f'<span class="{rng.choice(("kw", "err-head"))}">{part}</span>'
            if rng.random() < 0.4 else part for part in parts)
        lang = rng.choice(sorted(READER.LANGUAGES))
        path.write_text(
            f'Text.\n\n<pre class="language-{lang}">x{styled}</pre>\n', encoding="utf-8")
        ((block,), problems) = READER._scan(path, "a block")
        assert problems == []
        assert (block.line, block.lang) == (3, lang)
        assert block.content == html.unescape("x" + "".join(parts)).strip()


# ---------------------------------------------------------------------------
# The instances, on every pull request
# ---------------------------------------------------------------------------


def _said(tmp_path: Path, text: str, name: str = "page.html") -> list[str]:
    """What the gate itself says of a document."""
    path = tmp_path / name
    path.write_text(text, encoding="utf-8")
    workspace = GATE.Workspace(ROOT, tmp_path)
    found = GATE.collect([GATE.gate_file(ROOT, path, path.name, workspace)])
    return [*found.problems, *found.failures]


def _block(opening: str, end: str = "</pre>") -> str:
    return f"<!DOCTYPE html>\n{opening}\n{GOOD}\n{end}\n"


def test_repro_q1_a_gt_in_a_value_of_the_opening_tag(tmp_path: Path) -> None:
    said = _said(tmp_path, _block(
        '<pre class="language-vera" title="a > private fn broken(@Int">'))
    assert len(said) == 1 and "page.html line 2: " in said[0]
    assert 'write <pre class="language-NAME">' in said[0]


def test_repro_q2_a_gt_in_a_value_in_single_quotes(tmp_path: Path) -> None:
    said = _said(tmp_path, _block(
        "<pre title='a > private fn broken(@Int' class='language-vera'>"))
    assert len(said) == 1 and "page.html line 2: " in said[0]


def test_repro_q3_a_value_over_three_lines(tmp_path: Path) -> None:
    said = _said(tmp_path, _block(
        '<pre class="language-vera" title="a >\nprivate fn broken(@Int\n">'))
    assert len(said) == 1 and "page.html line 2: " in said[0]


def test_repro_q4_a_block_that_is_not_vera(tmp_path: Path) -> None:
    said = _said(tmp_path, (
        '<!DOCTYPE html>\n<pre class="language-text" title="a > private fn broken(@Int">\n'
        "Hello\n</pre>\n"))
    assert len(said) == 1 and "page.html line 2: " in said[0]


def test_repro_r1_an_end_tag_with_a_space(tmp_path: Path) -> None:
    said = _said(tmp_path, _block(
        '<pre class="language-vera">', "</pre >\nprivate fn broken(@Int\n</pre>"))
    assert len(said) == 1 and "page.html line 10: " in said[0]
    assert "then </pre>" in said[0]


def test_repro_r2_an_end_tag_in_upper_case(tmp_path: Path) -> None:
    said = _said(tmp_path, (
        '<!DOCTYPE html>\n<pre class="language-text">\nprivate fn\n</PRE>\n'
        "<p>let @Int = ;</p>\n</pre>\n"))
    assert len(said) == 1 and "page.html line 4: " in said[0]
    assert "then </pre>" in said[0]


def test_repro_a_break_is_told_to_be_a_line_end(tmp_path: Path) -> None:
    (said,) = _said(tmp_path, '<pre class="language-text">\none<br>two</pre>\n')
    assert "page.html line 2: '<br>" in said and "a line end and no <br>" in said


def test_the_form_an_element_is_refused_for(tmp_path: Path) -> None:
    """One source for each thing the form leaves out, and the line it is on."""
    for source, line in (
        ("<pre>x</pre>", 1), ('<pre class="language-">x</pre>', 1),
        ('<pre class="language-Vera">x</pre>', 1), ('<pre class="language-text" id="a">x</pre>', 1),
        ('<pre class="language-text" >x</pre>', 1),
        ('<pre class="language-text">x\n<pre>y</pre>', 2), ('<pre class="language-text">x\n</samp></pre>', 2),
        ('<pre class="language-text">x\n< y</pre>', 2), ('<pre class="language-text">x\n<b>y</b></pre>', 2),
        ('<pre class="language-text">x\n<span class="a b">y</span></pre>', 2),
        ('<pre class="language-text">x\n<span>y</span></pre>', 2),
        ('<pre class="language-text">x\n<span class="k">y</SPAN></pre>', 2),
        ('<pre class="language-text">x\n```vera\ny\n```\n</pre>', 2),
        ('<pre class="language-text">x\n~~~\ny</pre>', 2), ('<pre class="language-text">\nx', 1),
        ("<p>\n<code>x\ny</code>", 2), ("<p>\n<code>x", 2), ("<code>\n</code>", 1),
        ('<code class="language-text">x</code>', 1), ('<code title="a > b">x</code>', 1),
        ("<code>x <b>y</b></code>", 1), ("<code>x</code >", 1), ("<CODE>x</CODE>", 1),
    ):
        path = tmp_path / "page.html"
        path.write_text(source + "\n", encoding="utf-8")
        said = READER.refused_blocks(path)
        assert len(said) == 1 and said[0].startswith(f"line {line}: "), (source, said)
        assert "write <" in said[0] or "unterminated" in said[0], source
    whole = f"{OPENING}x</pre>"
    assert READER._judge_source("pre", whole) == ("text", 0, "")
    assert READER._judge_source("pre", whole + "y")[1] == len(whole)
    assert READER._judge_source("pre", whole + "y")[2]


def test_the_search_for_unread_tags_decides_nothing_in_a_block(tmp_path: Path) -> None:
    """Whatever stands between a judged element's tags, `_unread_code` passes
    over it, and `_judge_source` has the only word."""
    for inside in ("<b", "<i title='<pre>x</pre>'>", "<!-- <pre>x</pre> -->", '<span class="k">x</span>'):
        for tag, opening in (("pre", OPENING), ("code", "<code>")):
            markup = f"<p>a</p>\n{opening}{inside}</{tag}>\n"
            reader = READER._HtmlReader(markup, 1, ())
            assert list(READER._unread_code(markup, 1, reader)) == [], markup
    hidden = "<p title='<pre>x</pre>'>a</p>\n"
    assert list(READER._unread_code(hidden, 1, READER._HtmlReader(hidden, 1, ())))


def test_one_function_decides_what_a_block_holds(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """With `_judge_source` made to accept everything, nothing else in the
    reader refuses a block for its tags or for what is in it."""
    accepts: Any = lambda tag, source: ("text", 0, "")  # noqa: E731
    monkeypatch.setattr(READER, "_judge_source", accepts)
    path = tmp_path / "page.html"
    said = {}
    for construct in CONSTRUCTS:
        if construct.startswith(("<script", "<style", "<title", "<textarea", "<xmp")):
            continue  # a page and GitHub find different ends, which is about where a block is
        for page in ((OPENING, construct, "</pre>"), (f'<pre title="{construct}">', "x", "</pre>"),
                     (OPENING, "x", f"</pre {construct}>")):
            text = "".join(page).replace("@", "x") + "\n"
            path.write_bytes(text.encode())
            if READER.refused_blocks(path):
                said[text] = READER.refused_blocks(path)
    assert said == {}
