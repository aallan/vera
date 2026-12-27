"""Class instrument: a rendered Markdown block reads back as itself (#1731,
spec §9.7.3).

The class is every block a program can build on which the text `md_render`
writes is one `md_parse` reads as another block: where the renderer's
fences, separators, indents and escapes and the parser's rules disagree.
The property is `md_parse(md_render(b)) == b`, and each cell is a built
block it is asked of, on the native runtime, in Node and as a WASI 0.2
component.  The cells are the products of the parts those rules read:

* **siblings**: every block with every block after it, in a document, a
  quote, a list item and the tenth item of an ordered list;
* **places**: every block alone inside every container inside every
  container;
* **fences**: a code block holding a run of zero to five backticks or
  tildes, at the start of a line, indented, inside a line and at its end,
  under a tag that holds a backtick, a tilde, both or neither, in each
  place;
* **spans**: a code span holding a run of zero to five backticks at its
  start, middle and end, first in a line and after text, in a paragraph, a
  heading, a cell and an item;
* **markers**: the first, ninth, tenth, eleventh, ninety-ninth and
  hundredth item of a list, each over more than one line;
* **cells**: a `|` and a `\\` in every position of a cell's text, and a `|`
  in each inline that holds a text, in the header and in a body row.

A tree goes to the driver as JSON and is built there from the constructors,
so no tree is one the parser made, and the driver is one small program
however many cells there are.  The rendering is also held to the oracle's
(`tests/md_spec_oracle.py`), so a change that reads back but writes another
text shows.

The shapes spec §9.7.3 leaves outside the property are not cells here;
`tests/test_markdown_in_module_1731.py` pins each by name.
"""

from __future__ import annotations

import base64
import functools
import itertools
import json
from pathlib import Path

import pytest

from tests import md_spec_oracle as oracle
from tests import pipeline
from tests.test_markdown_in_module_1731 import (
    SHOW, _b64, _compiled, _decode, _hosts, _stdin,
)

pytestmark = pytest.mark.matrix(decides=[
    "vera/library/markdown.vera",
])

# ---------------------------------------------------------------------------
# The driver: a tree in as JSON, its report out
# ---------------------------------------------------------------------------

_BUILD = """
private fn part(@Json, @Nat -> @Json)
  requires(true)
  ensures(true)
  effects(pure)
{
  match json_array_get(@Json.0, @Nat.0) {
    Some(@Json) -> @Json.0,
    None -> JNull
  }
}

private fn word(@Json, @Nat -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  match part(@Json.0, @Nat.0) {
    JString(@String) -> @String.0,
    _ -> "?"
  }
}

private fn inline(@Json -> @MdInline)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  let @String = word(@Json.0, 0);
  if @String.0 == "text" then {
    MdText(word(@Json.0, 1))
  } else {
    if @String.0 == "code" then {
      MdCode(word(@Json.0, 1))
    } else {
      if @String.0 == "emph" then {
        MdEmph(inlines(part(@Json.0, 1), []))
      } else {
        if @String.0 == "strong" then {
          MdStrong(inlines(part(@Json.0, 1), []))
        } else {
          if @String.0 == "link" then {
            MdLink(inlines(part(@Json.0, 1), []), word(@Json.0, 2))
          } else {
            MdImage(word(@Json.0, 1), word(@Json.0, 2))
          }
        }
      }
    }
  }
}

private fn inlines(@Json, @Array<MdInline> -> @Array<MdInline>)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  if array_length(@Array<MdInline>.0) < json_array_length(@Json.0) then {
    inlines(@Json.0, array_append(@Array<MdInline>.0, inline(part(@Json.0, array_length(@Array<MdInline>.0)))))
  } else {
    @Array<MdInline>.0
  }
}

private fn cells(@Json, @Array<Array<MdInline>> -> @Array<Array<MdInline>>)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  if array_length(@Array<Array<MdInline>>.0) < json_array_length(@Json.0) then {
    cells(@Json.0, array_append(@Array<Array<MdInline>>.0, inlines(part(@Json.0, array_length(@Array<Array<MdInline>>.0)), [])))
  } else {
    @Array<Array<MdInline>>.0
  }
}

private fn rows(@Json, @Array<Array<Array<MdInline>>> -> @Array<Array<Array<MdInline>>>)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  if array_length(@Array<Array<Array<MdInline>>>.0) < json_array_length(@Json.0) then {
    rows(@Json.0, array_append(@Array<Array<Array<MdInline>>>.0, cells(part(@Json.0, array_length(@Array<Array<Array<MdInline>>>.0)), [])))
  } else {
    @Array<Array<Array<MdInline>>>.0
  }
}

private fn blocks(@Json, @Array<MdBlock> -> @Array<MdBlock>)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  if array_length(@Array<MdBlock>.0) < json_array_length(@Json.0) then {
    blocks(@Json.0, array_append(@Array<MdBlock>.0, block(part(@Json.0, array_length(@Array<MdBlock>.0)))))
  } else {
    @Array<MdBlock>.0
  }
}

private fn items(@Json, @Array<Array<MdBlock>> -> @Array<Array<MdBlock>>)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  if array_length(@Array<Array<MdBlock>>.0) < json_array_length(@Json.0) then {
    items(@Json.0, array_append(@Array<Array<MdBlock>>.0, blocks(part(@Json.0, array_length(@Array<Array<MdBlock>>.0)), [])))
  } else {
    @Array<Array<MdBlock>>.0
  }
}

private fn block(@Json -> @MdBlock)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  let @String = word(@Json.0, 0);
  if @String.0 == "para" then {
    MdParagraph(inlines(part(@Json.0, 1), []))
  } else {
    if @String.0 == "heading" then {
      MdHeading(string_length(word(@Json.0, 1)), inlines(part(@Json.0, 2), []))
    } else {
      if @String.0 == "codeblock" then {
        MdCodeBlock(word(@Json.0, 1), word(@Json.0, 2))
      } else {
        if @String.0 == "quote" then {
          MdBlockQuote(blocks(part(@Json.0, 1), []))
        } else {
          if @String.0 == "list" then {
            MdList(word(@Json.0, 1) == "ordered", items(part(@Json.0, 2), []))
          } else {
            if @String.0 == "table" then {
              MdTable(rows(part(@Json.0, 1), []))
            } else {
              if @String.0 == "break" then {
                MdThematicBreak()
              } else {
                MdDocument(blocks(part(@Json.0, 1), []))
              }
            }
          }
        }
      }
    }
  }
}

-- The tree, its rendering, and the tree the rendering reads back as.
private fn back(@MdBlock -> @String)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  let @String = md_render(@MdBlock.0);
  string_join([base64_encode(s2(@MdBlock.0)), base64_encode(@String.0), base64_encode(reparsed(@String.0))], "\\n")
}

private fn one(@String -> @String)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  match base64_decode(@String.0) {
    Err(@String) -> string_concat("BAD ", @String.0),
    Ok(@String) -> match json_parse(@String.0) {
      Ok(@Json) -> back(block(@Json.0)),
      Err(@String) -> string_concat("BAD ", @String.0)
    }
  }
}

private fn each(@Nat -> @Unit)
  requires(true)
  ensures(true)
  effects(<Diverge, IO>)
{
  if @Nat.0 == 0 then {
    ()
  } else {
    let @String = result_unwrap_or(IO.read_line(()), "");
    IO.print(string_concat(base64_encode(one(@String.0)), "\\n"));
    each(@Nat.0 - 1)
  }
}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<Diverge, IO>)
{
  match parse_nat(result_unwrap_or(IO.read_line(()), "")) {
    Ok(@Nat) -> each(@Nat.0),
    Err(@String) -> IO.print("bad count\\n")
  }
}
"""

_PROGRAM = SHOW + _BUILD


def _json(node: oracle.Node) -> list:
    """*node* as the driver reads it: a heading's level a run of `#`, a
    list's kind a word."""
    tag = node[0]
    if tag == "heading":
        return [tag, "#" * node[1], [_json(n) for n in node[2]]]
    if tag == "list":
        return [tag, "ordered" if node[1] else "unordered",
                [[_json(b) for b in item] for item in node[2]]]
    if tag == "table":
        return [tag, [[[_json(n) for n in cell] for cell in row] for row in node[1]]]
    if tag in ("doc", "quote", "para", "emph", "strong"):
        return [tag, [_json(n) for n in node[1]]]
    if tag == "link":
        return [tag, [_json(n) for n in node[1]], node[2]]
    return list(node)


def _line(tree: oracle.Node) -> str:
    return json.dumps(_json(tree), ensure_ascii=False)


# ---------------------------------------------------------------------------
# The cells
# ---------------------------------------------------------------------------

def _t(text: str) -> oracle.Node:
    return ("text", text)


def _p(text: str) -> oracle.Node:
    return ("para", [_t(text)])


#: One of each block and of each form a rule treats apart.
_BLOCKS: dict[str, oracle.Node] = {
    "para": _p("p"),
    "span-para": ("para", [("code", "a``b")]),
    "heading": ("heading", 2, [_t("h")]),
    "code": ("codeblock", "py", "x\n  y"),
    "code-blank-lines": ("codeblock", "", "\nx\n\n y\n"),
    "code-fence": ("codeblock", "", "a\n```\nb"),
    "code-empty": ("codeblock", "", ""),
    "break": ("break",),
    "quote": ("quote", [_p("q"), _p("r")]),
    "quote-empty": ("quote", []),
    "table": ("table", [[[_t("a|b")], [_t("c")]], [[_t("d")], [_t("e")]]]),
    "bullets": ("list", False, [[_p("i")], [_p("j"), _p("k")]]),
    "bullets-empty": ("list", False, [[], []]),
    "numbers": ("list", True, [[_p("m")], [("codeblock", "", "n\no")]]),
    "numbers-ten": ("list", True, [[_p("s")]] * 9 + [[_p("t"), _p("u")]]),
}


def _tenth(children: list[oracle.Node]) -> oracle.Node:
    return ("list", True, [[_p("z")]] * 9 + [children])


#: Every container a block is written in, by the children it is given.
_CONTAINERS = {
    "quote": lambda c: ("quote", c),
    "item": lambda c: ("list", False, [c, [_p("z")]]),
    "number": lambda c: ("list", True, [c, [_p("z")]]),
    "tenth": _tenth,
}


def _merge(a: oracle.Node, b: oracle.Node) -> bool:
    """"two lists of one kind side by side, which read back as one list":
    outside the property."""
    return a[0] == b[0] == "list" and a[1] == b[1]


def _siblings() -> dict[str, oracle.Node]:
    places = {"doc": lambda c: ("doc", c),
              **{n: (lambda c, f=f: ("doc", [f(c)])) for n, f in _CONTAINERS.items()}}
    return {f"siblings-{place}-{a}-{b}": wrap([_BLOCKS[a], _BLOCKS[b]])
            for (place, wrap), a, b in itertools.product(places.items(), _BLOCKS, _BLOCKS)
            if not _merge(_BLOCKS[a], _BLOCKS[b])}


def _places() -> dict[str, oracle.Node]:
    return {f"place-{outer}-{inner}-{name}":
            ("doc", [_CONTAINERS[outer]([_CONTAINERS[inner]([block])])])
            for outer, inner, (name, block)
            in itertools.product(_CONTAINERS, _CONTAINERS, _BLOCKS.items())}


#: Where a run stands in a code block's text.
_RUN_AT = {"alone": "{}", "line": "a\n{}\nb", "indented": "a\n  {}\nb",
           "inside": "a {} b", "end": "a\nb{}", "tagged": "{}x\nb"}
_TAGS = {"none": "", "word": "py", "backtick": "a`b", "tilde": "~a", "both": "~`~~~"}


def _fences() -> dict[str, oracle.Node]:
    places = {"doc": lambda c: ("doc", c), "quote": lambda c: ("doc", [("quote", c)]),
              "tenth": lambda c: ("doc", [_tenth(c)])}
    return {f"fence-{place}-{at}-{mark}-{n}-{tag}":
            wrap([("codeblock", _TAGS[tag], _RUN_AT[at].format(ch * n))])
            for (place, wrap), at, (mark, ch), n, tag
            in itertools.product(places.items(), _RUN_AT, (("ticks", "`"), ("tildes", "~")),
                                 range(6), _TAGS)}


def _spans() -> dict[str, oracle.Node]:
    holds = {"start": "{}a", "middle": "a{}b", "end": "a{}", "alone": "{}"}
    leads = {"first": [], "after-text": [_t("w ")]}
    places = {
        "para": lambda c: ("doc", [("para", c)]),
        "heading": lambda c: ("doc", [("heading", 1, c)]),
        "header-cell": lambda c: ("doc", [("table", [[c]])]),
        "body-cell": lambda c: ("doc", [("table", [[[_t("h")]], [c]])]),
        "item": lambda c: ("doc", [("list", False, [[("para", c)]])]),
    }
    return {f"span-{place}-{lead}-{hold}-{n}":
            wrap([*leads[lead], ("code", holds[hold].format("`" * n))])
            for (place, wrap), lead, hold, n
            in itertools.product(places.items(), leads, holds, range(6))
            # "an empty code span" is outside the property.
            if holds[hold].format("`" * n)}


def _markers() -> dict[str, oracle.Node]:
    bodies = {"two-paragraphs": [_p("a"), _p("b")],
              "code": [("codeblock", "", "x\n\n  y")],
              "nested-list": [_p("a"), ("list", True, [[_p("b"), _p("c")]])],
              "quote": [("quote", [_p("a"), _p("b")])]}
    return {f"marker-{kind}-{n}-{body}":
            ("doc", [("list", ordered, [[_p("z")]] * (n - 1) + [bodies[body]] + [[_p("z")]])])
            for (kind, ordered), n, body in itertools.product(
                (("bullet", False), ("number", True)), (1, 9, 10, 11, 99, 100), bodies)}


def _table_cells() -> dict[str, oracle.Node]:
    # Every text of up to four characters over the two the rule reads and a
    # letter; none is whitespace, which a cell's trim removes.
    texts = ["".join(t) for n in range(1, 5) for t in itertools.product("|\\a", repeat=n)]
    contents = {f"text-{t}": [_t(t)] for t in texts}
    contents |= {
        "code": [("code", "a|b")], "code-backslash": [("code", "a\\|")],
        "emph": [("emph", [_t("a|b")])], "strong": [("strong", [_t("|")])],
        "link": [("link", [_t("a|b")], "u|v")], "image": [("image", "a|", "|s")],
    }
    places = {"header": lambda c: [[c, [_t("k")]], [[_t("l")], [_t("m")]]],
              "header-last": lambda c: [[[_t("k")], c], [[_t("l")], [_t("m")]]],
              "body": lambda c: [[[_t("k")], [_t("l")]], [c, [_t("m")]]],
              "body-last": lambda c: [[[_t("k")], [_t("l")]], [[_t("m")], c]]}
    return {f"cell-{place}-{name}": ("doc", [("table", wrap(content))])
            for (place, wrap), (name, content)
            in itertools.product(places.items(), contents.items())}


@functools.cache
def _cells() -> dict[str, oracle.Node]:
    return {**_siblings(), **_places(), **_fences(), **_spans(), **_markers(),
            **_table_cells()}


# ---------------------------------------------------------------------------
# The property
# ---------------------------------------------------------------------------

@pytest.fixture(scope="module")
def outputs(tmp_path_factory: pytest.TempPathFactory) -> dict[str, dict[str, str]]:
    names = sorted(_cells())
    lines = [_line(_cells()[n]) for n in names]
    hosts = _hosts(_PROGRAM, "md_back.vera", _stdin(lines), len(lines),
                   Path(str(tmp_path_factory.mktemp("md_back"))))
    return {name: {host: out[i] for host, out in hosts.items()}
            for i, name in enumerate(names)}


@pytest.mark.parametrize("cell", sorted(_cells()))
def test_cell_reads_back(cell: str, outputs: dict[str, dict[str, str]]) -> None:
    """`md_parse(md_render(b)) == b` on every runtime, and the rendering is
    the one the spec's rules give."""
    tree = _cells()[cell]
    shown = _b64(oracle.show(tree))
    assert set(outputs[cell]) >= {"native", "wasi"}
    for host, out in outputs[cell].items():
        built, rendered, back = out.split("\n")
        assert built == shown, (cell, host, "the driver built another tree")
        text = base64.b64decode(rendered).decode("utf-8")
        assert back == shown, (cell, host, text, base64.b64decode(back).decode("utf-8"))
        assert text == oracle.render(tree), (cell, host)


# ---------------------------------------------------------------------------
# The five reported shapes, each with the text the spec's rules give it,
# written here by hand
# ---------------------------------------------------------------------------

def _reads_back(tree: oracle.Node, text: str) -> None:
    ran = pipeline.run(_compiled(_PROGRAM, "md_back.vera"),
                       stdin=_stdin([_line(tree)]), budget_s=300).execution
    built, rendered, back = _decode(ran.stdout, 1)[0].split("\n")
    assert base64.b64decode(rendered).decode("utf-8") == text
    assert base64.b64decode(back).decode("utf-8") == base64.b64decode(built).decode("utf-8")


def test_repro_a_paragraph_opening_with_a_long_span() -> None:
    """The line is not a fence opener: one of backticks holds no other."""
    _reads_back(("doc", [("para", [("code", "a``b")])]), "```a``b```")


def test_repro_a_code_block_holding_a_fence() -> None:
    _reads_back(("doc", [("codeblock", "", "a\n```\nb")]), "````\na\n```\nb\n````")


def test_repro_an_item_holding_two_paragraphs() -> None:
    _reads_back(("doc", [("list", False, [[_p("a"), _p("b")]])]), "- a\n\n  b")


def test_repro_a_tenth_item_over_two_lines() -> None:
    _reads_back(("doc", [_tenth([("codeblock", "", "x\ny")])]),
                "".join(f"{n}. z\n" for n in range(1, 10))
                + "10. ```\n    x\n    y\n    ```")


def test_repro_a_cell_holding_a_pipe() -> None:
    _reads_back(("doc", [("table", [[[_t("a|b")]]])]), "| a\\|b |\n| --- |")


def test_repro_a_child_that_writes_nothing_leaves_no_separator() -> None:
    """"A container with nothing to render at all contributes no lines and
    no separator", the last child of an item too: the separator owed before
    it is not written before the next item."""
    tree = ("doc", [("list", False, [[_p("a"), ("list", True, [])], [_p("b")]])])
    ran = pipeline.run(_compiled(_PROGRAM, "md_back.vera"),
                       stdin=_stdin([_line(tree)]), budget_s=300).execution
    rendered = _decode(ran.stdout, 1)[0].split("\n")[1]
    assert base64.b64decode(rendered).decode("utf-8") == "- a\n- b"
