"""Class instrument: the HTML readers are the module's own (#1731, spec
§9.7.4).  `tests/test_html_parse_in_module_1731.py` is the parser's, over
the same driver.

The class is every tree and selector on which `html_to_string`,
`html_text` or `html_query` could give a result other than the one spec
§9.7.4 decides, or a different one on one runtime than on another.  The
three are Vera source in `vera/library/html.vera`, sharing one walk
(`vera_html_walk`) that decides document order, so no runtime holds a
reader of its own; the instrument holds the one implementation to the spec
on all three runtimes.

Every cell is a tree and its selectors, handed in on standard input to one
driver program, compiled once and run on the native runtime, in Node (the
browser runtime) and as a WASI 0.2 component.  The driver builds the tree
with the constructors and prints what `html_to_string` and `html_text`
give it and what `html_query` gives each selector; the three outputs are
compared byte for byte with each other and with `tests/html_spec_oracle.py`,
the spec's words in Python.  The cells:

* **serialisation**: each escape in a text, an attribute and a comment;
  every void name with and without children; the raw-text names and their
  case; the attribute order, names a host's object would reorder or lose;
* **queries**: the four compound kinds, chains of one, two and three, the
  match at the node itself, a child, a grandchild through an element that
  does not match, and a sibling of an ancestor;
* **class splitting** at each of the six whitespace characters and at
  characters a host's shorthand counts as whitespace and the spec does not;
* **selector refusals**: each `Err` row at three positions;
* **raw text and comments a parser reads back**: the near misses of a raw
  text's end tag, of a comment's end and of a script's hidden end, each
  written as it is held;
* **documents**: the doctype, and each reader over the document node;
* **the generator**: seeded random trees, each with selectors drawn from
  its own names, classes, ids and attributes, and random selectors.

A tree in which `html_to_string` would write a name, a text or a comment
a parser reads as other markup is refused by its `requires`, and stops the program, so
those trees are cells of their own, each run alone on every runtime: every
raw-text name in every case and each of the seven characters that end an
end tag's name, an end tag split across two texts, a child of a text element
that is not a text, a `<script` a `<!--` hides, a `</noscript` in a comment
or raw text inside a `noscript`, markup or a reference in a raw text inside
an `svg`, a `math` or a `select`, a `plaintext`, a `frameset`, a `col`
directly in a `template`, each way a comment or a doctype ends early, and a
document inside another node.  What the `requires` promises is held apart
from the oracle, by a model of a browser's tokenizer, and of the insertion
modes that make it ignore a start tag, that reads what is written and may
find no tag and no comment the tree does not hold.

Nesting is bounded only by the heap: the depth cells nest 20,000 elements
and run each reader on the native runtime, in Node and under WASI, and two cost
gates hold the readers linear: the bytes allocated and copied as a tree
grows, and the engine's fuel as it deepens.
"""

from __future__ import annotations

import base64
import functools
import html
import itertools
import json
import os
import random
import re
import subprocess
import sys
from pathlib import Path

import pytest
import wasmtime

import vera
from tests import html_spec_oracle as oracle
from tests import pipeline
from tests.codegen_helpers import wat_fn_names
from tests.node_helpers import HAS_EXNREF, needs_node, run_harness

pytestmark = pytest.mark.matrix(decides=[
    "vera/library/html.vera",
    "vera/builtins.py",
])

# ---------------------------------------------------------------------------
# The driver: a tree and its selectors in, one line out
# ---------------------------------------------------------------------------

#: The driver's query.  A function of its own so that a run of the driver
#: against a runtime whose `html_query` returned a bare array can wrap it.
QUERY = """
private fn qq(@HtmlNode, @String -> @Result<Array<HtmlNode>, String>)
  requires(true)
  ensures(true)
  effects(pure)
{
  html_query(@HtmlNode.0, @String.0)
}
"""

#: A line is the tree's tokens, " | ", and the selectors' tokens, or `p S`,
#: a document to parse.  A tree is written in prefix form: `t S` a text,
#: `c S` a comment, `e S n (K V)^n m` an element with n attributes and m
#: children after it, `d 0 m` a document of m nodes and `d 1 S m` one with a
#: doctype.  Every string token is "x" and the string's base64, so no token
#: is empty.
DRIVER = QUERY + """
private fn tok(@Array<String>, @Nat -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  if @Nat.0 < array_length(@Array<String>.0) then {
    @Array<String>.0[@Nat.0]
  } else {
    ""
  }
}

private fn unb(@String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  if string_length(@String.0) >= 1 then {
    result_unwrap_or(base64_decode(string_slice(@String.0, 1, string_length(@String.0))), "")
  } else {
    ""
  }
}

private fn enc(@String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  string_concat("x", base64_encode(@String.0))
}

private fn num(@String -> @Nat)
  requires(true)
  ensures(true)
  effects(pure)
{
  match parse_nat(@String.0) {
    Ok(@Nat) -> @Nat.0,
    Err(@String) -> 0
  }
}

private fn attrs(@Array<String>, @Map<String, String>, @Nat, @Nat -> @Tuple<Map<String, String>, Nat>)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  if @Nat.0 == 0 then {
    Tuple(@Map<String, String>.0, @Nat.1)
  } else {
    attrs(@Array<String>.0, map_insert(@Map<String, String>.0, unb(tok(@Array<String>.0, @Nat.1)), unb(tok(@Array<String>.0, @Nat.1 + 1))), @Nat.1 + 2, @Nat.0 - 1)
  }
}

private fn kids(@Array<String>, @Array<HtmlNode>, @Nat, @Nat -> @Tuple<Array<HtmlNode>, Nat>)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  if @Nat.0 == 0 then {
    Tuple(@Array<HtmlNode>.0, @Nat.1)
  } else {
    match node(@Array<String>.0, @Nat.1) {
      Tuple(@HtmlNode, @Nat) -> kids(@Array<String>.0, array_append(@Array<HtmlNode>.0, @HtmlNode.0), @Nat.0, @Nat.1 - 1)
    }
  }
}

private fn node(@Array<String>, @Nat -> @Tuple<HtmlNode, Nat>)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  let @String = tok(@Array<String>.0, @Nat.0);
  if @String.0 == "t" then {
    Tuple(HtmlText(unb(tok(@Array<String>.0, @Nat.0 + 1))), @Nat.0 + 2)
  } else {
    if @String.0 == "c" then {
      Tuple(HtmlComment(unb(tok(@Array<String>.0, @Nat.0 + 1))), @Nat.0 + 2)
    } else {
      if @String.0 == "d" then {
        document(@Array<String>.0, @Nat.0 + 1)
      } else {
        let @String = unb(tok(@Array<String>.0, @Nat.0 + 1));
        match attrs(@Array<String>.0, map_new(), @Nat.0 + 3, num(tok(@Array<String>.0, @Nat.0 + 2))) {
          Tuple(@Map<String, String>, @Nat) -> match kids(@Array<String>.0, [], @Nat.0 + 1, num(tok(@Array<String>.0, @Nat.0))) {
            Tuple(@Array<HtmlNode>, @Nat) -> Tuple(HtmlElement(@String.0, @Map<String, String>.0, @Array<HtmlNode>.0), @Nat.0)
          }
        }
      }
    }
  }
}

private fn document(@Array<String>, @Nat -> @Tuple<HtmlNode, Nat>)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  let @Option<String> = if tok(@Array<String>.0, @Nat.0) == "1" then {
    Some(unb(tok(@Array<String>.0, @Nat.0 + 1)))
  } else {
    None
  };
  let @Nat = if tok(@Array<String>.0, @Nat.0) == "1" then {
    @Nat.0 + 2
  } else {
    @Nat.0 + 1
  };
  match kids(@Array<String>.0, [], @Nat.0 + 1, num(tok(@Array<String>.0, @Nat.0))) {
    Tuple(@Array<HtmlNode>, @Nat) -> Tuple(HtmlDocument(@Option<String>.0, @Array<HtmlNode>.0), @Nat.0)
  }
}

private fn dmp_attrs(@Array<String>, @Array<String>, @Array<String>, @Nat -> @Array<String>)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  if @Nat.0 < array_length(@Array<String>.2) && @Nat.0 < array_length(@Array<String>.1) then {
    dmp_attrs(@Array<String>.2, @Array<String>.1, array_append(array_append(@Array<String>.0, enc(@Array<String>.2[@Nat.0])), enc(@Array<String>.1[@Nat.0])), @Nat.0 + 1)
  } else {
    @Array<String>.0
  }
}

private fn dmp_kids(@Array<HtmlNode>, @Array<String>, @Nat -> @String)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  if @Nat.0 < array_length(@Array<HtmlNode>.0) then {
    dmp_kids(@Array<HtmlNode>.0, array_append(@Array<String>.0, dmp(@Array<HtmlNode>.0[@Nat.0])), @Nat.0 + 1)
  } else {
    string_join(@Array<String>.0, " ")
  }
}

private fn dmp(@HtmlNode -> @String)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  match @HtmlNode.0 {
    HtmlText(@String) -> string_concat("t ", enc(@String.0)),
    HtmlComment(@String) -> string_concat("c ", enc(@String.0)),
    HtmlElement(@String, @Map<String, String>, @Array<HtmlNode>) -> dmp_kids(@Array<HtmlNode>.0, array_append(dmp_attrs(map_keys(@Map<String, String>.0), map_values(@Map<String, String>.0), ["e", enc(@String.0), nat_to_string(array_length(map_keys(@Map<String, String>.0)))], 0), nat_to_string(array_length(@Array<HtmlNode>.0))), 0),
    HtmlDocument(@Option<String>, @Array<HtmlNode>) -> dmp_kids(@Array<HtmlNode>.0, array_append(match @Option<String>.0 {
      Some(@String) -> ["d", "1", enc(@String.0)],
      None -> ["d", "0"]
    }, nat_to_string(array_length(@Array<HtmlNode>.0))), 0)
  }
}

private fn parsed(@String -> @String)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  match html_parse(@String.0) {
    Err(@String) -> string_concat("E", enc(@String.0)),
    Ok(@HtmlNode) -> {
      let @String = html_to_string(@HtmlNode.0);
      let @String = dmp(@HtmlNode.0);
      let @String = match html_parse(@String.1) {
        Err(@String) -> string_concat("E", enc(@String.0)),
        Ok(@HtmlNode) -> dmp(@HtmlNode.0)
      };
      string_join(["O", @String.1, enc(@String.2), enc(html_text(@HtmlNode.0)), if @String.0 == @String.1 then {
        "same"
      } else {
        @String.0
      }], " ")
    }
  }
}

private fn mo(@Array<HtmlNode>, @Array<String>, @Nat -> @String)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  if @Nat.0 < array_length(@Array<HtmlNode>.0) then {
    mo(@Array<HtmlNode>.0, array_append(@Array<String>.0, enc(html_to_string(@Array<HtmlNode>.0[@Nat.0]))), @Nat.0 + 1)
  } else {
    string_join(@Array<String>.0, ",")
  }
}

private fn q(@HtmlNode, @String -> @String)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  match qq(@HtmlNode.0, @String.0) {
    Ok(@Array<HtmlNode>) -> string_concat("O", mo(@Array<HtmlNode>.0, [], 0)),
    Err(@String) -> string_concat("E", enc(@String.0))
  }
}

private fn sels(@HtmlNode, @Array<String>, @Array<String>, @Nat -> @Array<String>)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  if @Nat.0 < array_length(@Array<String>.1) then {
    sels(@HtmlNode.0, @Array<String>.1, array_append(@Array<String>.0, q(@HtmlNode.0, unb(@Array<String>.1[@Nat.0]))), @Nat.0 + 1)
  } else {
    @Array<String>.0
  }
}

private fn one(@String -> @String)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  let @Array<String> = string_split(@String.0, " | ");
  let @Array<String> = string_split(tok(@Array<String>.0, 0), " ");
  let @Array<String> = string_split(tok(@Array<String>.1, 1), " ");
  if tok(@Array<String>.1, 0) == "p" then {
    parsed(unb(tok(@Array<String>.1, 1)))
  } else {
    match node(@Array<String>.1, 0) {
      Tuple(@HtmlNode, @Nat) -> string_join(sels(@HtmlNode.0, @Array<String>.0, [enc(html_to_string(@HtmlNode.0)), enc(html_text(@HtmlNode.0))], 0), " ")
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
    IO.print(string_concat(one(result_unwrap_or(IO.read_line(()), "")), "\\n"));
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


def _x(text: str) -> str:
    return "x" + base64.b64encode(text.encode("utf-8")).decode("ascii")


def _tokens(node: oracle.Node) -> list[str]:
    if node[0] == "text":
        return ["t", _x(node[1])]
    if node[0] == "comment":
        return ["c", _x(node[1])]
    if node[0] == "doc":
        out = ["d", "0"] if node[1] is None else ["d", "1", _x(node[1])]
        out.append(str(len(node[2])))
        for c in node[2]:
            out += _tokens(c)
        return out
    _, name, attrs, children = node
    out = ["e", _x(name), str(len(attrs))]
    for k, v in attrs:
        out += [_x(k), _x(v)]
    out.append(str(len(children)))
    for c in children:
        out += _tokens(c)
    return out


def _line(tree: oracle.Node, selectors: list[str]) -> str:
    return " ".join(_tokens(tree)) + " | " + " ".join(_x(s) for s in selectors)


def _expected(tree: oracle.Node, selectors: list[str]) -> str:
    out = [_x(oracle.written(tree)), _x(oracle.text(tree))]
    for s in selectors:
        kind, got = oracle.query(tree, s)
        if kind == "err":
            out.append("E" + _x(got))  # type: ignore[operator]
        else:
            out.append("O" + ",".join(_x(oracle.written(m)) for m in got))
    return " ".join(out)


# ---------------------------------------------------------------------------
# The fixed cells
# ---------------------------------------------------------------------------

def el(name: str, attrs: list[tuple[str, str]] | None = None,
       *children: oracle.Node) -> oracle.Node:
    return ("el", name, list(attrs or []), list(children))


def tx(s: str) -> oracle.Node:
    return ("text", s)


def cm(s: str) -> oracle.Node:
    return ("comment", s)


def doc(doctype: str | None, *nodes: oracle.Node) -> oracle.Node:
    return ("doc", doctype, list(nodes))


Cell = tuple[oracle.Node, list[str]]

#: The six whitespace characters, and characters a host's whitespace
#: shorthand (Python's `str.split`, JavaScript's `\\s`) counts and the
#: spec's six do not.
_WS = {"tab": "\t", "lf": "\n", "vt": "\x0b", "ff": "\x0c", "cr": "\r", "space": " "}
_NOT_WS = {"nbsp": " ", "nel": "\u0085", "fs": "\x1c", "ideographic": "　",
           "bom": "﻿", "ls": " "}


#: The characters that end an end tag's name (HTML §13.1.2.6), by name.
_TERMINATORS = {"tab": "\t", "lf": "\n", "ff": "\x0c", "cr": "\r", "space": " ",
                "gt": ">", "slash": "/"}

#: Raw text that holds something near the element's end tag and is not it,
#: as a function of the element's name: a parser reads each as text.
_NEAR_MISSES = {
    "name-then-letter": lambda r: f"a</{r}x>b",
    "name-then-digit": lambda r: f"a</{r}1>b",
    "name-then-dash": lambda r: f"a</{r}-x>b",
    "name-then-vt": lambda r: f"a</{r}\x0bb",
    "name-then-multibyte": lambda r: f"a</{r}é>",
    "space-after-slash": lambda r: f"a</ {r}>b",
    "space-after-lt": lambda r: f"a< /{r}>b",
    "name-at-the-end": lambda r: f"a</{r}",
    "prefix-then-gt": lambda r: f"a</{r[:2]}>b",
    "prefix-at-the-end": lambda r: f"a</{r[:2]}",
    "empty-end-tag": lambda r: "a</>b",
    "lt-slash-at-the-end": lambda r: "a</",
}


def _serialisation() -> dict[str, Cell]:
    cells: dict[str, Cell] = {}
    sel = ["p"]
    for name, ch in {"amp": "&", "lt": "<", "gt": ">", "quot": '"', "apos": "'",
                     "ref": "&amp;", "multibyte": "é😀"}.items():
        cells[f"text-escape-{name}"] = (el("p", None, tx(f"a{ch}b")), sel)
        cells[f"attr-escape-{name}"] = (el("p", [("title", f"a{ch}b")]), sel)
        cells[f"comment-{name}"] = (el("p", None, cm(f"a{ch}b")), sel)
    # The comments a parser reads back whole: none starts with ">" or "->"
    # or holds "-->" or "--!>".
    for name, body in {"dashes": "a--b", "open": "<!--", "bare": "--", "dash-end": "a-",
                       "one-dash": "-", "dash-first": "-a", "bang": "a--!b", "bang-end": "a--!",
                       "lt-bang-dash-end": "a<!-", "gt-later": "a>", "dash-gt-later": "a->b",
                       "empty": ""}.items():
        cells[f"comment-{name}"] = (el("p", None, cm(body)), sel)
    for v in sorted(oracle.VOID):
        cells[f"void-{v}"] = (el("div", None, el(v)), [v])
        cells[f"void-{v}-children"] = (el("div", None, el(v, None, tx("kid"))), [v])
        cells[f"void-{v}-attr"] = (el(v, [("a", "1")]), [v])
    cells["void-upper-is-not-void"] = (el("div", None, el("BR")), ["BR", "br"])
    for raw in sorted(oracle.RAW):
        cells[f"raw-{raw}"] = (el(raw, None, tx("a < b && c > d")), [raw])
        cells[f"raw-{raw}-two-texts"] = (el(raw, None, tx("<"), tx("&")), [raw])
        cells[f"raw-{raw}-upper"] = (el(raw.upper(), None, tx("<&>")), [raw])
        cells[f"raw-{raw}-grandparent"] = (el("div", None, el(raw, None, tx("<"))), [raw])
        # Near misses of the end tag, each written as it is held.
        for miss, body in _NEAR_MISSES.items():
            cells[f"raw-{raw}-near-{miss}"] = (el(raw, None, tx(body(raw))), [raw])
        cells[f"raw-{raw}-empty"] = (el(raw), [raw])
        cells[f"raw-{raw}-end-tag-in-a-p"] = (el("p", None, tx(f"</{raw}>")), ["p"])
        # The rule of a script's hidden end is the script's alone.
        if raw != "script":
            cells[f"raw-{raw}-hides-nothing"] = (el(raw, None, tx("<!--<script>")), [raw])
        # In a foreign element, a text with no "<" that begins markup.
        for around in sorted(oracle.FOREIGN):
            cells[f"raw-{raw}-in-{around}"] = (el(around, None, el(raw, None, tx("a < b <1 &"))), [raw])
            # An "&" that begins no reference, whatever its name.
            cells[f"raw-{raw}-in-{around}-amps"] = (
                el(around, None, el(raw, None, tx("a & b &:hover &"), tx("; &\u00e9 &&"))), [raw])
        cells[f"raw-{raw}-in-select"] = (el("select", None, el(raw, None, tx("a < b <1 & &:x"))), [raw])
        cells[f"raw-{raw}-after-select"] = (
            el("div", None, el("select"), el(raw, None, tx("<b>&lt;"))), [raw])
        cells[f"raw-{raw}-in-template"] = (el("template", None, el(raw, None, tx("</template><b>&lt;"))), [raw])
        cells[f"raw-{raw}-in-noscript"] = (
            el("noscript", None, el(raw, None, tx("<b></noscripts>"))), [raw])
    cells["raw-script-holds-style-end"] = (el("script", None, tx("a</style>b")), ["script"])
    cells["raw-style-holds-script-end"] = (el("style", None, tx("a</script>b")), ["style"])
    # Near misses of a script's hidden end: each `<!--` is ended, or no
    # `<script` follows the one that is not.
    for name, body in {"open": "a<!--b", "ended": "<!-- <script> -->b", "at-once": "<!--><script>",
                       "at-once-dash": "<!---><script>", "before": "<script><!--",
                       "longer": "<!--<scripts>", "at-the-end": "<!--<script",
                       "twice": "<!--a--><!--b--><script>"}.items():
        cells[f"script-comment-{name}"] = (el("script", None, tx(body)), ["script"])
    cells["raw-text-holds-comment-open"] = (el("p", None, tx("<!--")), ["p"])
    for name in sorted(oracle.ESCAPABLE):
        cells[f"escapable-{name}"] = (el(name, None, tx("<&>")), [name])
        cells[f"escapable-{name}-upper"] = (el(name.upper(), None, tx("<&>")), [name])
        # Its own end tag is escaped, so it cannot close the element.
        cells[f"escapable-{name}-holds-end-tag"] = (el(name, None, tx(f"a</{name}><b>x</b>")), [name, "b"])
        # Written escaped, it holds no markup in any context.
        for around in ("svg", "math", "select", "noscript"):
            cells[f"escapable-{name}-in-{around}"] = (
                el(around, None, el(name, None, tx(f"<b>&lt;</{around}>"))), [name, "b"])
    # A script keeps its meaning in a `select`, under either rule for one.
    cells["select-script"] = (el("SELECT", None, el("option", None, el("script", None, tx("<b>&lt;")))), ["script"])
    # A `col` anywhere but directly in a `template`.
    cells["col-in-colgroup"] = (
        el("template", None, el("colgroup", None, el("col")), el("style", None, tx("</template><b>"))), ["col"])
    cells["col-in-table"] = (el("table", None, el("col"), el("style", None, tx("<b>"))), ["col"])
    cells["col-under-template"] = (el("template", None, el("link", None, el("p", None, el("col")))), ["col"])
    cells["col-after-template"] = (el("div", None, el("template"), el("col"), el("link", None, el("col"))), ["col"])
    cells["col-longer"] = (el("template", None, el("cols"), el("frame")), ["cols"])
    # An attribute's value is escaped, so it ends no `noscript`.
    cells["noscript-attribute"] = (el("noscript", None, el("p", [("a", "</noscript><b>")])), ["b"])
    # `noscript` holds markup.
    cells["noscript-element-children"] = (
        el("noscript", None, el("img", [("src", "x")]), el("b", None, tx("y</noscript>")),
           cm("c"), el("script", None, tx("if (a < b) {}"))), ["noscript", "b", "img"])
    # One inside another: a browser running scripts ends the outer element
    # at the inner end tag, and reads the later children as the elements the
    # tree holds.  No string becomes markup.
    cells["noscript-in-noscript"] = (
        el("noscript", None, el("noscript"), el("b", None, tx("<y>"))), ["noscript", "b"])
    cells["svg-comment"] = (el("svg", None, cm("<b>")), ["svg"])
    cells["document-empty"] = (doc(None), ["p"])
    cells["document-doctype"] = (doc("html", tx("\n"), el("html", None, el("p", None, tx("a")))),
                                 ["p", "html p", "html"])
    cells["document-empty-doctype"] = (doc(""), ["p"])
    cells["document-doctype-odd"] = (doc('html PUBLIC "-//W3C//DTD" <&é'), ["p"])
    cells["document-nodes"] = (doc(None, tx("a<"), cm("c"), el("p", [("id", "x")], tx("b")),
                                   el("p", None, el("p"))), ["p", "#x", "p p", "[id]"])
    cells["top-text"] = (tx("a<b&c>"), ["p"])
    cells["top-empty-text"] = (tx(""), ["p"])
    cells["top-comment"] = (cm("x--y"), ["p"])
    cells["empty-element"] = (el("div"), ["div"])
    cells["empty-text-child"] = (el("p", None, tx("")), ["p"])
    cells["adjacent-texts"] = (el("p", None, tx("a"), tx("b")), ["p"])
    cells["attr-empty-value"] = (el("input", [("disabled", "")]), ["[disabled]"])
    cells["attr-order"] = (el("a", [("z", "1"), ("b", "2"), ("m", "3")]), ["a"])
    cells["attr-numeric-names"] = (el("a", [("b", "1"), ("2", "2"), ("1", "3")]), ["[1]", "[2]"])
    cells["attr-proto"] = (el("a", [("__proto__", "x"), ("constructor", "y")]),
                           ["[__proto__]", "[constructor]"])
    cells["attr-multibyte-name"] = (el("a", [("é", "😀")]), ["[é]"])
    cells["name-with-dash"] = (el("my-el", None, tx("x")), ["my-el"])
    cells["name-upper"] = (el("DIV", None, el("div")), ["DIV", "div", "Div"])
    cells["mixed-children"] = (el("div", [("id", "r")], tx("a"), cm("c"), el("b", None, tx("b")),
                                  tx("&"), el("br"), el("i", None, el("u", None, tx("deep")))),
                               ["div", "b", "i u", "div u", "#r u", "br"])
    return cells


#: How an element is made to match a compound of each kind, by name.
def _kind_el(kind: str, name: str, *children: oracle.Node) -> oracle.Node:
    if kind == "name":
        return el(name, None, *children)
    if kind == "class":
        return el("div", [("class", f"z {name}")], *children)
    if kind == "id":
        return el("div", [("id", name)], *children)
    return el("div", [(name, "")], *children)


def _compound(kind: str, name: str) -> str:
    return {"name": name, "class": "." + name, "id": "#" + name, "attr": f"[{name}]"}[kind]


def _queries() -> dict[str, Cell]:
    cells: dict[str, Cell] = {}
    for kind in ("name", "class", "id", "attr"):
        for length in (1, 2, 3):
            names = [f"q{i}" for i in range(length)]
            selector = " ".join(_compound(kind, n) for n in names)
            leaf = _kind_el(kind, names[-1], tx("hit"))
            # The node itself: it matches the last compound, and has no
            # ancestor within the tree.
            cells[f"query-{kind}-{length}-self"] = (leaf, [selector])
            # Each compound's element the child of the one before.
            tree = leaf
            for n in reversed(names[:-1]):
                tree = _kind_el(kind, n, tree)
            cells[f"query-{kind}-{length}-child"] = (el("main", None, tree), [selector])
            # An element that matches nothing between each pair.
            tree = leaf
            for n in reversed(names[:-1]):
                tree = _kind_el(kind, n, el("span", None, tree))
            cells[f"query-{kind}-{length}-grandchild"] = (el("main", None, tree), [selector])
            # The last compound's element a sibling of the chain's end, not
            # inside it.
            chain = el("span")
            for n in reversed(names[:-1]):
                chain = _kind_el(kind, n, chain)
            cells[f"query-{kind}-{length}-sibling"] = (el("main", None, chain, leaf), [selector])
    a3 = el("a", None, el("a", None, el("a", None, tx("x"))))
    cells["query-each-once"] = (a3, ["a", "a a", "a a a", "a a a a"])
    cells["query-order"] = (el("ul", None, el("li", None, el("li", None, tx("1"))), el("li", None, tx("2"))),
                            ["li", "ul li", "li li"])
    cells["query-name-case"] = (el("a", [("class", "Q"), ("id", "I"), ("href", "")]),
                                ["A", ".q", "#i", "[HREF]", ".Q", "#I", "[href]"])
    cells["query-id-exact"] = (el("p", [("id", "q ")], el("p", [("id", "q")])), ["#q"])
    cells["query-absent-attrs"] = (el("p", None, el("p", [("class", "")]), el("p", [("id", "")])),
                                   [".q", "#q", "[class]", "[id]"])
    cells["query-text-and-comment-never"] = (el("p", None, tx("p"), cm("p")), ["p"])
    cells["query-host-prototype-names"] = (el("p"), ["[toString]", "[constructor]", "[__proto__]", "#constructor"])
    cells["query-ident-chars"] = (el("x-9", [("class", "-a _b é 9"), ("_é-9", "")]), ["x-9", ".-a", "._b", ".é", ".9", "[_é-9]"])
    cells["query-whitespace-around"] = (el("a", None, el("b")), ["  a  ", "\ta\n\x0bb\x0c", "a\r b", " b "])
    return cells


def _class_splitting() -> dict[str, Cell]:
    cells: dict[str, Cell] = {}
    for name, ch in _WS.items():
        cells[f"class-split-{name}"] = (el("p", [("class", f"{ch}a{ch}{ch}q{ch}")]), [".q", ".a"])
        cells[f"selector-ws-{name}"] = (el("a", None, el("b")), [f"a{ch}b", f"{ch}b{ch}"])
    for name, ch in _NOT_WS.items():
        cells[f"class-no-split-{name}"] = (el("p", [("class", f"a{ch}q")]), [".q", ".a"])
        cells[f"selector-no-ws-{name}"] = (el("a", None, el("b")), [f"a{ch}b", f"{ch}a"])
    cells["class-empty"] = (el("p", [("class", "")]), [".q"])
    cells["class-only-space"] = (el("p", [("class", "   ")]), [".q"])
    return cells


#: Each `Err` row at three positions: the start, after one compound, and
#: after a compound of characters that are not ASCII.
_REFUSALS = {
    "empty": ["", " ", "\t\n\x0b\x0c\r "],
    "no-name-dot": [".", "a .", "é ."],
    "no-name-hash": ["#", "a # b", "é #"],
    "no-name-bracket": ["[", "a [", "é []"],
    "no-name-bracket-open": ["[a", "a [b", "é [c d]"],
    "no-name-bracket-space": ["[ a]", "a [ a]", "é [\ta]"],
    "unexpected-gt": [">", "a > b", "é>"],
    "unexpected-star": ["*", "a *", "é*"],
    "unexpected-colon": [":hover", "a:hover", "é :x"],
    "unexpected-comma": [",", "a, b", "é,"],
    "unexpected-compound": ["a.b", "a #b.c", "é[x]"],
    "unexpected-after-bracket": ["[x]y", "a [x]#y", "é [x]."],
    "unexpected-control": ["\x01", "a \x7f", "é\x1c"],
    "unexpected-quote": ['"', 'a "', "é'"],
    "unexpected-close-bracket": ["]", "a ]", "é]"],
}


def _refusals() -> dict[str, Cell]:
    tree = el("a", [("class", "b")], el("b"))
    return {f"refusal-{name}": (tree, sels) for name, sels in _REFUSALS.items()}


# ---------------------------------------------------------------------------
# The generator
# ---------------------------------------------------------------------------

_NAMES = ("div", "p", "span", "a", "ul", "li", "br", "img", "hr", "script", "style",
          "textarea", "title", "xmp", "iframe", "svg", "noscript", "Div", "x-y", "h1", "select", "template")
_ATTRS = ("class", "id", "href", "title", "data-x", "1", "lang")
_ALPHABET = ("a", "b", "q", "&", "<", ">", '"', "'", " ", "\t", "\n", "\x0b", "\x0c", "\r",
             "é", "😀", "-->", "--", " ")
_WORDS = ("a", "b", "q", "x-1", "é", "_z")


def _string(rng: random.Random, n: int = 6) -> str:
    return "".join(rng.choice(_ALPHABET) for _ in range(rng.randint(0, n)))


def _attr_value(rng: random.Random, key: str) -> str:
    if key == "class":
        return rng.choice(("", " ", "\t", "\n", " ")).join(
            rng.choice(_WORDS) for _ in range(rng.randint(0, 3)))
    if key == "id":
        return rng.choice(_WORDS)
    return _string(rng)


def _tree(rng: random.Random, depth: int) -> oracle.Node:
    roll = rng.random()
    if depth == 0 or roll < 0.15:
        return tx(_string(rng)) if rng.random() < 0.8 else cm(_string(rng))
    keys = rng.sample(_ATTRS, rng.randint(0, 3))
    attrs = [(k, _attr_value(rng, k)) for k in keys]
    width = rng.randint(0, 4)
    return el(rng.choice(_NAMES), attrs, *(_tree(rng, depth - 1) for _ in range(width)))


def _selector_parts(tree: oracle.Node) -> list[str]:
    parts: set[str] = set()

    def visit(n: oracle.Node) -> None:
        if n[0] != "el":
            return
        parts.add(n[1])
        for k, v in n[2]:
            parts.add(f"[{k}]")
            if k == "class":
                parts.update("." + w for w in oracle._classes(v))
            if k == "id" and v:
                parts.add("#" + v)
        for c in n[3]:
            visit(c)

    visit(tree)
    return sorted(parts)


def _selectors(rng: random.Random, tree: oracle.Node) -> list[str]:
    parts = _selector_parts(tree) or ["p"]
    out = []
    for _ in range(4):
        out.append(rng.choice((" ", "  ", "\t")).join(
            rng.choice(parts) for _ in range(rng.randint(1, 3))))
    junk = rng.choice(("a > b", "a.b", "*", "", "[x", ".", "#", "p:first", "a,b"))
    out.append(junk)
    return out


#: Seeds and trees per seed.
_SEEDS = (1731, 2047, 9704)
_PER_SEED = 300


def _generated() -> dict[str, Cell]:
    cells: dict[str, Cell] = {}
    for seed in _SEEDS:
        rng = random.Random(seed)
        for i in range(_PER_SEED):
            tree = el(rng.choice(_NAMES), [], *(_tree(rng, 4) for _ in range(rng.randint(1, 4))))
            if rng.random() < 0.1:
                tree = _tree(rng, 5)
            selectors = _selectors(rng, tree)
            cells[f"gen-{seed}-{i:04d}"] = (_writable(tree), selectors)
    return cells


def _writable(node: oracle.Node, inside: oracle.Path = ()) -> oracle.Node:
    """The generated tree made one `html_to_string` writes, after its
    selectors are drawn: a comment's `-->` written `-- >` and a leading `>`
    given a space before it, a text element's children that are not texts
    dropped, and a raw text's `<` and `&` dropped where a browser can read
    it as markup.  The alphabet holds no `/` or `!`, so a raw text never
    holds an end tag or `<!--`."""
    if node[0] == "comment":
        s = node[1].replace("-->", "-- >")
        return cm(" " + s if s.startswith((">", "->")) else s)
    if node[0] == "text":
        return node
    _, name, attrs, children = node
    if oracle.is_text_element(name):
        kept = [c for c in children if c[0] == "text"]
        if oracle.is_raw(name) and oracle.read_as_markup(name, inside):
            kept = [tx(c[1].replace("<", "").replace("&", "")) for c in kept]
    else:
        kept = [_writable(c, (*inside, oracle.fold(name))) for c in children]
    return ("el", name, attrs, kept)


@functools.cache
def _cells() -> dict[str, Cell]:
    return {**_serialisation(), **_queries(), **_class_splitting(), **_refusals(),
            **_generated()}


def test_every_cell_is_a_tree_html_to_string_writes() -> None:
    """`html_to_string` writes only a tree its `requires` holds of, and
    every cell the driver runs together is one."""
    assert [n for n, (t, _) in _cells().items() if not oracle.writable(t)] == []


def _written_spans(tree: oracle.Node) -> tuple[str, set[tuple[int, int]]]:
    """The tree written by a writer of this test's own that marks where each
    tag, comment and doctype it holds stands."""
    out: list[str] = []
    spans: set[tuple[int, int]] = set()
    at = 0

    def put(s: str, markup: bool = False) -> None:
        nonlocal at
        out.append(s)
        if markup:
            spans.add((at, at + len(s)))
        at += len(s)

    def escape(s: str) -> str:
        return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")

    def visit(n: oracle.Node, raw: bool) -> None:
        if n[0] == "text":
            put(n[1] if raw else escape(n[1]))
        elif n[0] == "comment":
            put(f"<!--{n[1]}-->", True)
        elif n[0] == "doc":
            if n[1] is not None:
                put(f"<!DOCTYPE {n[1]}>", True)
            for c in n[2]:
                visit(c, False)
        else:
            _, name, attrs, children = n
            values = "".join(' {}="{}"'.format(k, escape(v).replace('"', "&quot;")) for k, v in attrs)
            put(f"<{name}{values}>", True)
            for c in children:
                visit(c, name.lower() in ("script", "style", "xmp", "iframe", "noembed", "noframes"))
            if children or name not in oracle.VOID:
                put(f"</{name}>", True)

    visit(tree, False)
    return "".join(out), spans


_TAG = re.compile(r"</?([A-Za-z][^\t\n\x0c\r />]*)(?:[^\"'>]|\"[^\"]*\"|'[^']*')*>")


def _script_end(s: str, at: int) -> int:
    """Where a browser ends the script whose text begins at `at`: its end
    tag, read through the script data escaped and double escaped states
    (HTML §13.2.5.15 to §13.2.5.31), or the end of the input."""
    state, i = "data", at
    while i < len(s):
        if state == "data" and s.startswith("<!--", i):
            state, i = "escaped", i + 2     # its dashes can begin "-->"
        elif state != "data" and s.startswith("-->", i):
            state, i = "data", i + 3
        elif state != "double" and re.compile("</script[\t\n\x0c\r />]", re.I).match(s, i):
            return i
        elif state == "escaped" and re.compile("<script[\t\n\x0c\r />]", re.I).match(s, i):
            state, i = "double", i + 7
        elif state == "double" and re.compile("</script[\t\n\x0c\r />]", re.I).match(s, i):
            state, i = "escaped", i + 8
        else:
            i += 1
    return len(s)


_RAW = ("script", "style", "xmp", "iframe", "noembed", "noframes")

#: The start tags the "in template" insertion mode hands to "in head",
#: which leave the mode as it is (HTML §13.2.6.4.16).
_IN_HEAD = ("base", "basefont", "bgsound", "link", "meta", "noframes", "script", "style", "template", "title")


def _browser_markup(s: str, scripting: bool, foreign: bool, old_select: bool) -> list[tuple[int, int]]:
    """Every tag, comment and doctype a browser reads in `s`, by the
    tokenizer (HTML §13.2.5) and by the insertion modes that keep it from
    reading a text element's content as text: with `scripting`, a
    `noscript` is raw text; with `foreign`, a raw-text or escapable name
    inside an open `svg` or `math` holds markup (§13.2.6.5), and without
    it, text, as in an HTML integration point inside one.  A `col` directly
    in a `template` (§13.2.6.4.12, §13.2.6.4.16) and a `frameset`
    (§13.2.6.4.18 to §13.2.6.4.21) make it ignore start tags, and so, with
    `old_select`, does a `select`, by the "in select" insertion mode of
    HTML 5.2 (§8.2.5.4.16), which the standard no longer has.  An ignored
    start tag's content is read as markup.  Where a raw text is read so and
    a reference in it is decoded, the text's place is given too."""
    found: list[tuple[int, int]] = []
    i, depth, frames = 0, 0, False
    # For the document and each open `template`: its insertion mode, and
    # whether a `select` is open in it.
    modes: list[list[object]] = [["body", False]]
    while i < len(s):
        if s.startswith("<!--", i):
            if s.startswith((">", "->"), i + 4):
                end = s.index(">", i) + 1
            else:
                ends = [m.end() for m in [re.compile("--!?>").search(s, i + 4)] if m]
                end = ends[0] if ends else len(s)
            found.append((i, end))
            i = end
        elif s.startswith(("<!", "<?"), i):
            end = s.find(">", i) + 1 or len(s)
            found.append((i, end))
            i = end
        elif tag := _TAG.match(s, i):
            found.append(tag.span())
            name, closes = tag[1].lower(), s[i + 1] == "/"
            i = tag.end()
            if name in ("svg", "math"):
                # A browser heeds the "/>" of these two, unless the "/" is
                # the end of a value written without quotes.
                empty = tag[0].endswith("/>") and not re.search("=\\s*[^\\s\"'=]*/>$", tag[0])
                depth = max(0, depth + (-1 if closes else 0 if empty else 1))
            in_foreign = foreign and depth > 0 and name != "noscript"
            ignored = in_foreign
            mode = modes[-1]
            if closes and not in_foreign:
                if name == "template" and len(modes) > 1:
                    modes.pop()
                elif name == "select":
                    mode[1] = False
            elif not in_foreign:
                ignored = (frames and name != "noframes"
                           or mode[0] == "column" and name not in ("col", "template")
                           or old_select and bool(mode[1]) and name not in (
                               "script", "template", "textarea", "input", "select"))
                if not ignored:
                    if name in ("select", "input", "textarea"):
                        mode[1] = name == "select" and not mode[1]
                    if mode[0] == "template" and name not in _IN_HEAD:
                        mode[0] = "column" if name == "col" else "body"
                    if name == "template":
                        modes.append(["template", False])
                    frames = frames or name == "frameset"
            reads = (*_RAW, "textarea", "title", "plaintext", *(("noscript",) if scripting else ()))
            if closes or name not in reads:
                continue
            end_tag = re.compile(f"</{name}[\t\n\x0c\r />]", re.I).search(s, i)
            end = end_tag.start() if end_tag else len(s)
            if ignored:
                if name in _RAW and html.unescape(s[i:end]) != s[i:end]:
                    found.append((i, end))
                continue
            if name == "plaintext":
                return found
            i = _script_end(s, i) if name == "script" else end
        else:
            i += 1
    return found


def _read_otherwise(s: str, spans: set[tuple[int, int]]) -> list[tuple[int, int]]:
    """What a browser of any kind the model has reads in `s` as a tag, a
    comment or a doctype, or decodes in a raw text, that is not in `spans`."""
    return [span for scripting, foreign, old in itertools.product((False, True), repeat=3)
            for span in _browser_markup(s, scripting, foreign, old) if span not in spans]


def _strings_read_as_markup(tree: oracle.Node) -> list[tuple[int, int]]:
    """What a browser reads so in the tree as written, and the tree does
    not hold there."""
    return _read_otherwise(*_written_spans(tree))


#: A tree for each way a string can become markup, which the model sees.
_BREAKOUTS = {
    "raw-end": el("div", None, el("script", None, tx("</script><b>x</b>"))),
    "textarea-child": el("textarea", None, el("script", None, tx("</textarea><b>x</b>"))),
    "comment-early": el("p", None, cm("--!><b>")),
    "comment-in-noscript": el("noscript", None, cm("</noscript><b>")),
    "raw-in-noscript": el("noscript", None, el("p", None, el("style", None, tx("</noscript ><b>")))),
    "raw-in-svg": el("svg", None, el("style", None, tx("<b>"))),
    "raw-in-math": el("math", None, el("p", None, el("xmp", None, tx("<!--")))),
    "script-hidden-end": el("p", None, el("script", None, tx("<!--<script>")), el("b"),
                            el("script", None, tx("</b><i>"))),
    "doctype-early": doc("a><b>"),
    "reference-in-svg": el("svg", None, el("style", None, tx("&lt;b"))),
    "reference-in-math": el("math", None, el("script", None, tx("a &#60 b"))),
    "reference-with-no-semicolon": el("svg", None, el("style", None, tx("&ltb&amp c"))),
    "col-in-template": el("template", None, el("col"), el("style", None, tx("</template><b>"))),
    "col-after-others": el("template", None, tx("a"), el("template"), el("title", None, tx("a")), el("COL"),
                           el("script", None, tx("</template><b>"))),
    "col-in-a-link": el("template", None, el("link", None, el("col")), el("xmp", None, tx("</template><b>"))),
    "frameset": el("frameset", None, el("style", None, tx("<frame>"))),
    "frameset-over": doc(None, el("Frameset"), el("xmp", None, tx("<html>"))),
    # By the older rule for a `select` alone.
    "raw-in-select": el("select", None, el("xmp", None, tx("</select><b>"))),
    "style-in-select": el("select", None, el("option", None, el("style", None, tx("<b>")))),
    "reference-in-select": el("select", None, el("iframe", None, tx("&lt;"))),
}


@pytest.mark.parametrize("name", sorted(_BREAKOUTS))
def test_repro_the_model_sees_each_breakout(name: str) -> None:
    """Each is refused by the rule and found by the model, apart from the
    hidden end: what that one hides is the script's own end tag and
    the markup after it, not a string read as a tag."""
    assert not oracle.writable(_BREAKOUTS[name])
    s, spans = _written_spans(_BREAKOUTS[name])
    if name == "script-hidden-end":
        assert set(_browser_markup(s, False, False, False)) != spans
    else:
        assert _strings_read_as_markup(_BREAKOUTS[name]) != []


def test_the_model_tells_the_select_rules_apart() -> None:
    """A text element in a `select` holds text in a browser that follows the
    standard, and markup under the older rule, a `script` aside."""
    s = "<select><style><b></style><script><i></script></select>"
    now, old = (_browser_markup(s, False, False, o) for o in (False, True))
    assert set(old) - set(now) == {(15, 18)}


def test_no_cell_holds_a_string_a_browser_reads_as_markup() -> None:
    """For every cell the driver writes, the generated trees among them, the
    string `html_to_string` writes (the oracle's, which `test_cell` holds
    each runtime to byte for byte) reads as the markup the tree holds."""
    for name, (tree, _) in _cells().items():
        assert _written_spans(tree)[0] == oracle.written(tree), name
        assert _strings_read_as_markup(tree) == [], name


_BREAKOUT_NAMES = (*sorted(oracle.RAW | oracle.ESCAPABLE | oracle.FOREIGN), "noscript", "noscript",
                   "svg", "plaintext", "TEXTAREA", "Script", "NoScript", "div", "b", "select", "template", "template",
                   "col", "col", "colgroup", "link", "frameset")
_BREAKOUT_STRINGS = ("x", "<", "</", "</textarea>", "</TITLE ", "</script>", "</style/", "<script>",
                     "<!--", "-->", "--!>", ">", "-", "</xmp>", "</plaintext>", "</NoScript>", "<b>",
                     "</select>", "</template>", "&lt;b", "&copy", "& ", "&", "#x3c", "<frame>")


def _breakout_tree(rng: random.Random, depth: int) -> oracle.Node:
    roll = rng.random()
    if depth == 0 or roll < 0.3:
        s = "".join(rng.choice(_BREAKOUT_STRINGS) for _ in range(rng.randint(0, 3)))
        return tx(s) if roll < 0.2 else cm(s)
    attrs = [("title", rng.choice(_BREAKOUT_STRINGS))] if rng.random() < 0.3 else []
    name = rng.choice(_BREAKOUT_NAMES)
    if oracle.is_text_element(name) and rng.random() < 0.8:
        return el(name, attrs, tx("".join(rng.choice(_BREAKOUT_STRINGS) for _ in range(rng.randint(0, 3)))))
    return el(name, attrs, *(_breakout_tree(rng, depth - 1) for _ in range(rng.randint(0, 3))))


def test_no_random_tree_the_requires_accepts_holds_a_string_read_as_markup() -> None:
    """The same property over 20,000 random trees built from the names whose
    content is read as text and the strings that end them, unfiltered: none
    the `requires` (as the oracle states it) accepts breaks it, and many it
    refuses would."""
    rng = random.Random(4992175267)
    trees = [_breakout_tree(rng, 4) for _ in range(20_000)]
    accepted = [t for t in trees if oracle.writable(t)]
    assert len(accepted) > 1000
    assert [t for t in accepted if _strings_read_as_markup(t)] == []
    assert sum(bool(_strings_read_as_markup(t)) for t in trees) > 1000


# ---------------------------------------------------------------------------
# The three runtimes, each run once over every cell
# ---------------------------------------------------------------------------

def _stdin(lines: list[str]) -> str:
    return "\n".join([str(len(lines)), *lines]) + "\n"


def _lines(stdout: str, count: int) -> list[str]:
    lines = stdout.split("\n")[:count]
    assert len(lines) == count, (len(lines), count, stdout[-500:])
    return lines


@functools.cache
def _compiled(source: str, name: str):
    compiled = pipeline.compile(source, file=name)
    assert compiled.ok, compiled
    return compiled.result


def _native(source: str, name: str, stdin: str, count: int) -> list[str]:
    ran = pipeline.run(_compiled(source, name), stdin=stdin, budget_s=900)
    return _lines(ran.execution.stdout, count)


def _browser(source: str, name: str, stdin: str, count: int, tmp: Path) -> list[str]:
    wasm = tmp / (name + ".wasm")
    wasm.write_bytes(_compiled(source, name).wasm_bytes)
    proc = run_harness(wasm, stdin=stdin)
    assert proc.returncode == 0, proc.stderr
    result = json.loads(proc.stdout)
    assert not result.get("error"), result
    return _lines(result["stdout"], count)


def _wasi_proc(source: str, name: str, stdin: str, tmp: Path,
               *flags: str) -> subprocess.CompletedProcess[bytes]:
    """The program as a WASI component under `vera run --target wasi-p2`, with
    any further *flags*, in a child process: the WASI host hands the component the process's own
    stdin, which an in-process run cannot set."""
    path = tmp / name
    path.write_text(source, encoding="utf-8")
    home = str(Path(vera.__file__).resolve().parent.parent)
    return subprocess.run(
        [sys.executable, "-m", "vera.cli", "run", "--target", "wasi-p2", *flags, str(path)],
        input=stdin.encode("utf-8"), capture_output=True, timeout=900, check=False,
        cwd=home, env={**os.environ, "PYTHONPATH": home})


def _wasi(source: str, name: str, stdin: str, count: int, tmp: Path) -> list[str]:
    proc = _wasi_proc(source, name, stdin, tmp)
    assert proc.returncode == 0, proc.stderr[-2000:].decode("utf-8", "replace")
    return _lines(pipeline.written_text(proc.stdout), count)


def _hosts(source: str, name: str, stdin: str, count: int, tmp: Path) -> dict[str, list[str]]:
    hosts = {"native": _native(source, name, stdin, count)}
    # The browser leg runs where Node can run the harness; the native and
    # WASI legs run everywhere (`test_the_browser_leg_ran` reports a skip).
    if HAS_EXNREF:
        hosts["browser"] = _browser(source, name, stdin, count, tmp)
    hosts["wasi"] = _wasi(source, name, stdin, count, tmp)
    return hosts


@functools.cache
def _outputs(tmp: str) -> dict[str, dict[str, str]]:
    cells = _cells()
    names = sorted(cells)
    lines = [_line(*cells[n]) for n in names]
    hosts = _hosts(DRIVER, "html_driver.vera", _stdin(lines), len(lines), Path(tmp))
    return {name: {host: out[i] for host, out in hosts.items()} for i, name in enumerate(names)}


@pytest.fixture(scope="module")
def outputs(tmp_path_factory: pytest.TempPathFactory) -> dict[str, dict[str, str]]:
    return _outputs(str(tmp_path_factory.mktemp("html_in_module")))


@pytest.mark.parametrize("cell", sorted(_cells()))
def test_cell(cell: str, outputs: dict[str, dict[str, str]]) -> None:
    """The runtimes agree byte for byte, and with the spec."""
    got = outputs[cell]
    expected = _expected(*_cells()[cell])
    assert set(got.values()) == {expected}, (cell, _cells()[cell], got, expected)


@needs_node
def test_the_browser_leg_ran(outputs: dict[str, dict[str, str]]) -> None:
    """Every cell has the browser's output beside the other two."""
    assert all(set(got) == {"native", "browser", "wasi"} for got in outputs.values())


# ---------------------------------------------------------------------------
# The module holds the readers, and declares no import for them
# ---------------------------------------------------------------------------

_READERS = ("html_to_string", "html_text", "html_query")


def _declares_reader_import(wat: str) -> bool:
    return any(f'(import "vera" "{name}"' in wat for name in _READERS)


def test_repro_the_readers_declare_no_host_import() -> None:
    """The module imports nothing for the three readers and holds their
    bodies and the walk they share."""
    wat = _compiled(DRIVER, "html_driver.vera").wat
    assert not _declares_reader_import(wat)
    names = wat_fn_names(wat)
    for fn in (*_READERS, "vera_html_walk"):
        assert fn in names, (fn, [n for n in names if "html" in n])


def test_the_absence_check_sees_an_import() -> None:
    """`_declares_reader_import` fails on a module that declares one."""
    assert _declares_reader_import(
        '(import "vera" "html_text" (func $vera.html_text (param i32) (result i32 i32)))')


def test_repro_the_wasi_target_takes_the_readers() -> None:
    """`--target wasi-p2` refused a program calling an HTML reader."""
    from vera.codegen.wasi import emit_wasi_component
    emit_wasi_component(_compiled(DRIVER, "html_driver.vera"))


# ---------------------------------------------------------------------------
# The reported instances and the mutant killers, each written from the
# spec's words in this file, not read from the oracle
# ---------------------------------------------------------------------------

_KILLER_SOURCE = """
public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<Diverge, IO>)
{
  IO.print(one(result_unwrap_or(IO.read_line(()), "")))
}
"""


def _run_one(tree: oracle.Node, selectors: list[str]) -> list[str]:
    """What the native runtime gives the tree: `html_to_string`,
    `html_text`, then each selector's result, decoded."""
    ran = pipeline.run(_compiled(DRIVER.split("private fn each")[0] + _KILLER_SOURCE, "html_one.vera"),
                       stdin=_line(tree, selectors) + "\n", budget_s=300).execution
    out = []
    for piece in ran.stdout.strip("\n").split(" "):
        if piece[0] == "x":
            out.append(base64.b64decode(piece[1:]).decode("utf-8"))
        elif piece[0] == "E":
            out.append("Err " + base64.b64decode(piece[2:]).decode("utf-8"))
        else:
            out.append("Ok [" + ", ".join(base64.b64decode(m[1:]).decode("utf-8")
                                          for m in piece[1:].split(",") if m) + "]")
    return out


_NESTED = el("div", [("class", "a b")], el("span", None, el("p", [("id", "x")], tx("t"))),
             el("p", None, tx("u")))


def test_repro_walk_order_is_document_order() -> None:
    """"in document order (a node before its children, children in order)":
    killed by a walk that reverses the children, or that visits a parent
    after its children."""
    got = _run_one(el("ol", None, el("li", None, tx("1"), el("li", None, tx("2"))), el("li", None, tx("3"))),
                   ["li"])
    assert got[0] == "<ol><li>1<li>2</li></li><li>3</li></ol>"
    assert got[1] == "123"
    assert got[2] == "Ok [<li>1<li>2</li></li>, <li>2</li>, <li>3</li>]"


def test_repro_void_element_has_no_end_tag() -> None:
    """"An element with a void name and no children ends there"; with
    children it is written with an end tag."""
    assert _run_one(el("p", None, el("br"), el("img", [("src", "a")])), ["p"])[0] == '<p><br><img src="a"></p>'
    assert _run_one(el("br", None, tx("x")), ["br"])[0] == "<br>x</br>"


def test_repro_raw_text_is_written_unchanged() -> None:
    """"the text of a `script` or `style` element is written unchanged":
    killed by a mutant that escapes it, and by one that escapes nothing."""
    got = _run_one(el("div", None, el("script", None, tx("a<b&&c")), el("style", None, tx(">")),
                      el("b", None, tx("a<b&c>"))), ["div"])
    assert got[0] == "<div><script>a<b&&c</script><style>></style><b>a&lt;b&amp;c&gt;</b></div>"


def test_repro_attribute_and_comment_escapes() -> None:
    """An attribute's value escapes `&`, `<`, `>` and `"`; a comment's text
    is written as it is held."""
    got = _run_one(el("a", [("t", 'a&<>"\'b')], cm("x<&>--y")), ["a"])
    assert got[0] == '<a t="a&amp;&lt;&gt;&quot;\'b"><!--x<&>--y--></a>'


def test_repro_descendant_combinator_needs_a_proper_ancestor() -> None:
    """"each a proper ancestor of the next": a `p` is not its own ancestor,
    so `p p` finds only the inner one."""
    got = _run_one(el("p", None, el("p", None, tx("x"))), ["p p", "p"])
    assert got[2] == "Ok [<p>x</p>]"
    assert got[3] == "Ok [<p><p>x</p></p>, <p>x</p>]"


def test_repro_descendant_combinator_reaches_any_depth() -> None:
    """Whitespace is the descendant combinator: `div p` finds a `p` inside a
    `span` inside a `div` (both earlier runtimes found none)."""
    assert _run_one(_NESTED, ["div p"])[2] == 'Ok [<p id="x">t</p>, <p>u</p>]'


def test_repro_class_match_is_by_word() -> None:
    """`.x` matches a class attribute holding the word `x`, not one holding
    `x` inside a longer word."""
    got = _run_one(el("div", None, el("p", [("class", "xy")]), el("p", [("class", "y x")])), [".x", ".y"])
    assert got[2] == 'Ok [<p class="y x"></p>]'
    assert got[3] == 'Ok [<p class="y x"></p>]'


def test_repro_id_and_attribute_match() -> None:
    got = _run_one(_NESTED, ["#x", "[id]", "[class]", "#"])
    assert got[2:5] == ['Ok [<p id="x">t</p>]', 'Ok [<p id="x">t</p>]',
                        'Ok [<div class="a b"><span><p id="x">t</p></span><p>u</p></div>]']


#: One selector the grammar does not read for each rule of it, and the
#: sentence spec §9.7.4's table gives it.
_REFUSED = {
    "empty": ("", "html_query: the selector is empty"),
    "only-whitespace": (" \t\n", "html_query: the selector is empty"),
    "dot-no-name": ("a .", 'html_query: "." at byte 2 is not followed by a name'),
    "hash-no-name": ("#", 'html_query: "#" at byte 0 is not followed by a name'),
    "bracket-no-name": ("[]", 'html_query: "[" at byte 0 is not followed by a name'),
    "bracket-not-closed": ("é [a", 'html_query: "[" at byte 3 is not followed by a name'),
    "child-combinator": ("a > b", 'html_query: unexpected ">" at byte 2 in the selector'),
    "universal": ("*", 'html_query: unexpected "*" at byte 0 in the selector'),
    "pseudo-class": ("a:hover", 'html_query: unexpected ":" at byte 1 in the selector'),
    "list": ("a,b", 'html_query: unexpected "," at byte 1 in the selector'),
    "two-simple-selectors": ("a.b", 'html_query: unexpected "." at byte 1 in the selector'),
    "control-character": ("a\x01", 'html_query: unexpected "\\u{1}" at byte 1 in the selector'),
    "delete": ("\x7f", 'html_query: unexpected "\\u{7F}" at byte 0 in the selector'),
}


@pytest.mark.parametrize("name", sorted(_REFUSED))
def test_repro_selector_refusal(name: str) -> None:
    """A selector outside the grammar is an `Err`, never an empty array."""
    selector, sentence = _REFUSED[name]
    assert _run_one(_NESTED, [selector])[2] == "Err " + sentence


# ---------------------------------------------------------------------------
# A name outside the grammar: html_to_string does not write the tree
# ---------------------------------------------------------------------------

_O3 = """
public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  IO.print(html_text(HtmlElement("a", map_insert(map_new(), "x\\"y", "1"), [HtmlText("t")])));
  IO.print("\\n");
  IO.print(html_to_string(HtmlElement("a", map_insert(map_new(), "x\\"y", "1"), [])))
}
"""

#: Trees each holding one name the grammar does not read.
_BADLY_NAMED = {
    "attr-quote": 'HtmlElement("a", map_insert(map_new(), "x\\"y", "1"), [])',
    "attr-space": 'HtmlElement("a", map_insert(map_new(), "x y", "1"), [])',
    "attr-empty": 'HtmlElement("a", map_insert(map_new(), "", "1"), [])',
    "attr-equals": 'HtmlElement("a", map_insert(map_new(), "a=b", "1"), [])',
    "name-empty": 'HtmlElement("", map_new(), [])',
    "name-digit-first": 'HtmlElement("1a", map_new(), [])',
    "name-colon": 'HtmlElement("o:p", map_new(), [])',
    "name-nested": 'HtmlElement("div", map_new(), [HtmlText("x"), HtmlElement("a b", map_new(), [])])',
}


def test_repro_a_name_outside_the_grammar_is_not_written() -> None:
    """Spec §9.7.4: `html_to_string` requires every name in the tree to be
    one the grammar reads.  The tree `html_parse` would refuse is never
    written; the program stops at the call, on every runtime."""
    compiled = _compiled(_O3, "html_o3.vera")
    ran = pipeline.run(compiled, budget_s=120)
    assert ran.stdout == "t\n"
    assert ran.trap is not None
    assert "html_to_string" in str(ran.trap)


@pytest.mark.parametrize("name", sorted(_BADLY_NAMED))
def test_repro_each_badly_named_tree_stops_the_call(name: str) -> None:
    source = ("public fn main(@Unit -> @Unit)\n  requires(true)\n  ensures(true)\n  effects(<IO>)\n{\n"
              f"  IO.print(html_to_string({_BADLY_NAMED[name]}))\n}}\n")
    ran = pipeline.run(_compiled(source, f"html_o3_{name}.vera"), budget_s=120)
    assert ran.stdout == ""
    assert ran.trap is not None


#: A script whose text holds its own end tag: written unchanged, the text
#: would end the element and the rest would be read as markup.
_BREAKOUT = ('HtmlElement("script", map_new(), '
             '[HtmlText("x</script><img src=q onerror=alert(1)>")])')


def _writes(tree: str) -> str:
    return ("public fn main(@Unit -> @Unit)\n  requires(true)\n  ensures(true)\n  effects(<IO>)\n{\n"
            f"  IO.print(html_to_string({tree}))\n}}\n")


def test_repro_raw_text_holding_its_end_tag_is_not_written() -> None:
    """A tree whose text would break out of its element is refused by
    `html_to_string`'s `requires`: a script whose text holds
    `</script>` stopped nothing, and wrote markup that runs."""
    ran = pipeline.run(_compiled(_writes(_BREAKOUT), "html_breakout.vera"), budget_s=120)
    assert ran.stdout == ""
    assert ran.trap is not None
    assert "Precondition violation in html_to_string" in str(ran.trap)


#: A page `html_parse` reads with an element inside `noscript` and markup
#: in the raw text of an `iframe` is written.
_PARSED_PAGE = 'public fn main(@Unit -> @Unit)\n  requires(true)\n  ensures(true)\n  effects(<IO>)\n{\n  match html_parse("<div><noscript><img src=\\"x\\"></noscript><iframe><b>y</b></iframe></div>") {\n    Ok(@HtmlNode) -> IO.print(html_to_string(@HtmlNode.0)),\n    Err(@String) -> IO.print(@String.0)\n  }\n}\n'


def test_repro_a_parsed_page_with_elements_in_noscript_is_written() -> None:
    ran = pipeline.run(_compiled(_PARSED_PAGE, "html_parsed_page.vera"), budget_s=120)
    assert ran.trap is None, ran.trap
    assert ran.stdout == ("<div><noscript><img src=\"x\"></noscript>"
                          "<iframe><b>y</b></iframe></div>")


#: A script inside a textarea, whose text closes the textarea: the script's
#: text is written as it is held, a tokenizer reads `<script>` as the
#: textarea's text, `</textarea>` ends it, and `<b>` is markup.
_TEXTAREA_BREAKOUT = ('HtmlElement("textarea", map_new(), [HtmlElement("script", map_new(), '
                      '[HtmlText("</textarea><b>x</b>")])])')


def test_repro_script_in_textarea_is_not_written() -> None:
    """A text element holds texts alone: a `script` inside a `textarea` was
    written, and its text closed the textarea."""
    ran = pipeline.run(_compiled(_writes(_TEXTAREA_BREAKOUT), "html_textarea_breakout.vera"),
                       budget_s=120)
    assert ran.stdout == "", ran.stdout
    assert ran.trap is not None
    assert "Precondition violation in html_to_string" in str(ran.trap)


def _call_obligations(source: str) -> list[tuple[str, str, str]]:
    """The calls' preconditions: `main` calls one function that writes one."""
    verified = pipeline.verify(source, budget_s=120)
    assert verified.ok, verified.errors
    return sorted((o["description"], o["status"], o["error_code"])
                  for o in verified.envelope()["obligations"] if o["kind"] == "call_pre")


def test_verify_reports_the_breakout_as_it_reports_a_bad_name() -> None:
    """`vera verify` reports the call's precondition on a tree whose raw
    text holds its end tag as it reports it on a tree with a bad name."""
    breakout = _call_obligations(_writes(_BREAKOUT))
    assert breakout == [("vera_html_writable(@HtmlNode.0)", "tier3", "E532")]
    assert breakout == _call_obligations(_writes(_BADLY_NAMED["attr-quote"]))


def test_the_names_the_grammar_reads_are_written() -> None:
    """The precondition holds for names at the edge of the grammar."""
    tree = el("a-1", [("é", "1"), ("x:y", "2"), ("-", "3"), ("\x01", "4")], el("Z", None, tx("t")))
    assert oracle.writable(tree)
    assert _run_one(tree, ["Z"])[0] == oracle.written(tree)


# ---------------------------------------------------------------------------
# A tree whose text or comment would break out of its place: refused
# ---------------------------------------------------------------------------

def _end_tag_spellings(raw: str) -> dict[str, str]:
    return {"lower": raw, "upper": raw.upper(), "mixed": raw[0].upper() + raw[1:]}


def _refused_trees() -> dict[str, oracle.Node]:
    trees: dict[str, oracle.Node] = {}
    for raw in sorted(oracle.RAW):
        for case, spelt in _end_tag_spellings(raw).items():
            for term, ch in _TERMINATORS.items():
                trees[f"end-tag-{raw}-{case}-{term}"] = el(raw, None, tx(f"a</{spelt}{ch}b"))
        # A parser reads the texts written one after another.
        trees[f"end-tag-{raw}-split"] = el(raw, None, tx(f"a</{raw[:3]}"), tx(f"{raw[3:]}>"))
        trees[f"end-tag-{raw}-deep"] = el("div", None, el("p", None, el(raw, None, tx(f"</{raw}>"))))
        trees[f"child-{raw}-element"] = el(raw, None, el("b", None, tx("x")))
        trees[f"child-{raw}-comment"] = el(raw, None, cm("x"))
        trees[f"child-{raw}-own-name"] = el(raw, None, el(raw))
        # Inside a `noscript`, its end tag; inside an `svg` or `math`, a "<"
        # that begins markup.
        trees[f"noscript-{raw}"] = el("noscript", None, el(raw, None, tx("a</noscript>")))
        trees[f"noscript-{raw}-deep"] = el(
            "NoScript", None, el("p", None, el(raw.upper(), None, tx("</NOSCRIPT "))))
        for around in sorted(oracle.FOREIGN):
            trees[f"{around}-{raw}"] = el(around, None, el(raw, None, tx("a<b")))
        trees[f"svg-{raw}-deep"] = el("SVG", None, el("p", None, el(raw, None, tx("a"), tx("<!"))))
    for start in ("a", "Z", "/", "!", "?"):
        trees[f"svg-markup-start-{ord(start)}"] = el("svg", None, el("style", None, tx("<" + start)))
    for raw in sorted(oracle.RAW):
        for around in ("svg", "math", "select"):
            for form, body in {"named": "a&lt;b", "bare": "&copy", "digit": "&0", "number": "&#"}.items():
                if (around, raw) != ("select", "script"):
                    trees[f"reference-{around}-{raw}-{form}"] = el(around, None, el(raw, None, tx(body)))
        if raw != "script":
            trees[f"select-{raw}"] = el("select", None, el(raw, None, tx("a<b")))
            trees[f"select-{raw}-deep"] = el(
                "Select", None, el("optgroup", None, el("option", None, el(raw.upper(), None, tx("</select>")))))
    trees["reference-split"] = el("svg", None, el("style", None, tx("a&"), tx("lt;")))
    for name, tree in {
            "alone": el("template", None, el("col")), "upper": el("TEMPLATE", None, el("COL")),
            "after-text": el("template", None, tx("a"), el("p"), el("col")),
            "in-link": el("template", None, el("Link", None, el("meta", None, el("col")))),
            "in-basefont": el("template", None, el("basefont", None, el("bgsound", None, el("base", None, el("col"))))),
            "nested": el("template", None, el("p", None, el("template", None, el("col")))),
            "children": el("template", None, el("col", None, tx("a")))}.items():
        trees[f"template-col-{name}"] = tree
    trees["frameset"] = el("frameset")
    trees["frameset-deep"] = doc(None, el("div", None, el("FrameSet", None, tx("a"))))
    trees["svg-end-inside-noscript"] = el("noscript", None, el("svg", None, el("style", None, tx("</p"))))
    for name in sorted(oracle.ESCAPABLE):
        trees[f"child-{name}-element"] = el(name, None, el("b", None, tx("x")))
        trees[f"child-{name}-comment"] = el(name, None, tx("a"), cm("x"))
        trees[f"child-{name}-upper"] = el(name.upper(), None, el("br"))
    for term, ch in _TERMINATORS.items():
        trees[f"script-hidden-{term}"] = el("script", None, tx(f"<!--<script{ch}b"))
        trees[f"noscript-comment-{term}"] = el("noscript", None, cm(f"</noscript{ch}b"))
    trees["script-hidden-later"] = el("script", None, tx("<!--a--> <!-- b <SCRIPT>"))
    trees["script-hidden-split"] = el("SCRIPT", None, tx("a<!"), tx("--b<scr"), tx("ipt>"))
    trees["script-hidden-after-another"] = el("script", None, tx("<!--<!--<script>"))
    trees["noscript-comment-deep"] = el("noscript", None, el("p", None, cm("a</NoScript>")))
    trees["plaintext-empty"] = el("plaintext")
    trees["plaintext-text"] = el("div", None, el("plaintext", None, tx("x")))
    trees["plaintext-upper"] = el("PlainText")
    trees["document-in-element"] = el("div", None, doc(None))
    trees["document-in-document"] = doc(None, tx("a"), doc("html"))
    trees["document-doctype-gt"] = doc("html>")
    for name, body in {"close": "a-->b", "three": "a--->b", "twice": "-->-->",
                       "bang-close": "a--!>b", "gt-first": ">a", "dash-gt-first": "->a",
                       "gt-only": ">", "dash-gt-only": "->"}.items():
        trees[f"comment-{name}"] = el("p", None, cm(body))
    trees["comment-top"] = cm("x-->y")
    return trees


_REFUSED_TREES = _refused_trees()

_REFUSAL = "Precondition violation in html_to_string"


def test_every_refused_tree_is_one_the_requires_refuses() -> None:
    """The oracle refuses each, and for each a tree that differs only in
    the refused piece is written: the cells test the piece."""
    assert [n for n, t in _REFUSED_TREES.items() if oracle.writable(t)] == []
    for raw in oracle.RAW:
        assert oracle.writable(el(raw, None, tx(f"a</{raw}\x0bb")))
        assert oracle.writable(el(raw, None, tx(f"a</{raw}x>b")))


@functools.cache
def _one() -> tuple[str, object]:
    source = DRIVER.split("private fn each")[0] + _KILLER_SOURCE
    return source, _compiled(source, "html_one.vera")


@pytest.mark.parametrize("name", sorted(_REFUSED_TREES))
def test_refused_tree(name: str, tmp_path: Path) -> None:
    """The program stops at the call with the contract's message, and
    writes nothing, on the native runtime, in Node and under WASI."""
    source, compiled = _one()
    stdin = _line(_REFUSED_TREES[name], ["p"]) + "\n"
    ran = pipeline.run(compiled, stdin=stdin, budget_s=120)
    assert ran.stdout == "", ran.stdout
    assert ran.trap is not None and _REFUSAL in str(ran.trap), ran.trap
    if HAS_EXNREF:
        wasm = tmp_path / "html_one.wasm"
        wasm.write_bytes(compiled.wasm_bytes)  # type: ignore[attr-defined]
        proc = run_harness(wasm, stdin=stdin)
        result = json.loads(proc.stdout)
        assert result["stdout"] == "", result
        assert _REFUSAL in json.dumps(result), result
    wasi = _wasi_proc(source, "html_one.vera", stdin, tmp_path)
    assert wasi.returncode != 0
    assert wasi.stdout == b""
    assert _REFUSAL.encode("utf-8") in wasi.stderr, wasi.stderr[-2000:]


# ---------------------------------------------------------------------------
# Depth: 20,000 levels on the native runtime, in Node and under WASI
# ---------------------------------------------------------------------------

_DEPTH = 20_000

_SHAPES = """
private fn nest(@HtmlNode, @Nat -> @HtmlNode)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  if @Nat.0 == 0 then {
    @HtmlNode.0
  } else {
    let @HtmlNode = HtmlElement("div", map_insert(map_new(), "class", "c"), [@HtmlNode.0]);
    nest(@HtmlNode.0, @Nat.0 - 1)
  }
}

private fn flat(@Array<HtmlNode>, @Nat -> @HtmlNode)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  if @Nat.0 == 0 then {
    HtmlElement("body", map_new(), @Array<HtmlNode>.0)
  } else {
    let @HtmlNode = HtmlElement("p", map_insert(map_new(), "class", "x y"), [HtmlText("some text & more <here>"), HtmlElement("br", map_new(), []), HtmlComment("c")]);
    flat(array_append(@Array<HtmlNode>.0, @HtmlNode.0), @Nat.0 - 1)
  }
}

private fn count(@Result<Array<HtmlNode>, String> -> @Nat)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @Result<Array<HtmlNode>, String>.0 {
    Ok(@Array<HtmlNode>) -> array_length(@Array<HtmlNode>.0),
    Err(@String) -> 0
  }
}

private fn reader(@String, @HtmlNode -> @Nat)
  requires(true)
  ensures(true)
  effects(pure)
{
  if @String.0 == "s" then {
    string_length(html_to_string(@HtmlNode.0))
  } else {
    if @String.0 == "t" then {
      string_length(html_text(@HtmlNode.0))
    } else {
      if @String.0 == "q" then {
        count(html_query(@HtmlNode.0, "div div"))
      } else {
        count(html_query(@HtmlNode.0, "body .y"))
      }
    }
  }
}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<Diverge, IO>)
{
  let @Array<String> = string_split(result_unwrap_or(IO.read_line(()), ""), " ");
  let @Nat = match parse_nat(if array_length(@Array<String>.0) > 2 then { @Array<String>.0[2] } else { "0" }) {
    Ok(@Nat) -> @Nat.0,
    Err(@String) -> 0
  };
  let @String = if array_length(@Array<String>.0) > 1 then { @Array<String>.0[1] } else { "" };
  let @HtmlNode = if array_length(@Array<String>.0) > 0 && @Array<String>.0[0] == "flat" then {
    flat([], @Nat.0)
  } else {
    nest(HtmlText("x"), @Nat.0)
  };
  IO.print(nat_to_string(reader(@String.0, @HtmlNode.0)))
}
"""


def _nest(n: int) -> oracle.Node:
    tree = tx("x")
    for _ in range(n):
        tree = el("div", [("class", "c")], tree)
    return tree


def _flat(n: int) -> oracle.Node:
    p = el("p", [("class", "x y")], tx("some text & more <here>"), el("br"), cm("c"))
    return el("body", None, *([p] * n))


def _shape_expected(shape: str, reader: str, n: int) -> int:
    """What the shapes driver prints, by formula: `nest` is too deep for the
    oracle's recursion at 20,000 (`test_the_shape_formulas_agree_with_the_oracle`)."""
    if shape == "nest":
        return {"s": 21 * n + 1, "t": 1, "q": max(n - 1, 0), "c": 0}[reader]
    return {"s": (len(oracle.written(_flat(1)).encode("utf-8")) - 13) * n + 13,
            "t": len("some text & more <here>") * n, "q": 0, "c": n}[reader]


@pytest.mark.parametrize("n", [0, 1, 7])
@pytest.mark.parametrize("reader", ["s", "t", "q", "c"])
@pytest.mark.parametrize("shape", ["nest", "flat"])
def test_the_shape_formulas_agree_with_the_oracle(shape: str, reader: str, n: int) -> None:
    tree = _nest(n) if shape == "nest" else _flat(n)
    by_oracle = {"s": len(oracle.written(tree).encode("utf-8")),
                 "t": len(oracle.text(tree).encode("utf-8")),
                 "q": len(oracle.query(tree, "div div")[1]),
                 "c": len(oracle.query(tree, "body .y")[1])}[reader]
    assert _shape_expected(shape, reader, n) == by_oracle


@pytest.mark.parametrize("reader", ["s", "t", "q"])
def test_repro_depth_20000_native(reader: str) -> None:
    ran = pipeline.run(_compiled(_SHAPES, "html_shapes.vera"), stdin=f"nest {reader} {_DEPTH}\n",
                       budget_s=600).execution
    assert ran.stdout == str(_shape_expected("nest", reader, _DEPTH))


@pytest.mark.parametrize("reader", ["s", "t", "q"])
def test_repro_depth_20000_wasi(reader: str, tmp_path: Path) -> None:
    proc = _wasi_proc(_SHAPES, "html_shapes.vera", f"nest {reader} {_DEPTH}\n", tmp_path)
    assert proc.returncode == 0, proc.stderr[-2000:].decode("utf-8", "replace")
    # `vera run` ends the output with a line end when the program did not.
    assert pipeline.written_text(proc.stdout).rstrip("\n") == str(_shape_expected("nest", reader, _DEPTH))


@needs_node
@pytest.mark.parametrize("reader", ["s", "t", "q"])
def test_repro_depth_20000_node(reader: str, tmp_path: Path) -> None:
    got = _browser(_SHAPES, "html_shapes.vera", f"nest {reader} {_DEPTH}\n", 1, tmp_path)
    assert got == [str(_shape_expected("nest", reader, _DEPTH))]


# ---------------------------------------------------------------------------
# The cost gates: bytes as the tree grows, fuel as it deepens
# ---------------------------------------------------------------------------

_COST_SMALL = 25
_COST_FACTOR = 8


@functools.cache
def _counted(source: str, name: str):
    """*source* compiled once with the work counters in: they are a
    compile-time switch, so the environment holds only for the compile."""
    with pytest.MonkeyPatch.context() as patch:
        patch.setenv("VERA_WORK_COUNTERS", "1")
        compiled = pipeline.compile(source, file=name)
    assert compiled.ok, compiled
    return compiled


@functools.cache
def _work_of(source: str, name: str, stdin: str, expected: str) -> dict[str, int]:
    """The work counters of a run of *source* that prints *expected*."""
    ran = pipeline.run(_counted(source, name), stdin=stdin, budget_s=300).execution
    assert ran.stdout == expected, (stdin, ran.stdout[:500])
    return dict(ran.work)


def _work(shape: str, reader: str, n: int) -> dict[str, int]:
    return _work_of(_SHAPES, "html_shapes_cost.vera", f"{shape} {reader} {n}\n",
                    str(_shape_expected(shape, reader, n)))


@pytest.mark.parametrize("counter", ["alloc_bytes", "copied_bytes"])
@pytest.mark.parametrize("reader", ["s", "t", "q", "c"])
@pytest.mark.parametrize("shape", ["nest", "flat"])
def test_costs_grow_linearly(shape: str, reader: str, counter: str) -> None:
    """Eight times the tree costs at most sixteen times the bytes, building
    the tree included: no step copies the steps or the pieces before it."""
    base = 20 * _COST_SMALL if shape == "nest" else _COST_SMALL
    small = _work(shape, reader, base)
    large = _work(shape, reader, base * _COST_FACTOR)
    assert large[counter] / max(small[counter], 1) <= 16, (shape, reader, counter, small, large)


def test_collector_work_per_allocated_byte_is_bounded() -> None:
    large = _work("flat", "s", _COST_SMALL * _COST_FACTOR)
    per = (large["walked_bytes"] + large["marked_bytes"]) / large["alloc_bytes"]
    assert per <= 6, (per, large)


#: The time gate's smaller depth; the larger is four times it.
_FUEL_DEPTH = 4000

#: How many times four times its cost at depth n a cell may cost at 4n (the
#: Markdown instrument's bound and reason: the collector's runs fall at
#: different points at the two depths).
_FUEL_FACTOR = 2

#: The fuel each measured run starts with: more than any cell burns.
_FUEL_TANK = 1 << 62


def _fuel_of(source: str, name: str, stdin: str, expected: str) -> int:
    """The engine's fuel a run of *source* that prints *expected* burns: one
    unit for each WebAssembly instruction it runs, the collector's included,
    so the same count on every run and every machine."""
    tanks: list[wasmtime.Store] = []

    class Fuelled(wasmtime.Config):  # type: ignore[misc]
        def __init__(self) -> None:
            super().__init__()
            self.consume_fuel = True

    class Metered(wasmtime.Store):  # type: ignore[misc]
        def __init__(self, *args: object, **kwargs: object) -> None:
            super().__init__(*args, **kwargs)
            self.set_fuel(_FUEL_TANK)
            tanks.append(self)

    with pytest.MonkeyPatch.context() as patch:
        patch.setattr(wasmtime, "Config", Fuelled)
        patch.setattr(wasmtime, "Store", Metered)
        ran = pipeline.run(_compiled(source, name), stdin=stdin, budget_s=300).execution
    assert ran.stdout == expected, (stdin, ran.stdout[:500])
    return _FUEL_TANK - tanks[0].get_fuel()


def _fuel(shape: str, reader: str, n: int) -> int:
    return _fuel_of(_SHAPES, "html_shapes.vera", f"{shape} {reader} {n}\n",
                    str(_shape_expected(shape, reader, n)))


def test_repro_no_reader_grows_faster_than_its_depth() -> None:
    """Each reader at four times the depth runs at most `_FUEL_FACTOR` times
    four times the instructions: a walk that rereads its frames, or an
    append that checks the whole array, allocates nothing more and only its
    time grows."""
    over = {}
    for shape in ("nest", "flat"):
        for reader in ("s", "t", "q", "c"):
            small, large = _fuel(shape, reader, _FUEL_DEPTH), _fuel(shape, reader, 4 * _FUEL_DEPTH)
            if large > _FUEL_FACTOR * 4 * small:
                over[(shape, reader)] = (small, large, round(large / small, 2))
    assert not over, over


# ---------------------------------------------------------------------------
# Eager collection
# ---------------------------------------------------------------------------

def test_eager_collection_sample(monkeypatch: pytest.MonkeyPatch) -> None:
    """A sample of cells with a collection on every allocation."""
    monkeypatch.setenv("VERA_EAGER_GC", "1")
    compiled = pipeline.compile(DRIVER, file="html_driver_eager.vera")
    assert compiled.ok, compiled
    cells = _cells()
    names = sorted(cells)[::23]
    ran = pipeline.run(compiled, stdin=_stdin([_line(*cells[n]) for n in names]), budget_s=900)
    got = _lines(ran.execution.stdout, len(names))
    assert got == [_expected(*cells[n]) for n in names]
