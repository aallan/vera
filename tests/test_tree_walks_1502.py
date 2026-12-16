"""Every JSON, HTML and Markdown tree walk follows any depth and width (#1502 part 2).

The host marshals a tree into the module's heap (`json_parse`, `html_parse`,
`md_parse`), reads one out of it (`json_stringify`, `html_to_string`,
`html_text`, `html_query`, `md_render`, `md_has_heading`,
`md_has_code_block`, `md_extract_code_blocks`), and checks one against the
JSON domain.  Each walk was a recursion over the tree, natively and in the
browser runtime, which ended at Python's recursion limit or the JavaScript
call stack (a trap on a total signature, an `Err` on a failure-valued
one), and the writers held their roots on the shadow stack, whose 4,096
slots a wide or deep tree overflowed.  Every walk is now a loop over an
explicit stack, and the writers' roots live in a heap block that one
shadow slot roots (`_HostRoots` natively, `HostRoots` in the browser).

The class is every tree built-in, on either host, at any depth or width.
`test_a_tree_builtin_follows_any_depth_and_width` is its instrument: each
built-in by shape (deep, wide), size (100 to 20,000; a flat array of
2,500 and 50,000 objects; `html_query` on 50, 100 and 1,000 nested
matches), host and collector (ordinary, and `VERA_EAGER_GC=1`, which
collects on every allocation).  Every cell prints a value of the declared
type, and the test computes the text or count it must equal itself, with
no host code.  Eager cells stop at 1,000, and at 5,000 for the deep rows
(past the shadow stack's 4,096 slots): every collection marks the whole
live heap, so one eager cell at 5,000 wide costs about 16 s.

The libraries the walks call are outside the class: `json.loads`, which
stops at the interpreter's C recursion check, at a depth that differs by
platform and Python version, and Vera's Markdown parser (a recursive
descent that stops at Python's recursion limit natively, and at V8's stack
in the browser).  Where one gives up on valid input, the failure-valued
built-in returns the `Err` part 1 of #1502 gave it.  A cell pins the value
only below the depth every supported host follows, and the `Err` only past
the depth every one refuses; between them it accepts either
(`LIBRARY_LIMITS`).

`html_parse` is held by a round trip: a generated well-formed tree,
written out by the test, must parse back to itself, natively; the browser
runtime parses with `DOMParser`, which Node does not have, so there it is
held to the `Err` it returns, and its serialiser and query to the same
trees built as values.

`test_a_generated_document_reads_as_it_did_before` is the differential:
seeded generated documents (JSON, Markdown, built HTML), through every tree
built-in, on both hosts, must print what the recursive walks printed,
pinned as a digest computed at the commit before this change (the test
imports nothing from it).
"""

from __future__ import annotations

import contextlib
import functools
import hashlib
import json
import os
import random
import shutil
import subprocess
from collections.abc import Callable, Iterator
from dataclasses import dataclass
from pathlib import Path

import pytest

from tests import pipeline

pytestmark = [
    pytest.mark.matrix(decides=[
        "vera/runtime/heap.py",
        "vera/runtime/json.py",
        "vera/runtime/html.py",
        "vera/runtime/md.py",
        "vera/wasm/json_serde.py",
        "vera/wasm/html_serde.py",
        "vera/wasm/markdown.py",
        "vera/markdown.py",
        "vera/browser/runtime.mjs",
    ]),
]

ROOT = Path(__file__).resolve().parent.parent
HARNESS = ROOT / "vera" / "browser" / "harness.mjs"
NODE = shutil.which("node")

_HELPERS = r"""
private fn show_json(@Result<Json, String> -> @String)
  requires(true) ensures(true) effects(pure)
{
  match @Result<Json, String>.0 {
    Ok(@Json) -> json_stringify(@Json.0),
    Err(@String) -> string_concat("Err: ", @String.0)
  }
}

private fn show_md(@Result<MdBlock, String> -> @String)
  requires(true) ensures(true) effects(pure)
{
  match @Result<MdBlock, String>.0 {
    Ok(@MdBlock) -> md_render(@MdBlock.0),
    Err(@String) -> string_concat("Err: ", @String.0)
  }
}

private fn html_or_err(@Result<HtmlNode, String> -> @HtmlNode)
  requires(true) ensures(true) effects(pure)
{
  match @Result<HtmlNode, String>.0 {
    Ok(@HtmlNode) -> @HtmlNode.0,
    Err(@String) -> HtmlText(string_concat("Err: ", @String.0))
  }
}

private fn yes_no(@Bool -> @String)
  requires(true) ensures(true) effects(pure)
{ if @Bool.0 then { "true" } else { "false" } }

private fn count(@Int -> @String)
  requires(true) ensures(true) effects(pure)
{ int_to_string(@Int.0) }

private fn wrap_json(@Json, @Nat -> @Json)
  requires(true) ensures(true) decreases(@Nat.0) effects(pure)
{ if @Nat.0 == 0 then { @Json.0 } else { wrap_json(JArray([@Json.0]), @Nat.0 - 1) } }

private fn wrap_html(@HtmlNode, @Nat -> @HtmlNode)
  requires(true) ensures(true) decreases(@Nat.0) effects(pure)
{
  if @Nat.0 == 0 then { @HtmlNode.0 }
  else { wrap_html(HtmlElement("b", map_new(), [@HtmlNode.0]), @Nat.0 - 1) }
}

private fn wrap_quote(@MdBlock, @Nat -> @MdBlock)
  requires(true) ensures(true) decreases(@Nat.0) effects(pure)
{ if @Nat.0 == 0 then { @MdBlock.0 } else { wrap_quote(MdBlockQuote([@MdBlock.0]), @Nat.0 - 1) } }

private fn wrap_emph(@MdInline, @Nat -> @MdInline)
  requires(true) ensures(true) decreases(@Nat.0) effects(pure)
{ if @Nat.0 == 0 then { @MdInline.0 } else { wrap_emph(MdEmph([@MdInline.0]), @Nat.0 - 1) } }

private fn wide_json(@Nat -> @Json)
  requires(true) ensures(true) effects(pure)
{ JArray(array_map(array_range(0, @Nat.0), fn(@Int -> @Json) effects(pure) { JNumber(1.0) })) }

private fn wide_html(@Nat -> @HtmlNode)
  requires(true) ensures(true) effects(pure)
{
  HtmlElement("div", map_new(), array_map(array_range(0, @Nat.0),
    fn(@Int -> @HtmlNode) effects(pure) { HtmlElement("p", map_new(), [HtmlText("x")]) }))
}

private fn wide_md(@Nat -> @MdBlock)
  requires(true) ensures(true) effects(pure)
{
  MdDocument(array_map(array_range(0, @Nat.0),
    fn(@Int -> @MdBlock) effects(pure) { MdParagraph([MdText("x")]) }))
}

private fn wide_code(@Nat -> @MdBlock)
  requires(true) ensures(true) effects(pure)
{
  MdDocument(array_map(array_range(0, @Nat.0),
    fn(@Int -> @MdBlock) effects(pure) { MdCodeBlock("v", "y") }))
}

private fn wide_report(@HtmlNode -> @String)
  requires(true) ensures(true) effects(pure)
{
  string_join([
    count(array_length(html_query(@HtmlNode.0, "p"))),
    count(array_length(html_query(@HtmlNode.0, "p p"))),
    html_text(@HtmlNode.0),
    html_to_string(@HtmlNode.0)
  ], ":")
}

private fn nested_report(@HtmlNode -> @String)
  requires(true) ensures(true) effects(pure)
{
  string_join([
    count(array_length(html_query(@HtmlNode.0, "div"))),
    count(array_length(html_query(@HtmlNode.0, "span"))),
    count(array_length(html_query(@HtmlNode.0, "span div"))),
    count(array_length(html_query(@HtmlNode.0, "span span"))),
    html_to_string(@HtmlNode.0)
  ], ":")
}

private fn children_at(@HtmlNode, @String -> @String)
  requires(true) ensures(true) effects(pure)
{ count(array_length(html_query(@HtmlNode.0, @String.0))) }

private fn text_at(@HtmlNode, @String -> @String)
  requires(true) ensures(true) effects(pure)
{
  if array_length(html_query(@HtmlNode.0, @String.0)) == 1
  then { html_text(html_query(@HtmlNode.0, @String.0)[0]) }
  else { string_concat("matches: ", count(array_length(html_query(@HtmlNode.0, @String.0)))) }
}

private fn query_summary(@Array<HtmlNode> -> @String)
  requires(true) ensures(true) effects(pure)
{
  if array_length(@Array<HtmlNode>.0) == 0 then { "0" }
  else {
    string_join([
      count(array_length(@Array<HtmlNode>.0)),
      count(string_length(html_to_string(@Array<HtmlNode>.0[array_length(@Array<HtmlNode>.0) - 1]))),
      count(string_length(html_to_string(@Array<HtmlNode>.0[0])))
    ], ":")
  }
}
"""

#: The sizes every row runs at: depth for a deep row, width for a wide one.
SIZES = (100, 500, 1_000, 5_000, 20_000)

_NESTED = "it is nested more deeply than this host can follow"


def _refusal(builtin: str) -> str:
    return f"Err: {builtin} cannot process this input on this host: {_NESTED}"


#: Where a library the walk calls gives up on valid input, so the
#: failure-valued built-in returns its `Err`: (the largest size every
#: supported host follows, the smallest size every one refuses).  Between
#: the two a cell accepts either the value or the `Err`, since where the
#: library stops depends on the platform, not on the walk.
#:
#: - `json.loads` stops at the interpreter's C recursion check (CPython's
#:   own source): 3.11 counts against `sys.getrecursionlimit()`, 1,000,
#:   less the frames already running; 3.12 and 3.13 against a C limit of
#:   10,000 on Linux and macOS and 3,000 on Windows (`Include/cpython/
#:   pystate.h`); 3.14 against the thread's own stack (about 116,000 levels
#:   in an 8 MiB stack on this Mac).  So 500 levels parse everywhere and a
#:   million are refused everywhere.
#: - Vera's Markdown parser is a recursive descent in Python: one level of
#:   `>` or `- ` is at least one Python frame, counted against
#:   `sys.getrecursionlimit()`, 1,000 on every platform and version, so
#:   500 levels parse and 1,000 are refused everywhere.
#: - The browser runtime's Markdown parser recurses in JavaScript, on V8's
#:   own stack limit (measured to give up between 2,000 and 3,000 levels
#:   under Node 22): 1,000 parse and 20,000 are refused.  The browser's
#:   JSON scanner is iterative and has no depth.
LIBRARY_LIMITS = {
    ("json", "native"): (500, 1_000_000),
    ("md", "native"): (500, 1_000),
    ("md", "browser"): (1_000, 20_000),
}


@dataclass(frozen=True)
class Row:
    """One built-in, one shape: the Vera expression a size makes, and the
    text that expression prints, computed here."""

    expr: Callable[[int], str]
    expected: Callable[[int], str]
    sizes: tuple[int, ...] = SIZES
    hosts: tuple[str, ...] = ("native", "browser")
    #: The library this row's parse calls, keying LIBRARY_LIMITS.
    library: str | None = None
    #: The built-in whose `Err` a size past the library's depth returns.
    refuser: str = ""
    #: Whether the row's eager-GC cells include 5,000 (past the shadow
    #: stack's 4,096 slots).
    eager_past_the_shadow_stack: bool = False

    def eager_sizes(self) -> tuple[int, ...]:
        top = 5_000 if self.eager_past_the_shadow_stack else 1_000
        return tuple(n for n in self.sizes if n <= top)


def _lit(text: str) -> str:
    """*text* as a Vera string literal."""
    out = []
    for ch in text:
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\t":
            out.append("\\t")
        elif ch == "\r":
            out.append("\\r")
        elif ord(ch) < 0x20 or ord(ch) > 0x7E:
            out.append(f"\\u{{{ord(ch):X}}}")
        else:
            out.append(ch)
    return '"' + "".join(out) + '"'


def _rep(text: str, n: int) -> str:
    """A Vera expression for *text* repeated *n* times (so a cell's source
    stays small at any size)."""
    return f"string_repeat({_lit(text)}, {n})"


def _cat(*parts: str) -> str:
    return "string_join([" + ", ".join(parts) + '], "")'


#: Literals the rows and generators quote (an f-string cannot hold them on
#: Python 3.11).
_KEY = '{"k": '
_MEMBER = '{"k": 1}'
_P = '<p a="1">x</p>'
_TEXTS = ["x", "a & b", "1 < 2", 'q"q', "caf\u00e9"]
_ATTR_VALUES = ["c0", "c1 c2", "i1", 'a"b']

ROWS: dict[str, Row] = {
    "json_parse_deep_arrays": Row(
        lambda n: f"show_json(json_parse({_cat(_rep('[', n), _rep(']', n))}))",
        lambda n: "[" * n + "]" * n,
        library="json", refuser="json_parse", eager_past_the_shadow_stack=True),
    "json_parse_deep_objects": Row(
        lambda n: f"show_json(json_parse({_cat(_rep(_KEY, n), _lit('1'), _rep('}', n))}))",
        lambda n: '{"k":' * n + "1" + "}" * n,
        library="json", refuser="json_parse"),
    "json_parse_past_every_limit": Row(
        # A million levels: past where `json.loads` stops on every
        # supported platform and Python version (LIBRARY_LIMITS).
        lambda n: f"show_json(json_parse({_cat(_rep('[', n), _rep(']', n))}))",
        lambda n: "[" * n + "]" * n,
        sizes=(1_000_000,), hosts=("native",), library="json", refuser="json_parse"),
    "json_parse_flat_objects": Row(
        lambda n: f"show_json(json_parse({_cat(_lit('['), _rep(_MEMBER + ',', n - 1), _lit(_MEMBER + ']'))}))",
        lambda n: "[" + ",".join(['{"k":1}'] * n) + "]",
        sizes=(100, 500, 1_000, 2_500, 5_000, 20_000, 50_000)),
    "json_stringify_deep": Row(
        lambda n: f"json_stringify(wrap_json(JNull, {n}))",
        lambda n: "[" * n + "null" + "]" * n,
        eager_past_the_shadow_stack=True),
    "json_stringify_wide": Row(
        lambda n: f"json_stringify(wide_json({n}))",
        lambda n: "[" + ",".join(["1"] * n) + "]"),
    "html_parse_deep": Row(
        lambda n: f"html_to_string(html_or_err(html_parse({_cat(_rep('<b>', n), _lit('x'), _rep('</b>', n))})))",
        lambda n: "<b>" * n + "x" + "</b>" * n,
        hosts=("native",), eager_past_the_shadow_stack=True),
    "html_parse_deep_with_siblings": Row(
        # Deep by real nesting, with a sibling at every level: each `<div>`
        # holds a closed `<span>` and then the next `<div>`.  No `<div>` or
        # `<span>` is inside a `<span>`, which a builder that left an
        # element open past its end tag would put there.
        lambda n: (f"nested_report(html_or_err(html_parse("
                   f"{_cat(_rep('<div><span>y</span>', n), _lit('x'), _rep('</div>', n))})))"),
        lambda n: f"{n}:{n}:0:0:" + "<div><span>y</span>" * n + "x" + "</div>" * n,
        hosts=("native",), eager_past_the_shadow_stack=True),
    "html_parse_wide": Row(
        # The count of `<p>`, the count of `<p>` inside a `<p>` (none: the
        # siblings are siblings, not a chain 20,000 deep), the text and the
        # document as it was written.
        lambda n: f"wide_report(html_or_err(html_parse({_cat(_lit('<div>'), _rep(_P, n), _lit('</div>'))})))",
        lambda n: f"{n}:0:" + "x" * n + ":<div>" + _P * n + "</div>",
        hosts=("native",)),
    "html_to_string_deep": Row(
        lambda n: f'html_to_string(wrap_html(HtmlText("x"), {n}))',
        lambda n: "<b>" * n + "x" + "</b>" * n,
        eager_past_the_shadow_stack=True),
    "html_to_string_wide": Row(
        lambda n: f"html_to_string(wide_html({n}))",
        lambda n: "<div>" + "<p>x</p>" * n + "</div>"),
    "html_text_deep": Row(
        lambda n: f'html_text(wrap_html(HtmlText("x"), {n}))',
        lambda n: "x"),
    "html_text_wide": Row(
        lambda n: f"html_text(wide_html({n}))",
        lambda n: "x" * n),
    "html_query_nested_matches": Row(
        # The count, then the text length of the last match (the innermost
        # `<b>x</b>`) and of the first (the whole tree): the matches are
        # the tree's own nodes, in document order.
        lambda n: f'query_summary(html_query(wrap_html(HtmlText("x"), {n}), "b"))',
        lambda n: f"{n}:8:{7 * n + 1}",
        sizes=(50, 100, 500, 1_000, 5_000, 20_000), eager_past_the_shadow_stack=True),
    "html_query_wide": Row(
        lambda n: f'query_summary(html_query(wide_html({n}), "p"))',
        lambda n: f"{n}:8:8"),
    "md_parse_deep_quotes": Row(
        lambda n: f"show_md(md_parse({_cat(_rep('>', n), _lit(' x'))}))",
        lambda n: "> " * n + "x",
        library="md", refuser="md_parse"),
    "md_parse_deep_lists": Row(
        lambda n: f"show_md(md_parse({_cat(_rep('- ', n), _lit('x'))}))",
        lambda n: "- " * n + "x",
        library="md", refuser="md_parse"),
    "md_parse_wide": Row(
        lambda n: f"show_md(md_parse({_rep(chr(120) + chr(10) + chr(10), n)}))",
        lambda n: "\n\n".join(["x"] * n)),
    "md_render_deep_quotes": Row(
        lambda n: f'md_render(wrap_quote(MdParagraph([MdText("x")]), {n}))',
        lambda n: "> " * n + "x",
        eager_past_the_shadow_stack=True),
    "md_render_deep_emph": Row(
        lambda n: f'md_render(MdParagraph([wrap_emph(MdText("x"), {n})]))',
        lambda n: "*" * n + "x" + "*" * n),
    "md_render_wide": Row(
        lambda n: f"md_render(wide_md({n}))",
        lambda n: "\n\n".join(["x"] * n)),
    "md_has_heading_deep": Row(
        lambda n: f'yes_no(md_has_heading(wrap_quote(MdHeading(2, [MdText("x")]), {n}), 2))',
        lambda n: "true"),
    "md_has_code_block_deep": Row(
        lambda n: f'yes_no(md_has_code_block(wrap_quote(MdCodeBlock("v", "y"), {n}), "v"))',
        lambda n: "true"),
    "md_has_code_block_wide": Row(
        lambda n: f'yes_no(md_has_code_block(wide_code({n}), "v"))',
        lambda n: "true"),
    "md_extract_code_blocks_deep": Row(
        lambda n: (f'string_join(md_extract_code_blocks('
                   f'wrap_quote(MdCodeBlock("v", "y"), {n}), "v"), ",")'),
        lambda n: "y"),
    "md_extract_code_blocks_wide": Row(
        lambda n: f'count(array_length(md_extract_code_blocks(wide_code({n}), "v")))',
        lambda n: f"{n}"),
}


def _expected(row: Row, n: int, host: str) -> tuple[str, ...]:
    """What the cell may print: the value, the library's `Err`, or either
    where the size lies between what every host follows and what every
    host refuses."""
    limits = LIBRARY_LIMITS.get((row.library or "", host))
    if limits is None or n <= limits[0]:
        return (row.expected(n),)
    if n >= limits[1]:
        return (_refusal(row.refuser),)
    return (row.expected(n), _refusal(row.refuser))


@contextlib.contextmanager
def _collector(eager: bool) -> Iterator[None]:
    """`VERA_EAGER_GC` is read as `$alloc` is emitted, so it is set for the
    compile alone."""
    saved = os.environ.get("VERA_EAGER_GC")
    if eager:
        os.environ["VERA_EAGER_GC"] = "1"
    else:
        os.environ.pop("VERA_EAGER_GC", None)
    try:
        yield
    finally:
        if saved is None:
            os.environ.pop("VERA_EAGER_GC", None)
        else:
            os.environ["VERA_EAGER_GC"] = saved


def _program(cells: dict[str, str]) -> str:
    fns = [
        f"public fn {name}(@Unit -> @Unit)\n"
        f"  requires(true) ensures(true) effects(<IO>)\n"
        f"{{ IO.print({expr}) }}\n"
        for name, expr in cells.items()
    ]
    return _HELPERS + "\n" + "\n".join(fns)


@functools.lru_cache(maxsize=None)
def _row_module(name: str, eager: bool) -> pipeline.Compiled:
    row = ROWS[name]
    with _collector(eager):
        compiled = pipeline.compile(
            _program({f"c{n}": row.expr(n) for n in row.sizes}), file=f"{name}.vera")
    assert compiled.ok, compiled.diagnostics
    return compiled


@dataclass
class Outcome:
    stdout: str
    trap: str | None


#: A stand-in for `DOMParser` under Node, for the browser runtime's own
#: code behind `html_parse` (`domToHtml`, `writeHtml`, the binding's
#: roots), which no other cell reaches: Node has no `DOMParser`.  It reads
#: only what the generators here write (well-formed tags, double-quoted
#: attributes, the five escapes, comments, the void elements) into nodes
#: shaped as the DOM's are, under a `body`, as `parseFromString` puts a
#: fragment.  It is a fixture for the walk and the marshalling, not a model
#: of a browser's parser: what a browser builds from other input is not
#: held here.
_DOM_SHIM = r"""
const VOID = new Set(['area','base','br','col','embed','hr','img','input','link','meta','param','source','track','wbr']);
const decode = (s) => s.replace(/&(amp|lt|gt|quot|#39);/g, (_, e) =>
  ({amp: '&', lt: '<', gt: '>', quot: '"', '#39': "'"})[e]);
function element(name, attrs) {
  return { nodeType: 1, tagName: name.toUpperCase(), attributes: attrs, childNodes: [] };
}
globalThis.DOMParser = class {
  parseFromString(text) {
    const body = element('body', []);
    const open = [body];
    const top = () => open[open.length - 1];
    let i = 0;
    while (i < text.length) {
      if (text.startsWith('<!--', i)) {
        const end = text.indexOf('-->', i + 4);
        top().childNodes.push({ nodeType: 8, textContent: text.slice(i + 4, end) });
        i = end + 3;
      } else if (text.startsWith('</', i)) {
        const end = text.indexOf('>', i);
        const name = text.slice(i + 2, end).toLowerCase();
        while (open.length > 1) { const el = open.pop(); if (el.tagName.toLowerCase() === name) break; }
        i = end + 1;
      } else if (text[i] === '<') {
        const m = /^<([a-zA-Z][a-zA-Z0-9]*)((?:\s+[^\s=>]+(?:="[^"]*")?)*)\s*>/.exec(text.slice(i));
        const attrs = [];
        for (const a of m[2].matchAll(/([^\s=>]+)(?:="([^"]*)")?/g)) {
          attrs.push({ name: a[1].toLowerCase(), value: decode(a[2] || '') });
        }
        const el = element(m[1].toLowerCase(), attrs);
        top().childNodes.push(el);
        if (!VOID.has(m[1].toLowerCase())) open.push(el);
        i += m[0].length;
      } else {
        let end = text.indexOf('<', i);
        if (end < 0) end = text.length;
        top().childNodes.push({ nodeType: 3, textContent: decode(text.slice(i, end)) });
        i = end;
      }
    }
    return { body };
  }
};
"""


def _run(compiled: pipeline.Compiled, fn: str, host: str, tmp_path: Path) -> Outcome:
    """Run *fn*: natively, in the browser runtime under Node (`browser`), or
    there with `_DOM_SHIM` loaded first (`browser+dom`)."""
    if host == "native":
        ran = pipeline.run(compiled, fn)
        if ran.trap is not None:
            return Outcome(ran.trap.stdout, f"{ran.trap.kind}: {ran.trap}")
        return Outcome(ran.stdout, None)
    if NODE is None:
        pytest.skip("Node.js is not on PATH")
    wasm = tmp_path / "m.wasm"
    wasm.write_bytes(compiled.result.wasm_bytes)
    preload: list[str] = []
    if host == "browser+dom":
        shim = tmp_path / "dom_shim.mjs"
        shim.write_text(_DOM_SHIM, encoding="utf-8")
        preload = ["--import", shim.as_uri()]
    proc = subprocess.run(
        [NODE, "--experimental-wasm-exnref", *preload, str(HARNESS), str(wasm), "--fn", fn],
        capture_output=True, text=True, encoding="utf-8", timeout=300, check=False)
    assert proc.returncode == 0, proc.stderr
    out = json.loads(proc.stdout)
    if out.get("error"):
        return Outcome(out.get("stdout", ""), f"{out.get('trapKind')}: {out['error']}")
    return Outcome(out.get("stdout", ""), None)


def _cells() -> list[object]:
    params: list[object] = []
    for name, row in ROWS.items():
        for eager in (False, True):
            for n in (row.eager_sizes() if eager else row.sizes):
                for host in row.hosts:
                    gc = "eager" if eager else "ordinary"
                    params.append(pytest.param(
                        name, n, host, eager, id=f"{name}-{n}-{host}-{gc}"))
    return params


@pytest.mark.parametrize(("name", "n", "host", "eager"), _cells())
def test_a_tree_builtin_follows_any_depth_and_width(
        name: str, n: int, host: str, eager: bool, tmp_path: Path) -> None:
    row = ROWS[name]
    outcome = _run(_row_module(name, eager), f"c{n}", host, tmp_path)
    assert outcome.trap is None, f"{name} at {n} trapped on {host}: {outcome.trap}"
    expected = _expected(row, n, host)
    assert outcome.stdout in expected, (
        f"{name} at {n} on {host}: printed {len(outcome.stdout)} characters "
        f"starting {outcome.stdout[:120]!r}, where one of "
        + " or ".join(f"{len(e)} starting {e[:120]!r}" for e in expected)
        + " was expected")


def test_every_tree_builtin_has_a_row() -> None:
    """Each tree built-in is some row's subject: a new one joins the matrix."""
    tree = {"json_parse", "json_stringify", "html_parse", "html_to_string", "html_text",
            "html_query", "md_parse", "md_render", "md_has_heading", "md_has_code_block",
            "md_extract_code_blocks"}
    covered = {b for b in tree if any(name.startswith(b + "_") for name in ROWS)}
    assert covered == tree


# ---------------------------------------------------------------------------
# The differential: generated documents print what the recursive walks did
# ---------------------------------------------------------------------------

#: How many documents each family generates, and the seed.
DOCUMENTS = 30
SEED = 1502

_STRING_CHARS = ["a", "b", "z", " ", '"', "\\", "/", "\n", "\t", "\u00e9", "\u4e2d", "\U0001F600", "\u0001"]


def _gen_json(rng: random.Random, depth: int) -> object:
    kind = rng.randrange(6, 9) if depth == 0 else rng.randrange(9 if depth < 7 else 6)
    if kind == 0:
        return None
    if kind == 1:
        return rng.random() < 0.5
    if kind == 2:
        return rng.randint(-10**6, 10**6)
    if kind == 3:
        return rng.choice([0.5, -2.25, 1e-7, 3.14159, 1e21, 123456.789, -0.0])
    if kind in (4, 5):
        return "".join(rng.choice(_STRING_CHARS) for _ in range(rng.randrange(6)))
    if kind in (6, 7):
        return [_gen_json(rng, depth + 1) for _ in range(rng.randrange(6))]
    keys = ["k", "a", "b", "\u00e9", ""]
    # A list of pairs: a repeated key is kept, so json_parse meets one.
    return [(rng.choice(keys), _gen_json(rng, depth + 1)) for _ in range(rng.randrange(6))]


def _json_text(value: object, rng: random.Random) -> str:
    sep = rng.choice(["", " ", "\n  "])
    if isinstance(value, list) and value and all(isinstance(m, tuple) for m in value):
        return "{" + ("," + sep).join(
            json.dumps(k) + ":" + sep + _json_text(v, rng) for k, v in value) + "}"
    if isinstance(value, list) and not value and rng.random() < 0.3:
        return "{}"
    if isinstance(value, list):
        return "[" + ("," + sep).join(_json_text(v, rng) for v in value) + "]"
    return json.dumps(value, ensure_ascii=rng.random() < 0.5)


def _json_documents() -> list[str]:
    rng = random.Random(SEED)
    return [_json_text(_gen_json(rng, 0), rng) for _ in range(DOCUMENTS)]


_TAGS = ["div", "p", "span", "b", "a", "ul", "li"]


def _gen_html_value(rng: random.Random, depth: int) -> str:
    """A Vera expression building an HtmlNode, for the browser, which has no
    HTML parser under Node."""
    kind = rng.randrange(2, 7) if depth == 0 else rng.randrange(7 if depth < 6 else 2)
    if kind == 0:
        return f"HtmlText({_lit(rng.choice(_TEXTS))})"
    if kind == 1:
        return f"HtmlComment({_lit(rng.choice(['c', 'a-->b', '']))})"
    tag = rng.choice(_TAGS + ["br"])
    attrs = "map_new()"
    for key in ("class", "id", "href"):
        if rng.random() < 0.35:
            attrs = f"map_insert({attrs}, {_lit(key)}, {_lit(rng.choice(_ATTR_VALUES))})"
    children = ", ".join(_gen_html_value(rng, depth + 1) for _ in range(rng.randrange(4)))
    return f"HtmlElement({_lit(tag)}, {attrs}, [{children}])"


def _html_values() -> list[str]:
    rng = random.Random(SEED)
    return [_gen_html_value(rng, 0) for _ in range(DOCUMENTS)]


def _gen_inline(rng: random.Random, depth: int) -> str:
    kind = rng.randrange(6 if depth < 3 else 2)
    if kind == 0:
        return rng.choice(["x", "word", "caf\u00e9", "a b"])
    if kind == 1:
        return "`" + rng.choice(["code", "a*b"]) + "`"
    inner = " ".join(_gen_inline(rng, depth + 1) for _ in range(1 + rng.randrange(2)))
    if kind == 2:
        return f"*{inner}*"
    if kind == 3:
        return f"**{inner}**"
    if kind == 4:
        return f"[{inner}](http://e.x/{rng.randrange(9)})"
    return inner


def _gen_blocks(rng: random.Random, depth: int) -> list[str]:
    out = []
    for _ in range(1 + rng.randrange(4)):
        kind = rng.randrange(8 if depth < 3 else 4)
        if kind == 0:
            out.append("#" * (1 + rng.randrange(3)) + " " + _gen_inline(rng, 0))
        elif kind == 1:
            out.append(_gen_inline(rng, 0) + " " + _gen_inline(rng, 0))
        elif kind == 2:
            lang = rng.choice(["", "py", "vera"])
            out.append(f"```{lang}\n" + rng.choice(["a = 1", "x\ny", ""]) + "\n```")
        elif kind == 3:
            out.append(rng.choice(["---", "| a | b |\n|---|---|\n| c | *d* |"]))
        elif kind in (4, 5):
            inner = "\n\n".join(_gen_blocks(rng, depth + 1))
            out.append("\n".join("> " + line if line else ">" for line in inner.split("\n")))
        else:
            ordered = kind == 6
            items = []
            for i in range(1 + rng.randrange(3)):
                marker = f"{i + 1}." if ordered else "-"
                pad = " " * (len(marker) + 1)
                body = "\n\n".join(_gen_blocks(rng, depth + 1)).split("\n")
                items.append(marker + " " + body[0] + "".join(
                    "\n" + (pad + line if line else "") for line in body[1:]))
            out.append("\n".join(items))
    return out


def _md_documents() -> list[str]:
    rng = random.Random(SEED)
    return ["\n\n".join(_gen_blocks(rng, 0)) for _ in range(DOCUMENTS)]


_SELECTORS = ["p", "div p", ".c1", "#i1", "[href]", "span b", "li"]


#: Everything the HTML built-ins read off a node, as one helper, so each
#: generated value is written once in its document's own function: written
#: inline, nine times over, in one `main`, the 30 values made a 1.15 MB
#: function that Node's WebAssembly compiler ran out of memory on (Windows).
_HTML_REPORT = "\nprivate fn html_report(@HtmlNode -> @String)\n  requires(true) ensures(true) effects(pure)\n{\n  string_join([html_to_string(@HtmlNode.0), html_text(@HtmlNode.0), " + ", ".join(
    f'string_join(array_map(html_query(@HtmlNode.0, {_lit(sel)}), '
    f'fn(@HtmlNode -> @String) effects(pure) {{ html_to_string(@HtmlNode.0) }}), "+")'
    for sel in _SELECTORS) + '], "|")\n}\n'


def _html_report(node: str) -> str:
    """A Vera expression printing everything the HTML built-ins read off *node*."""
    return f"html_report({node})"


def _md_report(text: str) -> str:
    return (f"match md_parse({_lit(text)}) {{\n"
            f"    Ok(@MdBlock) -> string_join([md_render(@MdBlock.0), "
            f"yes_no(md_has_heading(@MdBlock.0, 1)), yes_no(md_has_heading(@MdBlock.0, 2)), "
            f"yes_no(md_has_heading(@MdBlock.0, 3)), yes_no(md_has_code_block(@MdBlock.0, \"py\")), "
            f"yes_no(md_has_code_block(@MdBlock.0, \"vera\")), "
            f"string_join(md_extract_code_blocks(@MdBlock.0, \"py\"), \"+\"), "
            f"string_join(md_extract_code_blocks(@MdBlock.0, \"\"), \"+\")], \"|\"),\n"
            f"    Err(@String) -> string_concat(\"Err: \", @String.0)\n  }}")


def _family_exprs(family: str) -> list[str]:
    if family == "json":
        return [f"show_json(json_parse({_lit(doc)}))" for doc in _json_documents()]
    if family == "html_built":
        return [_html_report(value) for value in _html_values()]
    return [_md_report(doc) for doc in _md_documents()]


def _documents_program(bodies: list[str], helpers: str = "") -> str:
    """A program whose `main` prints each document's text, each separated
    by a line of `=====`; each document is its own function, whose body is
    one of *bodies* (statements, then the `String` expression it returns),
    so no one function holds every document."""
    fns = "".join(
        f"\nprivate fn doc{i}(@Unit -> @String)\n  requires(true) ensures(true) effects(pure)\n"
        f"{{\n{body}\n}}\n" for i, body in enumerate(bodies))
    calls = "".join(f'  IO.print(doc{i}(()));\n  IO.print("\\n=====\\n");\n'
                    for i in range(len(bodies)))
    return (_HELPERS + helpers + fns + "\npublic fn main(@Unit -> @Unit)\n"
            "  requires(true) ensures(true) effects(<IO>)\n{\n" + calls + "  ()\n}\n")


@functools.lru_cache(maxsize=None)
def _family_module(family: str, eager: bool) -> pipeline.Compiled:
    exprs = _family_exprs(family)
    source = _documents_program(
        [f"  {expr}" for expr in exprs],
        _HTML_REPORT if family.startswith("html") else "")
    with _collector(eager):
        compiled = pipeline.compile(source, file=f"{family}.vera")
    assert compiled.ok, compiled.diagnostics
    return compiled


#: The SHA-256 of what each family printed at the commit before this change
#: (the recursive walks), by host.  Parsed HTML has no digest: what the
#: native parser printed then was a wrong tree (an element stayed open past
#: its end tag, so each sibling nested in the one before), and the round
#: trip below, whose oracle the test builds, holds it instead.
PINNED = {
    ("json", "native"):
        "c904100687e044215766eb5a9dc1b0300f15cd7a581c117cdd9e5e2d7ddf0e72",
    ("json", "browser"):
        "c904100687e044215766eb5a9dc1b0300f15cd7a581c117cdd9e5e2d7ddf0e72",
    ("html_built", "native"):
        "9cd89b2b22987c2eab2eb3e1e2590112332f00be277bed04367c84f920277768",
    ("html_built", "browser"):
        "9cd89b2b22987c2eab2eb3e1e2590112332f00be277bed04367c84f920277768",
    ("md", "native"):
        "ed19449a0c50b54c828e4708a1b7f29a6d471edba0978bef1457d02d4c2151ae",
    ("md", "browser"):
        "ed19449a0c50b54c828e4708a1b7f29a6d471edba0978bef1457d02d4c2151ae",
}


def _family_output(family: str, host: str, tmp_path: Path, eager: bool = False) -> Outcome:
    return _run(_family_module(family, eager), "main", host, tmp_path)


@pytest.mark.parametrize(("family", "host", "eager"), [
    pytest.param(family, host, eager, id=f"{family}-{host}-{'eager' if eager else 'ordinary'}")
    for family, host in sorted(PINNED) for eager in (False, True)])
def test_a_generated_document_reads_as_it_did_before(
        family: str, host: str, eager: bool, tmp_path: Path) -> None:
    """The same text under either collector: a value the walk failed to
    root, swept by a collection on every allocation, changes it."""
    outcome = _family_output(family, host, tmp_path, eager)
    assert outcome.trap is None, outcome.trap
    documents = outcome.stdout.split("\n=====\n")
    assert len(documents) == DOCUMENTS + 1, len(documents)
    digest = hashlib.sha256(outcome.stdout.encode("utf-8")).hexdigest()
    assert digest == PINNED[(family, host)], (
        f"{family} on {host} printed {digest}; the recursive walks printed "
        f"{PINNED[(family, host)]}.  First document: {documents[0][:300]!r}")


def test_the_generated_documents_reach_every_kind_of_node() -> None:
    """The generators make what the walks branch on, so the differential is
    not a sample of leaves."""
    json_docs = "".join(_json_documents())
    assert all(s in json_docs for s in ("[", "{", "null", "true", "\\\"", '"":'))
    html_docs = "".join(_serialise(tree) for shape in HTML_SHAPES for tree in _html_trees(shape))
    assert all(s in html_docs for s in (
        "<!--", "<br ", "<img ", "<hr ", "<input ", "<ul ", "<li ", "<p ", "<a ",
        "title=", 'hidden=""', "&amp;", "&lt;", "&quot;", "</span><span "))
    md_docs = "\n".join(_md_documents())
    assert all(s in md_docs for s in ("> ", "- ", "1. ", "```py", "**", "](", "| a |", "#"))


# ---------------------------------------------------------------------------
# Parsed HTML: a generated tree, written out, reads back as it was written
# ---------------------------------------------------------------------------
#
# The oracle is built here, with no host code: a seeded generator makes a
# well-formed tree (elements, text, comments and attributes, siblings at
# every level, void elements only where the HTML standard allows one, and
# no element where the standard's tree construction would close or move
# one: no `<p>` holds a block, no `<a>` an `<a>`, every `<li>` sits in a
# `<ul>`), and `_serialise` writes it as `html_to_string` writes a tree.
# `html_parse` of that text must give the tree back: `html_to_string` of it
# is the text, and, so that a parser and a serialiser wrong the same way
# cannot pass together, the structure is read without `html_to_string`:
# each sampled element's child count (`#eK .dN`, where only the elements at
# depth N carry the class `dN`, matches exactly the children of `#eK`) and
# its text (`html_text`).
#
# The parse runs natively.  The browser runtime parses with `DOMParser`,
# which Node does not have, so its `html_parse` cell holds the `Err` it
# returns there (`test_html_parse_in_the_browser_under_node_returns_its_err`) and nothing
# more; the browser's serialiser and query are held on both hosts by the
# same trees built as values (`test_a_built_tree_reads_as_the_oracle_says`).


@dataclass
class HNode:
    """An element (`name` set), a text (`text`, its source and its value)
    or a comment (`comment`, its source)."""

    name: str = ""
    attrs: list[tuple[str, str, str]] | None = None  # (key, source, value)
    children: list[HNode] | None = None
    depth: int = 0
    ident: int = -1
    text: tuple[str, str] | None = None
    comment: str | None = None


#: Text as written and as read.
_HTML_TEXTS = [
    ("x", "x"), ("a &amp; b", "a & b"), ("1 &lt; 2 &gt; 0", "1 < 2 > 0"),
    ('q"q', 'q"q'), ("caf\u00e9", "caf\u00e9"), (" ", " "), ("\u4e2d", "\u4e2d")]
_HTML_COMMENTS = ["<!-- c -->", "<!--x-->", "<!---->"]
_HTML_TITLES = [("t", "t"), ("a &amp; &quot;b&quot; &lt;c&gt;", 'a & "b" <c>'), ("", "")]
#: The void elements a generated tree holds, by where the standard allows
#: each: `hr` only where a block may stand.
_PHRASING_VOID = ["br", "img", "input"]
_FLOW_VOID = _PHRASING_VOID + ["hr"]


@dataclass(frozen=True)
class HtmlShape:
    documents: int
    max_depth: int
    max_width: int
    #: How many elements of each tree the structural cells read.
    sampled: int = 25


HTML_SHAPES = {
    "small": HtmlShape(documents=30, max_depth=6, max_width=4),
    "wide": HtmlShape(documents=4, max_depth=3, max_width=60),
    "deep": HtmlShape(documents=4, max_depth=80, max_width=3),
}


class _TreeMaker:
    def __init__(self, rng: random.Random, shape: HtmlShape) -> None:
        self.rng = rng
        self.shape = shape
        self.next_id = 0

    def element(self, name: str, depth: int, content: str, in_a: bool,
                limit: int | None = None) -> HNode:
        rng = self.rng
        ident = self.next_id
        self.next_id += 1
        cls = f"d{depth}" + (" c1" if rng.random() < 0.3 else "")
        attrs = [("id", f"e{ident}", f"e{ident}"), ("class", cls, cls)]
        if name == "a":
            attrs.append(("href", "/x?a=1&amp;b=2", "/x?a=1&b=2"))
        if rng.random() < 0.25:
            src, value = rng.choice(_HTML_TITLES)
            attrs.append(("title", src, value))
        if rng.random() < 0.1:
            attrs.append(("hidden", "", ""))
        node = HNode(name=name, attrs=attrs, children=[], depth=depth, ident=ident)
        if name in _FLOW_VOID:
            return node
        assert node.children is not None
        node.children.extend(self.children(
            depth + 1, content, in_a or name == "a",
            self.shape.max_depth if limit is None else limit))
        return node

    def children(self, depth: int, content: str, in_a: bool, limit: int) -> list[HNode]:
        rng = self.rng
        out: list[HNode] = []
        # The wide shape is wide below the root and narrow under that.
        if self.shape.max_width <= 4:
            width = rng.randrange(self.shape.max_width + 1)
        elif depth == 1:
            width = rng.randint(self.shape.max_width - 10, self.shape.max_width)
        else:
            width = rng.randrange(4)
        # The deep shape keeps one child going down at every level, so its
        # trees reach their depth, and puts siblings around it whose own
        # subtrees stop two levels further down.
        deep = self.shape.max_depth > 10
        spine = deep and limit == self.shape.max_depth and depth < limit
        if spine:
            width = max(width, 1)
        go_down = rng.randrange(width) if spine else -1
        for i in range(width):
            leaf = depth >= limit
            below = limit if i == go_down or not deep else min(limit, depth + 2)
            if content == "items":
                out.append(self.element("li", depth, "flow", in_a, below))
                continue
            if i == go_down and not leaf:
                kind = "container"
            else:
                kind = rng.choice(["text", "comment", "void", "container", "container"])
            if kind == "text" and (not out or out[-1].text is None):
                out.append(HNode(text=rng.choice(_HTML_TEXTS), depth=depth))
            elif kind == "comment":
                out.append(HNode(comment=rng.choice(_HTML_COMMENTS), depth=depth))
            elif kind == "void" or (kind == "container" and leaf):
                voids = _FLOW_VOID if content == "flow" else _PHRASING_VOID
                out.append(self.element(rng.choice(voids), depth, "", in_a))
            elif kind == "container":
                phrasing = ["span", "b", "em"] + ([] if in_a else ["a"])
                if content == "flow":
                    name = rng.choice(["div", "section", "ul", "p"] + phrasing)
                else:
                    name = rng.choice(phrasing)
                inner = {"ul": "items", "div": "flow", "section": "flow"}.get(name, "phrasing")
                out.append(self.element(name, depth, inner, in_a, below))
        return out


@functools.lru_cache(maxsize=None)
def _html_trees(shape_name: str) -> tuple[HNode, ...]:
    shape = HTML_SHAPES[shape_name]
    rng = random.Random(f"{SEED}-{shape_name}")
    trees = []
    for _ in range(shape.documents):
        maker = _TreeMaker(rng, shape)
        trees.append(maker.element("div", 0, "flow", False))
    return tuple(trees)


def _serialise(node: HNode) -> str:
    """*node* as `html_to_string` writes a tree: every attribute as
    `key="value"`, a void element with no end tag, text and attribute
    values escaped."""
    parts: list[str] = []
    pending: list[HNode | str] = [node]
    while pending:
        item = pending.pop()
        if isinstance(item, str):
            parts.append(item)
        elif item.text is not None:
            parts.append(item.text[0])
        elif item.comment is not None:
            parts.append(item.comment)
        else:
            attrs = "".join(f' {k}="{src}"' for k, src, _ in item.attrs or [])
            parts.append(f"<{item.name}{attrs}>")
            if item.name not in _FLOW_VOID:
                pending.append(f"</{item.name}>")
                pending.extend(reversed(item.children or []))
    return "".join(parts)


def _text_of(node: HNode) -> str:
    if node.text is not None:
        return node.text[1]
    return "".join(_text_of(c) for c in node.children or [])


def _elements(node: HNode) -> list[HNode]:
    out, pending = [], [node]
    while pending:
        item = pending.pop()
        if item.name:
            out.append(item)
            pending.extend(reversed(item.children or []))
    return out


def _as_lets(tree: HNode) -> list[str]:
    """Statements binding *tree*, built as a value, to `@HtmlNode.0`: one
    `let` per element, its children's first, so no expression nests more
    than one element deep (the checker follows an expression by recursion,
    and a tree 80 deep written as one expression is past its limit)."""
    lets: list[str] = []
    # The position of each element's `let`, by `ident`.
    where: dict[int, int] = {}

    def leaf(node: HNode) -> str:
        if node.text is not None:
            return f"HtmlText({_lit(node.text[1])})"
        assert node.comment is not None
        return f"HtmlComment({_lit(node.comment[4:-3])})"

    pending: list[tuple[HNode, bool]] = [(tree, False)]
    while pending:
        node, ready = pending.pop()
        if not ready:
            pending.append((node, True))
            pending.extend((c, False) for c in reversed(node.children or []) if c.name)
            continue
        attrs = "map_new()"
        for key, _, value in node.attrs or []:
            attrs = f"map_insert({attrs}, {_lit(key)}, {_lit(value)})"
        here = len(lets)
        children = ", ".join(
            f"@HtmlNode.{here - 1 - where[c.ident]}" if c.name else leaf(c)
            for c in node.children or [])
        where[node.ident] = here
        lets.append(f"let @HtmlNode = HtmlElement({_lit(node.name)}, {attrs}, [{children}]);")
    return lets


def _sampled(tree: HNode, shape: HtmlShape, rng: random.Random) -> list[HNode]:
    elements = [e for e in _elements(tree) if e.name not in _FLOW_VOID]
    rest = elements[1:]
    return [elements[0]] + sorted(rng.sample(rest, min(len(rest), shape.sampled - 1)),
                                  key=lambda e: e.ident)


def _structure_exprs(tree: HNode, shape: HtmlShape, rng: random.Random) -> tuple[list[str], list[str]]:
    """The Vera expressions reading each sampled element's child count and
    text off `@HtmlNode.0`, and what each must print."""
    exprs, expected = [], []
    for e in _sampled(tree, shape, rng):
        kids = sum(1 for c in e.children or [] if c.name)
        exprs.append(f'children_at(@HtmlNode.0, "#e{e.ident} .d{e.depth + 1}")')
        expected.append(str(kids))
        exprs.append(f'text_at(@HtmlNode.0, "#e{e.ident}")')
        expected.append(_text_of(e))
    return exprs, expected


def _html_tree_program(shape_name: str, source: str) -> tuple[str, str]:
    """A program printing, for each tree of *shape_name*, `html_to_string`
    of it and then its structure, and the text it must print.  *source* is
    `parsed` (the tree is `html_parse` of its text) or `built` (a value)."""
    shape = HTML_SHAPES[shape_name]
    rng = random.Random(f"{SEED}-{shape_name}-sample")
    body, expected = [], []
    for tree in _html_trees(shape_name):
        text = _serialise(tree)
        if source == "parsed":
            lets = [f"let @HtmlNode = html_or_err(html_parse({_lit(text)}));"]
        else:
            lets = _as_lets(tree)
        exprs, wants = _structure_exprs(tree, shape, rng)
        body.append("".join(f"  {line}\n" for line in lets) +
                    "  string_join([html_to_string(@HtmlNode.0), " + ", ".join(exprs) + '], "|")')
        expected.append("|".join([text] + wants) + "\n=====\n")
    return _documents_program(body), "".join(expected)


@functools.lru_cache(maxsize=None)
def _html_tree_module(shape_name: str, source: str, eager: bool) -> tuple[pipeline.Compiled, str]:
    program, expected = _html_tree_program(shape_name, source)
    with _collector(eager):
        compiled = pipeline.compile(program, file=f"html_{shape_name}_{source}.vera")
    assert compiled.ok, compiled.diagnostics
    return compiled, expected


def _first_difference(got: str, want: str) -> str:
    for g, w in zip(got.split("\n=====\n"), want.split("\n=====\n")):
        if g != w:
            return f"printed {g[:400]!r}, where {w[:400]!r} was expected"
    return f"printed {len(got)} characters where {len(want)} were expected"


def _tree_cells(hosts: tuple[str, ...]) -> list[object]:
    return [
        pytest.param(shape, host, eager, id=f"{shape}-{host}-{'eager' if eager else 'ordinary'}")
        for shape in HTML_SHAPES for host in hosts for eager in (False, True)
        if shape == "small" or not eager]


@pytest.mark.parametrize(("shape", "host", "eager"), _tree_cells(("native", "browser+dom")))
def test_a_parsed_tree_reads_back_as_written(
        shape: str, host: str, eager: bool, tmp_path: Path) -> None:
    """Natively the parser returns the one top-level element; the browser
    runtime returns `doc.body`, so there the text reads back inside a
    `body` (a difference between the hosts this change leaves open)."""
    compiled, expected = _html_tree_module(shape, "parsed", eager)
    if host == "browser+dom":
        expected = "".join(
            "<body>" + doc[:doc.index("|")] + "</body>" + doc[doc.index("|"):] + "\n=====\n"
            for doc in expected.split("\n=====\n")[:-1])
    outcome = _run(compiled, "main", host, tmp_path)
    assert outcome.trap is None, outcome.trap
    assert outcome.stdout == expected, _first_difference(outcome.stdout, expected)


@pytest.mark.parametrize(("shape", "host", "eager"), _tree_cells(("native", "browser")))
def test_a_built_tree_reads_as_the_oracle_says(
        shape: str, host: str, eager: bool, tmp_path: Path) -> None:
    compiled, expected = _html_tree_module(shape, "built", eager)
    outcome = _run(compiled, "main", host, tmp_path)
    assert outcome.trap is None, outcome.trap
    assert outcome.stdout == expected, _first_difference(outcome.stdout, expected)


def test_html_parse_in_the_browser_marshals_a_tree_5000_deep(tmp_path: Path) -> None:
    """`writeHtml` holds a tree past the shadow stack's 4,096 slots, its
    roots in a `HostRoots` block that grows from 64 words, under both
    collectors (the `DOMParser` stand-in builds the DOM)."""
    for eager in (False, True):
        with _collector(eager):
            compiled = pipeline.compile(_program({"main": (
                f"nested_report(html_or_err(html_parse("
                f"{_cat(_rep('<div><span>y</span>', 5000), _lit('x'), _rep('</div>', 5000))})))")}),
                file="dom_deep.vera")
        assert compiled.ok, compiled.diagnostics
        out = _run(compiled, "main", "browser+dom", tmp_path)
        assert (out.trap, out.stdout) == (
            None, "5000:5000:0:0:<body>" + "<div><span>y</span>" * 5000 + "x" + "</div>" * 5000 + "</body>")


def test_html_parse_in_the_browser_under_node_returns_its_err(tmp_path: Path) -> None:
    """The browser runtime's `html_parse` needs `DOMParser`; under Node,
    where the harness runs, it returns this `Err`, so no browser cell above
    parses."""
    out = _repro_run(_parsed_html("<div><p>a</p><p>b</p></div>"), "browser", tmp_path)
    assert (out.trap, out.stdout) == (
        None, "Err: Unsupported runtime: HTML parsing requires DOMParser (browser only)")


def test_the_generated_trees_have_their_shapes() -> None:
    """The deep trees are deep by nesting, the wide ones wide, and every
    shape has siblings below the root."""
    def depth(node: HNode) -> int:
        return max([node.depth] + [depth(c) for c in node.children or []])

    def widest(node: HNode) -> int:
        return max([len(node.children or [])] + [widest(c) for c in node.children or []])

    assert min(depth(t) for t in _html_trees("deep")) >= 60
    assert max(widest(t) for t in _html_trees("wide")) >= 50
    for shape in HTML_SHAPES:
        assert any(sum(1 for c in e.children or [] if c.name) >= 2
                   for t in _html_trees(shape) for e in _elements(t) if e.depth >= 1)


# ---------------------------------------------------------------------------
# The reported instances, unparametrised: each trapped or refused before
# ---------------------------------------------------------------------------


def _repro_run(expr: str, host: str, tmp_path: Path) -> Outcome:
    with _collector(False):
        compiled = pipeline.compile(_program({"main": expr}), file="repro.vera")
    assert compiled.ok, compiled.diagnostics
    return _run(compiled, "main", host, tmp_path)


def test_repro_json_stringify_1000_deep(tmp_path: Path) -> None:
    """#1502: `json_stringify` of 1,000 nested arrays trapped natively
    (`maximum recursion depth exceeded`); its signature is total."""
    out = _repro_run("json_stringify(wrap_json(JNull, 1000))", "native", tmp_path)
    assert (out.trap, out.stdout) == (None, "[" * 1000 + "null" + "]" * 1000)


def test_repro_json_stringify_5000_deep_in_the_browser(tmp_path: Path) -> None:
    """The browser twin: 5,000 nested arrays exhausted the JavaScript stack."""
    out = _repro_run("json_stringify(wrap_json(JNull, 5000))", "browser", tmp_path)
    assert (out.trap, out.stdout) == (None, "[" * 5000 + "null" + "]" * 5000)


def test_repro_json_parse_1000_deep_is_ok(tmp_path: Path) -> None:
    """#1502: `json_parse` of 1,000 nested arrays, which `json.loads`
    follows, returned the depth `Err` from the host's own walks."""
    out = _repro_run(f"show_json(json_parse({_cat(_rep('[', 1000), _rep(']', 1000))}))",
                     "native", tmp_path)
    assert (out.trap, out.stdout) == (None, "[" * 1000 + "]" * 1000)


def test_repro_html_to_string_500_deep(tmp_path: Path) -> None:
    """#1502: `html_to_string` of 500 nested elements trapped natively."""
    out = _repro_run('html_to_string(wrap_html(HtmlText("x"), 500))', "native", tmp_path)
    assert (out.trap, out.stdout) == (None, "<b>" * 500 + "x" + "</b>" * 500)


def test_repro_html_query_100_nested_matches(tmp_path: Path) -> None:
    """#1731: `html_query` with 100 nested matches trapped natively (each
    match re-marshalled while the others were held on the shadow stack)."""
    out = _repro_run('query_summary(html_query(wrap_html(HtmlText("x"), 100), "b"))',
                     "native", tmp_path)
    assert (out.trap, out.stdout) == (None, "100:8:701")


def test_repro_html_parse_900_siblings(tmp_path: Path) -> None:
    """#1741: `html_parse` of 900 sibling elements returned the depth `Err`
    (the parser nested each sibling inside the one before, so the tree it
    built was 900 deep, which the recursive marshalling walk could not
    follow; the parser now closes each, and the walk follows any depth)."""
    doc = _cat(_lit("<div>"), _rep("<p>x</p>", 900), _lit("</div>"))
    out = _repro_run(f"html_text(html_or_err(html_parse({doc})))", "native", tmp_path)
    assert (out.trap, out.stdout) == (None, "x" * 900)


def _parsed_html(doc: str) -> str:
    return f"html_to_string(html_or_err(html_parse({_lit(doc)})))"


def test_repro_html_parse_closes_a_paragraph_before_its_sibling(tmp_path: Path) -> None:
    """The native tree builder cut its stack of open elements after the
    element an end tag named, so that element stayed open and the next
    sibling became its child."""
    out = _repro_run(_parsed_html("<div><p>a</p><p>b</p></div>"), "native", tmp_path)
    assert (out.trap, out.stdout) == (None, "<div><p>a</p><p>b</p></div>")


def test_repro_html_parse_closes_a_span_before_its_sibling(tmp_path: Path) -> None:
    out = _repro_run(_parsed_html("<div><span>a</span><span>b</span></div>"), "native", tmp_path)
    assert (out.trap, out.stdout) == (None, "<div><span>a</span><span>b</span></div>")


def test_repro_html_parse_closes_a_list_item_before_its_sibling(tmp_path: Path) -> None:
    out = _repro_run(_parsed_html("<ul><li>a</li><li>b</li></ul>"), "native", tmp_path)
    assert (out.trap, out.stdout) == (None, "<ul><li>a</li><li>b</li></ul>")


def test_repro_html_parse_keeps_two_top_level_elements_apart(tmp_path: Path) -> None:
    """Two top-level elements are two children of the root the parser
    makes, not one inside the other."""
    out = _repro_run(_parsed_html("<div><p>a</p></div><div>c</div>"), "native", tmp_path)
    assert (out.trap, out.stdout) == (None, "<html><div><p>a</p></div><div>c</div></html>")


def test_repro_html_parse_gives_text_after_an_element_to_its_parent(tmp_path: Path) -> None:
    out = _repro_run(_parsed_html("<div><b>x</b>y</div>"), "native", tmp_path)
    assert (out.trap, out.stdout) == (None, "<div><b>x</b>y</div>")


def test_repro_md_render_500_deep(tmp_path: Path) -> None:
    """#1502: `md_render` of 500 nested block quotes trapped natively."""
    out = _repro_run('md_render(wrap_quote(MdParagraph([MdText("x")]), 500))', "native", tmp_path)
    assert (out.trap, out.stdout) == (None, "> " * 500 + "x")


def test_repro_md_parse_5000_paragraphs(tmp_path: Path) -> None:
    """#1502: `md_parse` of 5,000 paragraphs returned the `Err` for a value
    with more roots than the shadow stack holds."""
    out = _repro_run(f"show_md(md_parse({_rep(chr(120) + chr(10) + chr(10), 5000)}))",
                     "native", tmp_path)
    assert (out.trap, out.stdout) == (None, "\n\n".join(["x"] * 5000))
