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

The libraries the walks call are outside the class: `json.loads` (its C
scanner gives up at depth 9,997) and Vera's Markdown parser (a recursive
descent that gives up near Python's recursion limit natively, and between
2,000 and 3,000 levels in the browser).  Where one gives up on valid input,
the failure-valued built-in returns the `Err` part 1 of #1502 gave it,
which the cells past that depth expect.  `html_parse` has no browser cells:
the browser runtime parses with `DOMParser`, which Node does not have.

`test_a_generated_document_reads_as_it_did_before` is the differential:
seeded generated documents, through every tree built-in, on both hosts,
must print what the recursive walks printed, pinned as a digest computed at
the commit before this change (the test imports nothing from it).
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

private fn count_and_text(@HtmlNode -> @String)
  requires(true) ensures(true) effects(pure)
{ string_concat(count(array_length(html_query(@HtmlNode.0, "p"))), html_text(@HtmlNode.0)) }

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


#: The size at and past which a library the walk calls gives up on valid
#: input, so the failure-valued built-in returns its `Err`: `json.loads`
#: (measured to give up at depth 9,997, past every row but 20,000) and the
#: Markdown parser (natively near Python's 1,000-frame limit, measured at
#: 990 levels of `>`; in the browser between 2,000 and 3,000).  The browser
#: runtime's own JSON scanner is iterative and has no such depth.
LIBRARY_GIVES_UP = {
    ("json", "native"): 20_000,
    ("md", "native"): 1_000,
    ("md", "browser"): 5_000,
}


@dataclass(frozen=True)
class Row:
    """One built-in, one shape: the Vera expression a size makes, and the
    text that expression prints, computed here."""

    expr: Callable[[int], str]
    expected: Callable[[int], str]
    sizes: tuple[int, ...] = SIZES
    hosts: tuple[str, ...] = ("native", "browser")
    #: The library this row's parse calls, keying LIBRARY_GIVES_UP.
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
    "html_parse_wide": Row(
        # `html_text` and the count, which the parser's sibling nesting
        # (`<p>` left open past its end tag) does not change.
        lambda n: f"count_and_text(html_or_err(html_parse({_cat(_lit('<div>'), _rep(_P, n), _lit('</div>'))})))",
        lambda n: f"{n}" + "x" * n,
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


def _expected(row: Row, n: int, host: str) -> str:
    limit = LIBRARY_GIVES_UP.get((row.library or "", host))
    if limit is not None and n >= limit:
        return _refusal(row.refuser)
    return row.expected(n)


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


def _run(compiled: pipeline.Compiled, fn: str, host: str, tmp_path: Path) -> Outcome:
    if host == "native":
        ran = pipeline.run(compiled, fn)
        if ran.trap is not None:
            return Outcome(ran.trap.stdout, f"{ran.trap.kind}: {ran.trap}")
        return Outcome(ran.stdout, None)
    if NODE is None:
        pytest.skip("Node.js is not on PATH")
    wasm = tmp_path / "m.wasm"
    wasm.write_bytes(compiled.result.wasm_bytes)
    proc = subprocess.run(
        [NODE, "--experimental-wasm-exnref", str(HARNESS), str(wasm), "--fn", fn],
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
    assert outcome.stdout == expected, (
        f"{name} at {n} on {host}: printed {len(outcome.stdout)} characters "
        f"starting {outcome.stdout[:120]!r}, where {len(expected)} starting "
        f"{expected[:120]!r} were expected")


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


def _gen_html(rng: random.Random, depth: int) -> list[str]:
    """A list of HTML node texts: elements, text, comments, void elements."""
    out = []
    for _ in range(rng.randrange(4)):
        kind = rng.randrange(6 if depth < 5 else 2)
        if kind == 0:
            out.append(rng.choice(["x", "a &amp; b", "1 &lt; 2", "caf\u00e9", " "]))
        elif kind == 1:
            out.append(rng.choice(["<!-- c -->", "<br>", '<img src="i.png">']))
        else:
            tag = rng.choice(_TAGS)
            attrs = ""
            if rng.random() < 0.5:
                attrs += f' class="c{rng.randrange(3)}"'
            if rng.random() < 0.3:
                attrs += f' id="i{rng.randrange(3)}"'
            if tag == "a" and rng.random() < 0.7:
                attrs += ' href="/x?a=1&amp;b=2"'
            out.append(f"<{tag}{attrs}>" + "".join(_gen_html(rng, depth + 1)) + f"</{tag}>")
    return out


def _html_documents() -> list[str]:
    rng = random.Random(SEED)
    return ["<div>" + "".join(_gen_html(rng, 0)) + "</div>" for _ in range(DOCUMENTS)]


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


def _html_report(node: str) -> str:
    """A Vera expression printing everything the HTML built-ins read off *node*."""
    queries = ", ".join(
        f'string_join(array_map(html_query({node}, {_lit(sel)}), '
        f'fn(@HtmlNode -> @String) effects(pure) {{ html_to_string(@HtmlNode.0) }}), "+")'
        for sel in _SELECTORS)
    return f'string_join([html_to_string({node}), html_text({node}), {queries}], "|")'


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
    if family == "html_parsed":
        return [_html_report(f"html_or_err(html_parse({_lit(doc)}))") for doc in _html_documents()]
    if family == "html_built":
        return [_html_report(value) for value in _html_values()]
    return [_md_report(doc) for doc in _md_documents()]


@functools.lru_cache(maxsize=None)
def _family_module(family: str, eager: bool) -> pipeline.Compiled:
    exprs = _family_exprs(family)
    body = "".join(f"  IO.print({expr});\n  IO.print(\"\\n=====\\n\");\n" for expr in exprs)
    source = (_HELPERS + "\npublic fn main(@Unit -> @Unit)\n"
              "  requires(true) ensures(true) effects(<IO>)\n{\n" + body + "  ()\n}\n")
    with _collector(eager):
        compiled = pipeline.compile(source, file=f"{family}.vera")
    assert compiled.ok, compiled.diagnostics
    return compiled


#: The SHA-256 of what each family printed at the commit before this change
#: (the recursive walks), by host.  `html_parsed` has no browser entry: the
#: browser runtime parses HTML with `DOMParser`, which Node does not have.
PINNED = {
    ("json", "native"):
        "c904100687e044215766eb5a9dc1b0300f15cd7a581c117cdd9e5e2d7ddf0e72",
    ("json", "browser"):
        "c904100687e044215766eb5a9dc1b0300f15cd7a581c117cdd9e5e2d7ddf0e72",
    ("html_parsed", "native"):
        "5f1b0601fd4888f6892c506cf3531aaa21353674475588f2291ec82a83314fb0",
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
    html_docs = "".join(_html_documents())
    assert all(s in html_docs for s in ("<!--", "<br>", "class=", "href=", "&amp;"))
    md_docs = "\n".join(_md_documents())
    assert all(s in md_docs for s in ("> ", "- ", "1. ", "```py", "**", "](", "| a |", "#"))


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
    (the parser nests each sibling inside the one before, so the tree it
    builds is 900 deep, which the marshalling walk could not follow)."""
    doc = _cat(_lit("<div>"), _rep("<p>x</p>", 900), _lit("</div>"))
    out = _repro_run(f"html_text(html_or_err(html_parse({doc})))", "native", tmp_path)
    assert (out.trap, out.stdout) == (None, "x" * 900)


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
