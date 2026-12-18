"""Class instrument: the Markdown built-ins are the module's own (#1731,
spec §9.7.3).

The class is every input on which `md_parse`, `md_render`, `md_has_heading`,
`md_has_code_block` or `md_extract_code_blocks` could give a result other
than the one spec §9.7.3 decides, or a different one on one runtime than on
another.  All five are Vera source in `vera/library/markdown.vera`,
compiled into the module, so a runtime holds no Markdown code of its own;
the instrument holds the one implementation to the spec on all three
runtimes.

Every document cell runs through one driver program, compiled once, on the
native runtime, in Node (the browser runtime) and as a WASI 0.2 component,
and the three outputs are compared byte for byte with each other and with
`tests/md_spec_oracle.py`, the spec's rules written in Python from the
spec's text.  For each document the driver prints the tree (every string
length-prefixed, so a regrouped text run or a lost space shows), the text
`md_render` gives it, the tree that text parses to, `md_has_heading` at
every level, and `md_has_code_block` and `md_extract_code_blocks` for three
tags.  The cells:

* **the corpus** (`tests/md_parse_corpus.py`): every block line by every
  block line, and a rotation of three; every inline text in a paragraph, a
  heading, a quote and a table cell; the CRLF, whitespace-class and
  code-span lines; and 600 seeded documents;
* **inline nesting**: every inline construct inside every other, closed and
  cut short;
* **the character classes**: each *whitespace* character, and characters
  outside the class that a host's shorthand admits, at every place a rule
  reads the class; each *digit*, and digits outside `0`-`9`;
* **lines two constructs could open**, each with every construct after it,
  across a blank line and without one.

The round trip is a generator: trees built from the ADT, written as Vera
literals into one program, each rendered, parsed and rendered again on the
three runtimes.  Every tree is a fixed point but the five shapes spec
§9.7.3 puts outside it; every tree the subset can write back parses to
itself; the spec's exceptions to each are pinned by name.

Nesting is bounded only by the heap (spec §9.7.3): the depth cells nest
each construct 20,000 deep, as a document parsed and as a tree built, and
hold parse, render and every accessor to formulas on the three runtimes,
and a cost gate holds the bytes they allocate and copy linear in the depth.
"""

from __future__ import annotations

import base64
import functools
import json
import os
import random
import subprocess
import sys
from pathlib import Path

import pytest
import wasmtime

import vera
from tests import md_spec_oracle as oracle
from tests import pipeline
from tests.md_parse_corpus import (
    CLASS_REPROS, HOST_TEST_LARGE, HOST_TEST_TEXTS, HOST_TEST_TREES, md_corpus,
)
from tests.codegen_helpers import wat_fn_names
from tests.node_helpers import HAS_EXNREF, needs_node, run_harness

pytestmark = pytest.mark.matrix(decides=[
    "vera/library/markdown.vera",
    "vera/prelude.py",
    "vera/builtins.py",
])

# ---------------------------------------------------------------------------
# The driver: one line in, one line out, both base64
# ---------------------------------------------------------------------------

#: How the driver writes a tree: the oracle's `show`, in Vera.  Declares
#: Diverge so that its walks need no measure.
SHOW = """
private fn sb(@String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  string_join([nat_to_string(string_length(@String.0)), ":", @String.0], "")
}

private fn si(@Array<MdInline>, @Nat, @String -> @String)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  if @Nat.0 < array_length(@Array<MdInline>.0) then {
    si(@Array<MdInline>.0, @Nat.0 + 1, string_concat(@String.0, s1(@Array<MdInline>.0[@Nat.0])))
  } else {
    @String.0
  }
}

private fn s1(@MdInline -> @String)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  match @MdInline.0 {
    MdText(@String) -> string_concat("T", sb(@String.0)),
    MdCode(@String) -> string_concat("C", sb(@String.0)),
    MdEmph(@Array<MdInline>) -> string_join(["E(", si(@Array<MdInline>.0, 0, ""), ")"], ""),
    MdStrong(@Array<MdInline>) -> string_join(["S(", si(@Array<MdInline>.0, 0, ""), ")"], ""),
    MdLink(@Array<MdInline>, @String) -> string_join(["L(", si(@Array<MdInline>.0, 0, ""), ")", sb(@String.0)], ""),
    MdImage(@String, @String) -> string_join(["I", sb(@String.1), sb(@String.0)], "")
  }
}

private fn sbs(@Array<MdBlock>, @Nat, @String -> @String)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  if @Nat.0 < array_length(@Array<MdBlock>.0) then {
    sbs(@Array<MdBlock>.0, @Nat.0 + 1, string_concat(@String.0, s2(@Array<MdBlock>.0[@Nat.0])))
  } else {
    @String.0
  }
}

private fn sitems(@Array<Array<MdBlock>>, @Nat, @String -> @String)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  if @Nat.0 < array_length(@Array<Array<MdBlock>>.0) then {
    sitems(@Array<Array<MdBlock>>.0, @Nat.0 + 1, string_join([@String.0, "(", sbs(@Array<Array<MdBlock>>.0[@Nat.0], 0, ""), ")"], ""))
  } else {
    @String.0
  }
}

private fn scells(@Array<Array<MdInline>>, @Nat, @String -> @String)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  if @Nat.0 < array_length(@Array<Array<MdInline>>.0) then {
    scells(@Array<Array<MdInline>>.0, @Nat.0 + 1, string_join([@String.0, "(", si(@Array<Array<MdInline>>.0[@Nat.0], 0, ""), ")"], ""))
  } else {
    @String.0
  }
}

private fn srows(@Array<Array<Array<MdInline>>>, @Nat, @String -> @String)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  if @Nat.0 < array_length(@Array<Array<Array<MdInline>>>.0) then {
    srows(@Array<Array<Array<MdInline>>>.0, @Nat.0 + 1, string_join([@String.0, "(", scells(@Array<Array<Array<MdInline>>>.0[@Nat.0], 0, ""), ")"], ""))
  } else {
    @String.0
  }
}

private fn s2(@MdBlock -> @String)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  match @MdBlock.0 {
    MdParagraph(@Array<MdInline>) -> string_join(["P(", si(@Array<MdInline>.0, 0, ""), ")"], ""),
    MdHeading(@Nat, @Array<MdInline>) -> string_join(["H", nat_to_string(@Nat.0), "(", si(@Array<MdInline>.0, 0, ""), ")"], ""),
    MdCodeBlock(@String, @String) -> string_join(["K", sb(@String.1), sb(@String.0)], ""),
    MdBlockQuote(@Array<MdBlock>) -> string_join(["Q(", sbs(@Array<MdBlock>.0, 0, ""), ")"], ""),
    MdList(@Bool, @Array<Array<MdBlock>>) -> string_join([if @Bool.0 then { "O(" } else { "U(" }, sitems(@Array<Array<MdBlock>>.0, 0, ""), ")"], ""),
    MdThematicBreak -> "B",
    MdTable(@Array<Array<Array<MdInline>>>) -> string_join(["X(", srows(@Array<Array<Array<MdInline>>>.0, 0, ""), ")"], ""),
    MdDocument(@Array<MdBlock>) -> string_join(["D(", sbs(@Array<MdBlock>.0, 0, ""), ")"], "")
  }
}

private fn bit(@Bool -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  if @Bool.0 then { "1" } else { "0" }
}

private fn reparsed(@String -> @String)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  match md_parse(@String.0) {
    Ok(@MdBlock) -> s2(@MdBlock.0),
    Err(@String) -> string_concat("ERR ", @String.0)
  }
}

-- md_has_code_block and md_extract_code_blocks for the tag @String.0.
private fn code(@MdBlock, @String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Array<String> = md_extract_code_blocks(@MdBlock.0, @String.0);
  string_join([bit(md_has_code_block(@MdBlock.0, @String.0)), nat_to_string(array_length(@Array<String>.0)), string_join(array_map(@Array<String>.0, fn(@String -> @String) effects(pure) { sb(@String.0) }), "")], ":")
}

-- Everything the driver prints for the tree @MdBlock.0.
private fn report(@MdBlock -> @String)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  let @String = md_render(@MdBlock.0);
  string_join([base64_encode(s2(@MdBlock.0)), base64_encode(@String.0), base64_encode(reparsed(@String.0)), string_join([bit(md_has_heading(@MdBlock.0, 1)), bit(md_has_heading(@MdBlock.0, 2)), bit(md_has_heading(@MdBlock.0, 3)), bit(md_has_heading(@MdBlock.0, 4)), bit(md_has_heading(@MdBlock.0, 5)), bit(md_has_heading(@MdBlock.0, 6))], ""), code(@MdBlock.0, ""), code(@MdBlock.0, "vera"), code(@MdBlock.0, "py")], "\\n")
}
"""

DRIVER = SHOW + """
private fn one(@String -> @String)
  requires(true)
  ensures(true)
  effects(<Diverge>)
{
  match base64_decode(@String.0) {
    Err(@String) -> string_concat("BAD ", @String.0),
    Ok(@String) -> match md_parse(@String.0) {
      Ok(@MdBlock) -> report(@MdBlock.0),
      Err(@String) -> string_concat("ERR ", @String.0)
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

_LANGS = ("", "vera", "py")


def _code(tree: oracle.Node, lang: str) -> str:
    codes = oracle.extract_code_blocks(tree, lang)
    has = "1" if oracle.has_code_block(tree, lang) else "0"
    return ":".join([has, str(len(codes)), "".join(oracle._s(c) for c in codes)])


def _b64(text: str) -> str:
    return base64.b64encode(text.encode("utf-8")).decode("ascii")


def _report(tree: oracle.Node) -> str:
    """What the driver prints for *tree*, from the oracle."""
    rendered = oracle.render(tree)
    return "\n".join([
        _b64(oracle.show(tree)),
        _b64(rendered),
        _b64(oracle.show(oracle.parse(rendered))),
        "".join("1" if oracle.has_heading(tree, n) else "0" for n in range(1, 7)),
        *(_code(tree, lang) for lang in _LANGS),
    ])


def _expected(text: str) -> str:
    return _report(oracle.parse(text))


# ---------------------------------------------------------------------------
# The cells
# ---------------------------------------------------------------------------

#: One instance of each inline construct, `X` where another goes inside.
_INLINE_OUTER = {
    "emph": "*X*", "emph-underscore": "_X_", "strong": "**X**",
    "strong-underscore": "__X__", "strong-emph": "***X***", "code": "`X`",
    "code-double": "``X``", "link": "[X](u)", "image": "![X](u)",
    "link-url": "[a](X)",
}
_INLINE_INNER = {
    "text": "a b", "emph": "*e*", "strong": "**s**", "code": "`c`",
    "link": "[l](v)", "image": "![i](w)", "lone-star": "a*b",
    "lone-underscore": "a_b", "backtick": "a`b", "bracket": "a]b",
    "open-bracket": "a[b", "paren": "a)b", "multibyte": "é日😀",
}


def _inline_nesting() -> dict[str, str]:
    cells: dict[str, str] = {}
    for outer, shape in _INLINE_OUTER.items():
        for inner, text in _INLINE_INNER.items():
            whole = shape.replace("X", text)
            cells[f"nest-{outer}-{inner}"] = whole
            cells[f"nest-{outer}-{inner}-cut"] = whole[:-1]
            cells[f"nest-{outer}-{inner}-in-text"] = "x " + whole + " y"
    return cells


#: Characters in the *whitespace* class, and characters a host shorthand
#: counts as whitespace that the class does not.
_WS_IN = {"space": " ", "tab": "\t", "cr": "\r", "vt": "\x0b", "ff": "\x0c"}
_WS_OUT = {"nbsp": " ", "nel": "\u0085", "ls": " ", "ideographic": "　",
           "fs": "\x1c", "zwsp": "​", "bom": "﻿", "em-space": " "}
#: Where each rule reads the class, `W` for the character.
_WS_PLACES = {
    "heading-after-hashes": "#Wh", "heading-closing": "# hW#", "heading-trailing": "# hW",
    "blank-line": "a\nW\nb", "fence-info": "```Wpy\nx\n```", "fence-close": "```\nx\n```W",
    "break-trailing": "---W", "break-interior": "-W-W-", "quote-space": ">Wq",
    "bullet": "-Wa", "ordered": "1.Wa", "ordered-paren": "1)Wa",
    "list-continuation": "- a\nW b", "cell-trim": "|WaW|b|\n|---|---|",
    "separator": "|a|\n|W-W|", "row-trailing": "|a|W\n|-|", "paragraph-edges": "WaW",
    "code-span-pad": "`WaW`",
}
#: Characters in the *digit* class and ones a host shorthand admits.
_DIGITS = {"zero": "0", "nine": "9", "arabic-indic": "١", "fullwidth": "１",
           "devanagari": "१", "superscript": "²"}


def _character_classes() -> dict[str, str]:
    cells: dict[str, str] = {}
    for place, shape in _WS_PLACES.items():
        for name, ch in {**_WS_IN, **_WS_OUT}.items():
            cells[f"class-{place}-{name}"] = shape.replace("W", ch)
    for name, ch in _DIGITS.items():
        cells[f"digit-{name}"] = ch + ". item"
        cells[f"digit-{name}-two"] = "1" + ch + ") item"
    return cells


#: Lines two constructs could open, by the constructs that want them.
_CONTESTED = {
    "break-or-bullet": "- - -", "break-dashes": "---", "break-stars": "***",
    "stars-spaced": "* * *", "break-underscores": "___", "dashes-two": "--",
    "bullet-break": "- ---", "quote-heading": "> # h", "quote-bullet": "> - a",
    "heading-seven": "####### h", "heading-no-space": "#h", "heading-empty": "#",
    "heading-closing-only": "# ###", "fence-two": "``", "fence-tilde": "~~~",
    "fence-info-backtick": "``` a`b", "table-row-alone": "| a | b |",
    "table-separator-alone": "| --- |", "pipe-alone": "|", "pipes-two": "||",
    "ordered-no-space": "1.a", "ordered-paren": "1) a", "ordered-big": "123456789012. a",
    "plus": "+ a", "star-bullet": "* a", "star-emph": "*a*", "quote-bare": ">",
    "quote-tab": ">\tq", "indented-heading": "  # h", "indented-bullet": "  - a",
    "paragraph": "text",
}


def _contested() -> dict[str, str]:
    cells: dict[str, str] = {}
    for first, a in _CONTESTED.items():
        for second, b in _CONTESTED.items():
            cells[f"pair-{first}-{second}"] = a + "\n" + b
            cells[f"pair-{first}-blank-{second}"] = a + "\n\n" + b
    return cells


#: The instances the spec names, and the reported ones.
_NAMED = {
    "spec-unclosed-strong": "**unclosed",
    "spec-four-stars": "****unclosed",
    "spec-span-longer-run": "`x``",
    "spec-span-single-space": "` `",
    "spec-span-two-spaces": "`  `",
    "spec-matching-bracket": "[a[b]c](url)",
    "spec-crlf-heading": "# heading\r",
    "spec-three-levels": "- a\n  - b\n    - c",
    "spec-loose-list": "- a\n\n- b",
    "two-blank-lines-in-a-list": "- a\n\n\n- b",
    "three-blank-lines-ordered": "1. a\n\n\n\n2) b",
    "blank-then-other-kind": "- a\n\n1. b",
    "blank-then-continuation": "- a\n\n  b",
    "quote-then-blank-then-text": "> a\n\nb",
    "multibyte-before-every-construct": "é # h\n日 - a\n😀 > q\n|é|\n|-|",
}


@functools.cache
def _cells() -> dict[str, str]:
    cells: dict[str, str] = {}
    for name, text in md_corpus():
        cells[f"corpus-{name}"] = text
    cells.update(_inline_nesting())
    cells.update(_character_classes())
    cells.update(_contested())
    cells.update(_NAMED)
    for i, text in enumerate(HOST_TEST_TEXTS):
        cells[f"host-test-{i:03d}"] = text
    for name, text in HOST_TEST_LARGE.items():
        cells[f"host-large-{name}"] = text
    return cells


# ---------------------------------------------------------------------------
# The three runtimes, each run once over every cell
# ---------------------------------------------------------------------------

def _stdin(texts: list[str]) -> str:
    lines = [str(len(texts))] + [base64.b64encode(t.encode("utf-8")).decode("ascii")
                                 for t in texts]
    return "\n".join(lines) + "\n"


def _decode(stdout: str, count: int) -> list[str]:
    lines = [base64.b64decode(line).decode("utf-8") for line in stdout.split("\n") if line]
    assert len(lines) == count, (len(lines), count, stdout[-500:])
    return lines


#: The most locals times branches one function of a program this file runs
#: may hold.  An engine compiling a function keeps state for every local at
#: every branch, so its memory follows this product: a function of 87.8
#: million took Node 3.3 GB, and the round trip's `tree` when it built all
#: 293 trees itself, at 508.6 million, took Node past 15 GB and wasmtime to
#: 3.5 GB before the program ran, which stopped two CI runners.  The largest
#: function of any program here holds about 0.4 million.
_MOST_LOCALS_TIMES_BRANCHES = 2_000_000


def _function_sizes(wat: str) -> dict[str, tuple[int, int, int]]:
    """Each function's locals times branches, locals and branches."""
    sizes: dict[str, tuple[int, int, int]] = {}
    name, local_count, branch_count = None, 0, 0
    for line in [*wat.split("\n"), "(func $"]:
        line = line.strip()
        if line.startswith("(func $"):
            if name is not None:
                sizes[name] = (local_count * branch_count, local_count, branch_count)
            name, local_count, branch_count = line.split()[1], 0, 0
        elif line.startswith("(local "):
            local_count += 1
        elif line == "if" or line.startswith("if "):
            branch_count += 1
    return sizes


@functools.cache
def _compiled(source: str, name: str):
    """The program compiled, refused before any engine is handed it when a
    function is too big for an engine to compile."""
    compiled = pipeline.compile(source, file=name)
    assert compiled.ok, compiled
    sizes = _function_sizes(compiled.result.wat)
    biggest = max(sizes, key=lambda n: sizes[n][0])
    assert sizes[biggest][0] <= _MOST_LOCALS_TIMES_BRANCHES, (name, biggest, sizes[biggest])
    return compiled.result


def _native(source: str, name: str, stdin: str, count: int) -> list[str]:
    ran = pipeline.run(_compiled(source, name), stdin=stdin, budget_s=900)
    # `execution` raises a trap that ended the run, after its last line too.
    return _decode(ran.execution.stdout, count)


def _browser(source: str, name: str, stdin: str, count: int, tmp: Path) -> list[str]:
    wasm = tmp / (name + ".wasm")
    wasm.write_bytes(_compiled(source, name).wasm_bytes)
    proc = run_harness(wasm, stdin=stdin)
    assert proc.returncode == 0, proc.stderr
    result = json.loads(proc.stdout)
    assert not result.get("error"), result
    return _decode(result["stdout"], count)


def _wasi(source: str, name: str, stdin: str, count: int, tmp: Path) -> list[str]:
    """The program as a WASI component under `vera run --target wasi-p2`, in
    a child process: the WASI host hands the component the process's own
    stdin, which an in-process run cannot set."""
    path = tmp / name
    path.write_text(source, encoding="utf-8")
    home = str(Path(vera.__file__).resolve().parent.parent)
    proc = subprocess.run(
        [sys.executable, "-m", "vera.cli", "run", "--target", "wasi-p2", str(path)],
        input=stdin.encode("utf-8"), capture_output=True, timeout=900, check=False,
        cwd=home, env={**os.environ, "PYTHONPATH": home})
    assert proc.returncode == 0, proc.stderr[-2000:].decode("utf-8", "replace")
    return _decode(proc.stdout.decode("utf-8"), count)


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
    names = sorted(_cells())
    texts = [_cells()[n] for n in names]
    hosts = _hosts(DRIVER, "md_driver.vera", _stdin(texts), len(texts), Path(tmp))
    return {name: {host: out[i] for host, out in hosts.items()} for i, name in enumerate(names)}


@pytest.fixture(scope="module")
def outputs(tmp_path_factory: pytest.TempPathFactory) -> dict[str, dict[str, str]]:
    return _outputs(str(tmp_path_factory.mktemp("md_in_module")))


@pytest.mark.parametrize("cell", sorted(_cells()))
def test_cell(cell: str, outputs: dict[str, dict[str, str]]) -> None:
    """The runtimes agree byte for byte, and with the spec."""
    got = outputs[cell]
    expected = _expected(_cells()[cell])
    assert set(got.values()) == {expected}, (cell, _cells()[cell], got, expected)


@needs_node
def test_the_browser_leg_ran(outputs: dict[str, dict[str, str]]) -> None:
    """Every cell has the browser's output beside the other two."""
    assert all(set(got) == {"native", "browser", "wasi"} for got in outputs.values())


def test_the_corpus_keeps_every_class_repro() -> None:
    """The #1301 class repros are cells (the corpus keeps its inputs)."""
    for name, text in CLASS_REPROS:
        assert _cells()[f"corpus-{name}"] == text


# ---------------------------------------------------------------------------
# The round trip: trees built from the ADT
# ---------------------------------------------------------------------------

#: Text a tree can hold and the subset can write back: no character a
#: construct opens on, and no whitespace at an edge the parser trims.
_WORDS = ("a", "bc", "word", "é", "日本", "😀", "x1", "say-so", "a+b", "#7")


def _text(rng: random.Random) -> str:
    return " ".join(rng.choice(_WORDS) for _ in range(rng.randint(1, 3)))


#: Code-span contents, and the ones whose fence is three backticks or more.
_SPANS = ("x", "a`b", "``", "`x`", " x ", "a  b", "é", "a``b")
_LONG_FENCE = frozenset({"``", "a``b"})


def _inlines(rng: random.Random, depth: int, banned: frozenset[str] = frozenset(),
             *, line_start: bool = False) -> list[oracle.Node]:
    """A run of inlines the subset can write back: a space between two
    nodes where either is a text (so no two texts are adjacent and none
    starts or ends with whitespace), no emphasis directly inside emphasis,
    no link inside a link, and, at the start of a line, no span whose
    fence would open a fenced code block (spec §9.7.3's first exception)."""
    kinds = [k for k in ("text", "code", "emph", "strong", "link", "image")
             if k not in banned and (depth < 2 or k in ("text", "code"))]
    out: list[oracle.Node] = []
    for _ in range(rng.randint(1, 3)):
        kind = rng.choice(kinds)
        node: oracle.Node
        if kind == "text":
            node = ("text", _text(rng))
        elif kind == "code":
            spans = [s for s in _SPANS if not (line_start and not out and s in _LONG_FENCE)]
            node = ("code", rng.choice(spans))
        elif kind in ("emph", "strong"):
            node = (kind, _inlines(rng, depth + 1, banned | {"emph", "strong"}))
        elif kind == "link":
            node = ("link", _inlines(rng, depth + 1, banned | {"link"}),
                    rng.choice(["u", "http://x.y/z", "a b"]))
        else:
            node = ("image", _text(rng), rng.choice(["i.png", "p q"]))
        if out and (out[-1][0] == "text" or node[0] == "text"):
            out.append(("text", " "))
        out.append(node)
    return _merge(out)


def _merge(nodes: list[oracle.Node]) -> list[oracle.Node]:
    """Adjacent texts as one, as the parser's maximal runs are."""
    out: list[oracle.Node] = []
    for n in nodes:
        if n[0] == "text" and out and out[-1][0] == "text":
            out[-1] = ("text", out[-1][1] + n[1])
        else:
            out.append(n)
    return out


def _blocks(rng: random.Random, depth: int, *, in_item: bool = False) -> list[oracle.Node]:
    kinds = ["para", "heading", "codeblock", "break", "table"]
    if depth < 2:
        kinds += ["quote", "list"]
    out: list[oracle.Node] = []
    # An item holds one block: two are not written back (see
    # `test_repro_an_item_with_two_blocks_is_not_written_back`).
    for _ in range(1 if in_item else rng.randint(1, 3)):
        kind = rng.choice(kinds)
        if kind == "para":
            out.append(("para", _inlines(rng, 0, line_start=True)))
        elif kind == "heading":
            out.append(("heading", rng.randint(1, 6), _inlines(rng, 0)))
        elif kind == "codeblock":
            out.append(("codeblock", rng.choice(["", "vera", "py"]),
                        "\n".join(_text(rng) for _ in range(rng.randint(1, 3)))))
        elif kind == "break":
            out.append(("break",))
        elif kind == "table":
            width = rng.randint(1, 3)
            out.append(("table", [[_inlines(rng, 1) for _ in range(width)]
                                  for _ in range(rng.randint(1, 3))]))
        elif kind == "quote":
            out.append(("quote", _blocks(rng, depth + 1)))
        else:
            out.append(("list", rng.random() < 0.5,
                        [_blocks(rng, depth + 1, in_item=True) for _ in range(rng.randint(1, 4))]))
    # Two lists of one kind, or a paragraph after a quote or a list, read
    # back as one block: the document separates them with a blank line
    # only.  Keep adjacent blocks of different reading.
    fixed: list[oracle.Node] = []
    for b in out:
        if fixed and _merges(fixed[-1], b):
            continue
        fixed.append(b)
    return fixed


def _merges(prev: oracle.Node, nxt: oracle.Node) -> bool:
    if prev[0] == "list" and nxt[0] == "list" and prev[1] == nxt[1]:
        return True  # "a blank line does not close a list"
    return False


@functools.cache
def _trees() -> dict[str, oracle.Node]:
    rng = random.Random(9731)
    trees: dict[str, oracle.Node] = {}
    for i in range(150):
        trees[f"generated-{i:03d}"] = ("doc", _blocks(rng, 0))
    # Every construct alone, and the empty forms the spec gives a text.
    trees.update({
        "empty-document": ("doc", []),
        "empty-quote": ("doc", [("quote", [])]),
        "empty-item": ("doc", [("list", False, [[]])]),
        "empty-items-ordered": ("doc", [("list", True, [[], [("para", [("text", "b")])], []])]),
        "quote-of-quotes": ("doc", [("quote", [("quote", [("para", [("text", "a")])]),
                                               ("para", [("text", "b")])])]),
        "code-in-quote": ("doc", [("quote", [("para", [("text", "one")]),
                                             ("codeblock", "sh", "a\nb")])]),
        "code-in-item": ("doc", [("list", False, [[("codeblock", "", "x\ny")]])]),
        "list-in-item": ("doc", [("list", False, [[("list", True, [[("para", [("text", "n")])]])]])]),
        "span-padded": ("doc", [("para", [("code", " x ")])]),
        "span-backticks-mid-line": ("doc", [("para", [("text", "a "), ("code", "a``b")])]),
        "span-edge-backtick": ("doc", [("para", [("code", "`a")])]),
        "heading-every-level": ("doc", [("heading", n, [("text", f"h{n}")]) for n in range(1, 7)]),
    })
    return trees


#: Trees spec §9.7.3 does not place: its rules give each a text that reads
#: back as another tree, and render again to other bytes, though the round
#: trip is stated for "every block the subset can write back".  The spec
#: names each among the shapes outside the fixed point.  Each holds the
#: text both earlier runtimes rendered.
_SPEC_GAPS: dict[str, tuple[oracle.Node, str]] = {
    # An item's second block goes under its first with no separator, and a
    # blank line would end the item.
    "gap-item-with-two-blocks": (
        ("doc", [("list", False, [[("para", [("text", "a")]), ("para", [("text", "b")])]])]),
        "- a\n  b"),
    # Item 10's indent is four columns; the continuation strips three.
    "gap-tenth-item-over-two-lines": (
        ("doc", [("list", True, [[("para", [("text", "a")])]] * 9
                 + [[("codeblock", "", "x\ny")]])]),
        "1. a\n2. a\n3. a\n4. a\n5. a\n6. a\n7. a\n8. a\n9. a\n10. ```\n    x\n    y\n    ```"),
    # The fence is always three backticks, so a body line of three closes it.
    "gap-code-holding-a-fence": (
        ("doc", [("codeblock", "", "a\n```\nb")]), "```\na\n```\nb\n```"),
    # A cell's `|` is written as it is and splits the cell.
    "gap-cell-holding-a-pipe": (
        ("doc", [("table", [[[("text", "a|b")]]])]), "| a|b |\n| --- |"),
}

#: The two families spec §9.7.3 puts outside the round trip, by name.
_EXCEPTIONS = {
    # "a span needing three or more backticks, at the start of a line"
    "exception-span-opens-a-fence": ("doc", [("para", [("code", "a``b")])]),
    # "an empty span, whose rendering reads back as literal text"
    "exception-empty-span": ("doc", [("para", [("code", "")])]),
    # "an MdList with no items or an MdTable with no rows renders to no lines"
    "exception-empty-list": ("doc", [("list", False, [])]),
    "exception-empty-table": ("doc", [("table", [])]),
}


def _vera_string(text: str) -> str:
    out = []
    for ch in text:
        if ch in '"\\':
            out.append("\\" + ch)
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\t":
            out.append("\\t")
        elif ch == "\r":
            out.append("\\r")
        else:
            out.append(ch)
    return '"' + "".join(out) + '"'


def _vera_inline(n: oracle.Node) -> str:
    tag = n[0]
    if tag == "text":
        return f"MdText({_vera_string(n[1])})"
    if tag == "code":
        return f"MdCode({_vera_string(n[1])})"
    if tag in ("emph", "strong"):
        name = "MdEmph" if tag == "emph" else "MdStrong"
        return f"{name}([{', '.join(map(_vera_inline, n[1]))}])"
    if tag == "link":
        return f"MdLink([{', '.join(map(_vera_inline, n[1]))}], {_vera_string(n[2])})"
    return f"MdImage({_vera_string(n[1])}, {_vera_string(n[2])})"


def _vera_inlines(nodes: list[oracle.Node]) -> str:
    return "[" + ", ".join(map(_vera_inline, nodes)) + "]"


def _vera_block(b: oracle.Node) -> str:
    tag = b[0]
    if tag == "doc":
        return f"MdDocument([{', '.join(map(_vera_block, b[1]))}])"
    if tag == "para":
        return f"MdParagraph({_vera_inlines(b[1])})"
    if tag == "heading":
        return f"MdHeading({b[1]}, {_vera_inlines(b[2])})"
    if tag == "codeblock":
        return f"MdCodeBlock({_vera_string(b[1])}, {_vera_string(b[2])})"
    if tag == "quote":
        return f"MdBlockQuote([{', '.join(map(_vera_block, b[1]))}])"
    if tag == "list":
        items = ", ".join("[" + ", ".join(map(_vera_block, item)) + "]" for item in b[2])
        return f"MdList({'true' if b[1] else 'false'}, [{items}])"
    if tag == "break":
        return "MdThematicBreak()"
    rows = ", ".join("[" + ", ".join(map(_vera_inlines, row)) + "]" for row in b[1])
    return f"MdTable([{rows}])"


def _round_trip_source(trees: list[oracle.Node]) -> str:
    """One program that prints, for tree n, the report of the tree and the
    text its rendering renders to again.

    Each tree is built by a function of its own, and `tree` only picks one.
    Built as the arms of one match, the 293 trees made a function of 35,536
    locals and 14,313 branches, and an engine's compile of it is quadratic
    in its size: wasmtime took 3.5 GB and Node over 15 GB before the program
    ran, which stopped two CI runners
    (`test_repro_no_round_trip_function_is_too_big_to_compile`)."""
    builders = "\n".join(f"""
private fn tree_{i}(@Unit -> @MdBlock)
  requires(true)
  ensures(true)
  effects(pure)
{{
  {_vera_block(t)}
}}
""" for i, t in enumerate(trees))
    arms = "\n".join(f"    {i} -> tree_{i}(())," for i in range(len(trees)))
    return SHOW + builders + f"""
private fn tree(@Nat -> @MdBlock)
  requires(true)
  ensures(true)
  effects(pure)
{{
  match @Nat.0 {{
{arms}
    _ -> MdDocument([])
  }}
}}

private fn again(@String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{{
  match md_parse(@String.0) {{
    Ok(@MdBlock) -> md_render(@MdBlock.0),
    Err(@String) -> @String.0
  }}
}}

private fn each(@Nat, @Nat -> @Unit)
  requires(true)
  ensures(true)
  effects(<Diverge, IO>)
{{
  if @Nat.1 < @Nat.0 then {{
    let @MdBlock = tree(@Nat.1);
    IO.print(string_concat(base64_encode(string_join([report(@MdBlock.0), base64_encode(again(md_render(@MdBlock.0)))], "\\n")), "\\n"));
    each(@Nat.1 + 1, @Nat.0)
  }} else {{
    ()
  }}
}}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<Diverge, IO>)
{{
  each(0, {len(trees)})
}}
"""


def _all_trees() -> dict[str, oracle.Node]:
    return {**_trees(), **_EXCEPTIONS, **{n: t for n, (t, _) in _SPEC_GAPS.items()},
            **{f"host-tree-{i:03d}": t for i, t in enumerate(HOST_TEST_TREES)}}


@functools.cache
def _round_trips(tmp: str) -> dict[str, dict[str, str]]:
    trees = _all_trees()
    names = sorted(trees)
    source = _round_trip_source([trees[n] for n in names])
    hosts = _hosts(source, "md_round_trip.vera", "", len(names), Path(tmp))
    return {name: {host: out[i] for host, out in hosts.items()} for i, name in enumerate(names)}


@pytest.fixture(scope="module")
def round_trips(tmp_path_factory: pytest.TempPathFactory) -> dict[str, dict[str, str]]:
    return _round_trips(str(tmp_path_factory.mktemp("md_round_trip")))


def test_repro_no_round_trip_function_is_too_big_to_compile() -> None:
    """Every function of the round-trip program is small enough for an
    engine to compile.  `_compiled` reads that from the WebAssembly text, so
    no engine is handed the module and the check cannot itself exhaust a
    machine."""
    trees = _all_trees()
    source = _round_trip_source([trees[n] for n in sorted(trees)])
    sizes = _function_sizes(_compiled(source, "md_round_trip.vera").wat)
    assert len(sizes) > len(trees), "a function of its own builds each tree"


def _round_trip_expected(tree: oracle.Node) -> str:
    once = oracle.render(tree)
    twice = oracle.render(oracle.parse(once))
    return _report(tree) + "\n" + base64.b64encode(twice.encode("utf-8")).decode("ascii")


@pytest.mark.parametrize("name", sorted(_all_trees()))
def test_round_trip_cell(name: str, round_trips: dict[str, dict[str, str]]) -> None:
    """Each tree's report, and its rendering rendered again, on every
    runtime, against the oracle."""
    tree = _all_trees()[name]
    assert set(round_trips[name].values()) == {_round_trip_expected(tree)}, name


#: The five shapes spec §9.7.3 puts outside the fixed point.  The first: a
#: paragraph opening with a span fenced by three backticks renders a fence
#: opener, which re-parses as an unclosed code block whose info text is the
#: rest of the line, and an empty code block renders a blank body line:
#: `'```a``b```'` re-renders as `'```a``b```\n\n```'`.  Both earlier
#: runtimes did the same.  Each fails the comparison below, the
#: AssertionError the xfail names, and passes it the day a rule places it.
_NOT_A_FIXED_POINT = {
    "exception-span-opens-a-fence", *_SPEC_GAPS,
    # The same span, from the host tests: MdParagraph([MdCode("a``b")]).
    "host-tree-024",
}


@pytest.mark.parametrize("name", [
    pytest.param(n, marks=pytest.mark.xfail(
        strict=True, raises=AssertionError,
        reason="spec §9.7.3: a shape outside the fixed point"))
    if n in _NOT_A_FIXED_POINT else n
    for n in sorted(_all_trees())])
def test_render_is_a_fixed_point(name: str, round_trips: dict[str, dict[str, str]]) -> None:
    """"re-parsing and re-rendering its output returns the same bytes",
    but for the five shapes the spec names: compared on the module's own
    output."""
    lines = round_trips[name]["native"].split("\n")
    assert lines[1] == lines[-1], name


@pytest.mark.parametrize("name", sorted(_SPEC_GAPS))
def test_repro_a_spec_gap_is_rendered_as_before(
        name: str, round_trips: dict[str, dict[str, str]]) -> None:
    """Each `_SPEC_GAPS` tree renders to the text both earlier runtimes
    wrote, which does not read back as the tree.  Written here by hand, so
    a change to the rule shows as a failure, not as an oracle edit."""
    lines = round_trips[name]["native"].split("\n")
    assert base64.b64decode(lines[1]).decode("utf-8") == _SPEC_GAPS[name][1], name
    assert lines[2] != lines[0], name


@pytest.mark.parametrize("name", sorted(_trees()))
def test_a_tree_the_subset_writes_back_parses_to_itself(
        name: str, round_trips: dict[str, dict[str, str]]) -> None:
    """`md_parse(md_render(b)) == Ok(b)`, compared as trees: the reparsed
    tree the module printed against the tree the program built."""
    lines = round_trips[name]["native"].split("\n")
    assert lines[2] == lines[0], name


@pytest.mark.parametrize("name", sorted(_EXCEPTIONS))
def test_the_spec_s_exceptions_do_not_round_trip(
        name: str, round_trips: dict[str, dict[str, str]]) -> None:
    """The two families the spec names are lost, identically on every
    runtime (the round-trip cell holds them to the oracle)."""
    lines = round_trips[name]["native"].split("\n")
    assert lines[2] != lines[0], name


# ---------------------------------------------------------------------------
# The reported instances and the mutant killers, each written from the
# spec's words in this file, not read from the oracle: the oracle and the
# library could share a misreading that a comparison of the two cannot see.
# ---------------------------------------------------------------------------

_KILLER_SOURCE = """
public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<Diverge, IO>)
{
  let @Nat = match parse_nat(result_unwrap_or(IO.read_line(()), "")) { Ok(@Nat) -> @Nat.0, Err(@String) -> 0 };
  each(@Nat.0)
}

private fn each(@Nat -> @Unit)
  requires(true)
  ensures(true)
  effects(<Diverge, IO>)
{
  if @Nat.0 == 0 then {
    ()
  } else {
    match base64_decode(result_unwrap_or(IO.read_line(()), "")) {
      Ok(@String) -> match md_parse(@String.0) {
        Ok(@MdBlock) -> IO.print(string_join([base64_encode(s2(@MdBlock.0)), base64_encode(md_render(@MdBlock.0))], " ")),
        Err(@String) -> IO.print(@String.0)
      },
      Err(@String) -> IO.print(@String.0)
    };
    IO.print("\\n");
    each(@Nat.0 - 1)
  }
}
"""


def _killed(text: str) -> tuple[str, str]:
    """The tree and the rendering the native runtime gives *text*."""
    source = SHOW + _KILLER_SOURCE
    ran = pipeline.run(_compiled(source, "md_killer.vera"),
                       stdin="1\n" + base64.b64encode(text.encode("utf-8")).decode("ascii") + "\n",
                       budget_s=300).execution
    shown, rendered = ran.stdout.strip("\n").split(" ")
    return (base64.b64decode(shown).decode("utf-8"),
            base64.b64decode(rendered).decode("utf-8"))


#: Input, the tree the spec's words give it (written here by hand), and
#: which rule a mutant of the library would break.
_KILLERS = {
    # Block claims, one per construct (spec §9.7.3 table, rules 1 to 9).
    "blank-line-skipped": ("a\n \t\r\nb", "D(P(T1:a)P(T1:b))"),
    "heading-claims": ("## two ##", "D(H2(T3:two))"),
    "heading-needs-whitespace": ("##two", "D(P(T5:##two))"),
    "heading-seven-is-text": ("####### x", "D(P(T9:####### x))"),
    "heading-closing-needs-space": ("# a#", "D(H1(T2:a#))"),
    "fence-claims": ("~~~~ py \nx\n~~~\n~~~~", "D(K2:py5:x\n~~~)"),
    "fence-unclosed": ("```\nx", "D(K0:1:x)"),
    "break-claims": ("***", "D(B)"),
    "break-underscores": ("___", "D(B)"),
    "break-needs-three": ("--", "D(P(T2:--))"),
    "break-spaced-is-a-list": ("* * *", "D(U((U((P(T1:*))))))"),
    "quote-claims": (">a\nb\n- c", "D(Q(P(T3:a b))U((P(T1:c))))"),
    "quote-one-space": (">  a", "D(Q(P(T2: a)))"),
    "table-claims": ("|a|b|\n|:-|-:|\n|c|", "D(X(((T1:a)(T1:b))((T1:c))))"),
    "table-needs-separator": ("|a|\n|b|", "D(P(T7:|a| |b|))"),
    "table-row-needs-two-bytes": ("|\n| --- |", "D(P(T9:| | --- |))"),
    "separator-needs-a-dash": ("|a|\n||", "D(P(T6:|a| ||))"),
    "bullet-claims": ("+ a\n- b", "D(U((P(T1:a))(P(T1:b))))"),
    "ordered-claims": ("1) a\n2. b", "D(O((P(T1:a))(P(T1:b))))"),
    "paragraph-stops": ("a\n# b", "D(P(T1:a)H1(T1:b))"),
    "paragraph-keeps-table-row": ("a\n|b|\n|-|", "D(P(T9:a |b| |-|))"),
    "continuation-fixed-width": ("- a\n    - b", "D(U((P(T7:a   - b))))"),
    "continuation-three-levels": ("- a\n  - b\n    - c",
                                  "D(U((P(T1:a)U((P(T1:b)U((P(T1:c))))))))"),
    "two-blank-lines-keep-the-list": ("- a\n\n\n- b", "D(U((P(T1:a))(P(T1:b))))"),
    "blank-then-other-kind-ends": ("- a\n\n1. b", "D(U((P(T1:a)))O((P(T1:b))))"),
    # Inline delimiter rules.
    "text-run-maximal": ("a*b", "D(P(T3:a*b))"),
    "span-closes-on-own-length": ("`x``", "D(P(C1:xT1:`))"),
    "span-unclosed-is-text": ("``x`", "D(P(T4:``x`))"),
    "span-strips-one-pair": ("`  `", "D(P(C0:))"),
    "span-keeps-single-space": ("` `", "D(P(C1: ))"),
    "strong-claims": ("**a**", "D(P(S(T1:a)))"),
    "strong-leftover-emph": ("***a** b*", "D(P(S(T1:a)E(T2: b)))"),
    "strong-leftover-text": ("****a**", "D(P(S(T1:a)T2:**))"),
    "unclosed-run-is-empty-emph": ("**unclosed", "D(P(E()T8:unclosed))"),
    "four-unclosed-two-empties": ("****unclosed", "D(P(E()E()T8:unclosed))"),
    "lone-delimiter-is-text": ("a*", "D(P(T2:a*))"),
    "underscore-delimiter": ("_a_", "D(P(E(T1:a)))"),
    "link-matching-bracket": ("[a[b]c](u)", "D(P(L(T5:a[b]c)1:u))"),
    "image-claims": ("![a*b*](s)", "D(P(I4:a*b*1:s))"),
    "link-needs-paren": ("[a] (u)", "D(P(T7:[a] (u)))"),
    # Render, one per construct.
    "render-heading": ("###   h", "D(H3(T1:h))"),
    "render-quote-separator": ("> a\n>\n> b", "D(Q(P(T1:a)P(T1:b)))"),
    "render-ordered": ("3. a\n7. b", "D(O((P(T1:a))(P(T1:b))))"),
    "render-table": ("| a |\n|:-:|\n| b |", "D(X(((T1:a))((T1:b))))"),
    "render-code-block": ("~~~py\nx\n~~~", "D(K2:py1:x)"),
    "render-span-fence": ("`` a`b ``", "D(P(C3:a`b))"),
    "render-span-pad": ("`` `a ``", "D(P(C2:`a))"),
    "render-link": ("[a](u)", "D(P(L(T1:a)1:u))"),
}

#: What each render killer renders to, written from the spec and the forms
#: every runtime wrote before (spec section 9.7.3 does not fix them all).
_RENDERED = {
    "render-heading": "### h",
    "render-quote-separator": "> a\n>\n> b",
    "render-ordered": "1. a\n2. b",
    "render-table": "| a |\n| --- |\n| b |",
    "render-code-block": "```py\nx\n```",
    "render-span-fence": "``a`b``",
    "render-span-pad": "`` `a ``",
    "render-link": "[a](u)",
    "break-claims": "---",
    "paragraph-stops": "a\n\n# b",
    "break-spaced-is-a-list": "- - *",
    "strong-leftover-emph": "**a*** b*",
}


@pytest.mark.parametrize("name", sorted(_KILLERS))
def test_repro_mutant_killer(name: str) -> None:
    text, tree = _KILLERS[name]
    shown, rendered = _killed(text)
    assert shown == tree, (name, shown)
    if name in _RENDERED:
        assert rendered == _RENDERED[name], (name, rendered)


def test_repro_two_blank_lines_do_not_close_a_list() -> None:
    """Spec §9.7.3: "A blank line does not close a list while the next
    non-blank line is another item of the same kind."  Both earlier
    runtimes made two lists of `- a`, two blank lines, `- b`."""
    assert _killed("- a\n\n\n- b")[0] == "D(U((P(T1:a))(P(T1:b))))"


def test_repro_the_wasi_target_takes_markdown() -> None:
    """`--target wasi-p2` refused a program calling a Markdown built-in."""
    from vera.codegen.wasi import emit_wasi_component
    emit_wasi_component(_compiled(DRIVER, "md_driver.vera"))


def _declares_md_import(wat: str) -> bool:
    return any(f'(import "vera" "{name}"' in wat for name in (
        "md_parse", "md_render", "md_has_heading", "md_has_code_block",
        "md_extract_code_blocks"))


def test_repro_markdown_declares_no_host_import() -> None:
    """The module imports nothing for Markdown and holds the five bodies."""
    wat = _compiled(DRIVER, "md_driver.vera").wat
    assert not _declares_md_import(wat)
    names = wat_fn_names(wat)
    for fn in ("md_parse", "md_render", "md_has_heading", "md_has_code_block",
               "md_extract_code_blocks"):
        assert fn in names, (fn, [n for n in names if "md" in n])


def test_the_absence_check_sees_an_import() -> None:
    """`_declares_md_import` fails on a module that declares one."""
    assert _declares_md_import(
        '(import "vera" "md_parse" (func $vera.md_parse (param i32 i32) (result i32)))')


def test_md_has_heading_requires_a_level_from_one_to_six() -> None:
    """Spec §9.7.3 gives `md_has_heading` `requires(@Nat.0 >= 1 &&
    @Nat.0 <= 6)`: a call with level 7 fails it, and the run stops naming
    the function, where a missing clause would answer `false`."""
    ran = pipeline.run(pipeline.compile("""
public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  if md_has_heading(MdDocument([]), 7) then { IO.print("yes") } else { IO.print("no") }
}
""", file="level.vera").result, budget_s=120)
    assert ran.trap is not None and "md_has_heading" in str(ran.trap), ran


# ---------------------------------------------------------------------------
# Depth: nesting is bounded only by the heap
# ---------------------------------------------------------------------------
#
# Spec §9.7.3: nesting is bounded only by the heap.  Every walk keeps the
# containers still open as frames on the heap, so each nesting construct
# parses, renders back and answers every accessor 20,000 deep on all three
# runtimes, far past where a walk on the WebAssembly stack ends.  A
# document is read from text; a tree only a program can build (an
# emphasis, a strong emphasis or a document inside another) is built by the
# driver.  The expected answers are written by formula here, not by the
# oracle, whose walks recurse.
#
# What `test_repro_depth_20000` kills: one mutant for each walk, each
# putting that walk's nesting back on the call stack, every one passing
# every cell above and stopping here with the call stack exhausted:
#
#   md_parse, blocks     a quote's lines parsed by a nested `mp_go`
#   md_parse, inlines    a link's label read by a nested `mi_go`
#   md_render, blocks    `mr_pieces` waiting on the container outside it
#   md_render, inlines   a link's label written by a nested `mo_go`
#   md_has_heading       a quote's blocks asked by a nested `mh_go`
#   md_extract_code_blocks  a quote's blocks read by a nested `me_go`
#
# (`md_has_code_block` is `md_extract_code_blocks`'s walk.)

_DEPTH = 20_000

_DEPTH_DRIVER = """
private fn wrap(@Nat, @Nat, @MdBlock -> @MdBlock)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(pure)
{
  if @Nat.0 == 0 then {
    @MdBlock.0
  } else {
    let @MdBlock = if @Nat.1 == 0 then {
      MdBlockQuote([@MdBlock.0])
    } else {
      if @Nat.1 == 1 then {
        MdDocument([@MdBlock.0])
      } else {
        MdList(@Nat.1 == 3, [[@MdBlock.0]])
      }
    };
    wrap(@Nat.1, @Nat.0 - 1, @MdBlock.0)
  }
}

private fn wrapi(@Nat, @Nat, @MdInline -> @MdInline)
  requires(true)
  ensures(true)
  decreases(@Nat.0)
  effects(pure)
{
  if @Nat.0 == 0 then {
    @MdInline.0
  } else {
    let @MdInline = if @Nat.1 == 0 then {
      MdEmph([@MdInline.0])
    } else {
      if @Nat.1 == 1 then {
        MdStrong([@MdInline.0])
      } else {
        MdLink([@MdInline.0], "u")
      }
    };
    wrapi(@Nat.1, @Nat.0 - 1, @MdInline.0)
  }
}

private fn flag(@Bool -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  if @Bool.0 then {
    "1"
  } else {
    "0"
  }
}

private fn report(@MdBlock, @String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @String = md_render(@MdBlock.0);
  let @String = if @String.1 == "doc" then {
    match md_parse(@String.0) {
      Ok(@MdBlock) -> md_render(@MdBlock.0),
      Err(@String) -> @String.0
    }
  } else {
    "-"
  };
  string_join([@String.2, @String.1, flag(md_has_heading(@MdBlock.0, 1)), flag(md_has_heading(@MdBlock.0, 2)), flag(md_has_code_block(@MdBlock.0, "py")), string_join(md_extract_code_blocks(@MdBlock.0, "py"), ","), @String.0], "|")
}

private fn one(@String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  if string_starts_with(@String.0, "tree ") then {
    let @Nat = match parse_nat(string_slice(@String.0, 7, string_length(@String.0))) {
      Ok(@Nat) -> @Nat.0,
      Err(@String) -> 0
    };
    let @Nat = match parse_nat(string_slice(@String.0, 5, 6)) {
      Ok(@Nat) -> @Nat.0,
      Err(@String) -> 0
    };
    let @MdBlock = if @Nat.0 < 4 then {
      wrap(@Nat.0, @Nat.1, if @Nat.0 == 1 then {
        MdCodeBlock("py", "a")
      } else {
        MdHeading(1, [MdText("x")])
      })
    } else {
      MdParagraph([wrapi(@Nat.0 - 4, @Nat.1, MdText("x"))])
    };
    report(@MdBlock.0, "tree")
  } else {
    match md_parse(@String.0) {
      Ok(@MdBlock) -> report(@MdBlock.0, "doc"),
      Err(@String) -> @String.0
    }
  }
}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<Diverge, IO>)
{
  let @Nat = match parse_nat(result_unwrap_or(IO.read_line(()), "")) {
    Ok(@Nat) -> @Nat.0,
    Err(@String) -> 0
  };
  each(@Nat.0)
}

private fn each(@Nat -> @Unit)
  requires(true)
  ensures(true)
  effects(<Diverge, IO>)
{
  if @Nat.0 == 0 then {
    ()
  } else {
    match base64_decode(result_unwrap_or(IO.read_line(()), "")) {
      Ok(@String) -> IO.print(base64_encode(one(@String.0))),
      Err(@String) -> IO.print(@String.0)
    };
    IO.print("\\n");
    each(@Nat.0 - 1)
  }
}
"""


def _depth_cases(n: int) -> dict[str, tuple[str, str]]:
    """Each nesting construct at depth *n*: the driver's input, and the
    report the spec's rules give it (the rendering, `md_has_heading` at
    levels 1 and 2, `md_has_code_block` and `md_extract_code_blocks` for
    `py`, and the rendering of the rendering read back)."""
    q, ul, ol = "> " * n, "- " * n, "1. " * n

    def rep(kind: str, text: str, h1: bool, code: bool) -> str:
        # A tree's rendering is not read back: an emphasis's runs read as
        # a strong emphasis and text, and the documents' cells ask the
        # round trip.
        return "|".join([kind, text, "1" if h1 else "0", "0", "1" if code else "0",
                         "a" if code else "", text if kind == "doc" else "-"])

    fence = ["```py", "a", "```"]
    quote_doc = "\n".join([">" * n + " # x"] + [">" * n + " " + f for f in fence])
    quote_out = "\n".join([q + "# x", "> " * (n - 1) + ">"] + [q + f for f in fence])
    item_doc = "\n".join(["- " * n + "# x"] + ["  " * n + f for f in fence])
    item_out = "\n".join([ul + "# x"] + ["  " * n + f for f in fence])
    ordered_doc = "\n".join(["1. " * n + "# x"] + ["   " * n + f for f in fence])
    ordered_out = "\n".join([ol + "# x"] + ["   " * n + f for f in fence])
    link = "[" * n + "x" + "](u)" * n
    return {
        "doc-quotes": (quote_doc, rep("doc", quote_out, True, True)),
        "doc-unordered-items": (item_doc, rep("doc", item_out, True, True)),
        "doc-ordered-items": (ordered_doc, rep("doc", ordered_out, True, True)),
        "doc-links": (link, rep("doc", link, False, False)),
        "tree-quotes": (f"tree 0 {n}", rep("tree", q + "# x", True, False)),
        "tree-documents": (f"tree 1 {n}", rep("tree", "```py\na\n```", False, True)),
        "tree-unordered-lists": (f"tree 2 {n}", rep("tree", ul + "# x", True, False)),
        "tree-ordered-lists": (f"tree 3 {n}", rep("tree", ol + "# x", True, False)),
        "tree-emphasis": (f"tree 4 {n}", rep("tree", "*" * n + "x" + "*" * n, False, False)),
        "tree-strong": (f"tree 5 {n}", rep("tree", "**" * n + "x" + "**" * n, False, False)),
        "tree-links": (f"tree 6 {n}", rep("tree", link, False, False)),
    }


@functools.cache
def _depth_outputs(tmp: str) -> dict[str, dict[str, str]]:
    cases = _depth_cases(_DEPTH)
    names = sorted(cases)
    texts = [cases[name][0] for name in names]
    hosts = _hosts(_DEPTH_DRIVER, "md_depth.vera", _stdin(texts), len(texts), Path(tmp))
    return {name: {host: out[i] for host, out in hosts.items()} for i, name in enumerate(names)}


@pytest.fixture(scope="module")
def depth_outputs(tmp_path_factory: pytest.TempPathFactory) -> dict[str, dict[str, str]]:
    return _depth_outputs(str(tmp_path_factory.mktemp("md_depth")))


@pytest.mark.parametrize("name", sorted(_depth_cases(2)))
def test_repro_depth_20000(name: str, depth_outputs: dict[str, dict[str, str]]) -> None:
    """Each nesting construct 20,000 deep parses, renders back and answers
    every accessor, on every runtime."""
    expected = _depth_cases(_DEPTH)[name][1]
    got = depth_outputs[name]
    assert set(got) >= {"native", "wasi"}, got.keys()
    for host, out in got.items():
        assert out == expected, (name, host, out[:120], out[-200:])


@pytest.mark.parametrize("name", sorted(n for n in _depth_cases(2) if n.startswith("doc-")))
def test_the_depth_formulas_agree_with_the_oracle(name: str) -> None:
    """The formulas the document cells hold the library to give the
    oracle's answers at a depth the oracle's own recursion reaches.  The
    oracle reads text, so the tree cells' renderings are the spec's forms
    written out."""
    text, expected = _depth_cases(3)[name]
    tree = oracle.parse(text)
    out = oracle.render(tree)
    assert expected == "|".join([
        "doc", out, "1" if oracle.has_heading(tree, 1) else "0",
        "1" if oracle.has_heading(tree, 2) else "0",
        "1" if oracle.has_code_block(tree, "py") else "0",
        ",".join(oracle.extract_code_blocks(tree, "py")), oracle.render(oracle.parse(out))])


#: The depth cost gate: each depth cell at two depths eight times apart.
_DEPTH_COST = 500


@functools.cache
def _counted(source: str, name: str):
    """*source* compiled once with the work counters in: they are a
    compile-time switch, so the environment holds only for the compile,
    and every measurement of the program runs the one module."""
    with pytest.MonkeyPatch.context() as patch:
        patch.setenv("VERA_WORK_COUNTERS", "1")
        compiled = pipeline.compile(source, file=name)
    assert compiled.ok, compiled
    return compiled


@functools.cache
def _depth_work(name: str, n: int) -> dict[str, int]:
    compiled = _counted(_DEPTH_DRIVER, "md_depth_cost.vera")
    text, expected = _depth_cases(n)[name]
    ran = pipeline.run(compiled, stdin=_stdin([text]), budget_s=300).execution
    assert _decode(ran.stdout, 1) == [expected], name
    return dict(ran.work)


@pytest.mark.parametrize("counter", ["alloc_bytes", "copied_bytes"])
@pytest.mark.parametrize("name", sorted(_depth_cases(2)))
def test_depth_costs_grow_linearly(name: str, counter: str) -> None:
    """Eight times the depth costs at most sixteen times the bytes: no
    level copies the lines or the text of the levels inside it."""
    small = _depth_work(name, _DEPTH_COST)
    large = _depth_work(name, _DEPTH_COST * _COST_FACTOR)
    assert large[counter] / max(small[counter], 1) <= 16, (name, counter, small, large)


# ---------------------------------------------------------------------------
# The time gate: instructions run at two depths four times apart
# ---------------------------------------------------------------------------

#: The time gate's smaller depth; the larger is four times it.  Below a few
#: thousand a walk's linear part hides a quadratic one: the parser that
#: checked its whole stack at each append grew `doc-quotes` 7.0 times from
#: 1,000 and 9.5 times from 4,000.
_FUEL_DEPTH = 4000

#: How many times four times its cost at depth n a cell may cost at 4n.
#: The collector's runs fall at different points at the two depths, which
#: moves a linear cell's growth between 3.8 and 6.9 times from 4,000; a
#: walk that does work in proportion to the depth at each level grows 9.5
#: times or more.
_FUEL_FACTOR = 2

#: The fuel each measured run starts with: more than any cell burns.
_FUEL_TANK = 1 << 62


def _fuel(name: str, n: int) -> int:
    """The engine's fuel the depth driver burns on cell *name* at depth *n*:
    one unit for each WebAssembly instruction it runs, the collector's
    included, so the same count on every run and every machine."""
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

    text, expected = _depth_cases(n)[name]
    with pytest.MonkeyPatch.context() as patch:
        patch.setattr(wasmtime, "Config", Fuelled)
        patch.setattr(wasmtime, "Store", Metered)
        ran = pipeline.run(_compiled(_DEPTH_DRIVER, "md_depth.vera"),
                           stdin=_stdin([text]), budget_s=300).execution
    assert _decode(ran.stdout, 1) == [expected], name
    return _FUEL_TANK - tanks[0].get_fuel()


def test_repro_no_walk_grows_faster_than_its_depth() -> None:
    """Each depth cell at four times the depth runs at most
    `_FUEL_FACTOR` times four times the instructions.  The work counters
    above see bytes allocated, copied and collected; a walk that rereads
    its frames at each level allocates nothing more, and only its time
    grows (an append whose frame is written in its argument, with a field
    computed as an `Int`, has the whole stack checked each time).  The
    cells reach every walk: each renders its tree, parses the rendering
    back and asks the three accessors of it, and the `doc-` cells parse a
    deep document first."""
    over = {}
    for name in sorted(_depth_cases(2)):
        small, large = _fuel(name, _FUEL_DEPTH), _fuel(name, 4 * _FUEL_DEPTH)
        if large > _FUEL_FACTOR * 4 * small:
            over[name] = (small, large, round(large / small, 2))
    assert not over, over


# ---------------------------------------------------------------------------
# Eager collection
# ---------------------------------------------------------------------------

def test_eager_collection_sample(monkeypatch: pytest.MonkeyPatch) -> None:
    """A sample of cells with a collection on every allocation."""
    monkeypatch.setenv("VERA_EAGER_GC", "1")
    compiled = pipeline.compile(DRIVER, file="md_driver_eager.vera")
    assert compiled.ok, compiled
    names = sorted(_cells())[::97]
    texts = [_cells()[n] for n in names]
    ran = pipeline.run(compiled, stdin=_stdin(texts), budget_s=900)
    got = _decode(ran.execution.stdout, len(texts))
    assert got == [_expected(t) for t in texts]


# ---------------------------------------------------------------------------
# The cost gate: work at two sizes eight times apart
# ---------------------------------------------------------------------------

_SECTION = ("# Heading *one*\n\nSome **strong** and `code` and [a link](http://x.y) "
            "in a paragraph that runs on.\nIt continues here.\n\n- item one\n- item two\n"
            "  - nested\n\n> quoted *text*\n> more\n\n| a | b |\n| --- | --- |\n| c | d |\n\n"
            "```vera\nlet x = 1\n```\n\n---\n\n")
_COST_SMALL = 25
_COST_FACTOR = 8

_COST_PROGRAM = """
public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  match base64_decode(result_unwrap_or(IO.read_line(()), "")) {
    Ok(@String) -> match md_parse(@String.0) {
      Ok(@MdBlock) -> IO.print(nat_to_string(string_length(md_render(@MdBlock.0)))),
      Err(@String) -> IO.print(@String.0)
    },
    Err(@String) -> IO.print(@String.0)
  }
}
"""


@functools.cache
def _work(n: int) -> dict[str, int]:
    compiled = _counted(_COST_PROGRAM, "cost.vera")
    doc = _SECTION * n
    # The run's budget is the suite's one way to stop a run that does not
    # end: past it the worker process ends, naming this test.
    ran = pipeline.run(compiled, stdin=base64.b64encode(doc.encode("utf-8")).decode("ascii") + "\n",
                       budget_s=300).execution
    assert ran.stdout == str(len(oracle.render(oracle.parse(doc)).encode("utf-8"))), ran.stdout[:200]
    return dict(ran.work)


def test_allocated_bytes_grow_linearly() -> None:
    small = _work(_COST_SMALL)
    large = _work(_COST_SMALL * _COST_FACTOR)
    assert large["alloc_bytes"] / small["alloc_bytes"] <= 16, (small, large)


def test_copied_bytes_grow_linearly() -> None:
    """Bytes an append copies when it cannot extend in place (#2036)."""
    small = _work(_COST_SMALL)
    large = _work(_COST_SMALL * _COST_FACTOR)
    assert large["copied_bytes"] / max(small["copied_bytes"], 1) <= 16, (small, large)


def test_collector_work_per_allocated_byte_is_bounded() -> None:
    large = _work(_COST_SMALL * _COST_FACTOR)
    per = (large["walked_bytes"] + large["marked_bytes"]) / large["alloc_bytes"]
    assert per <= 6, (per, large)
