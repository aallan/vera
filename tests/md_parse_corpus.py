"""The `md_parse` corpus: Markdown documents, by case id.

`tests/test_markdown_in_module_1731.py` runs every one on the native
runtime, in Node and as a WASI component, against the spec oracle
(`tests/md_spec_oracle.py`).  The inputs were gathered for the #1301
differential between the two parsers the runtimes once held; the ids keep
the divergence class each was gathered for.
"""

from __future__ import annotations

import random

# ---------------------------------------------------------------------------
# Corpus
# ---------------------------------------------------------------------------

# The divergence classes #1301 measured, each with the one-line repro the
# issue records.  Keeping the ids equal to the class names means a failure
# report names the class directly.
#
# Class 4 (*tight bullet marker*, 7 inputs, "table-adjacent") is absent:
# the issue records no repro for it — its repro, native and browser
# columns are all "—" — and no bullet-beside-a-table shape tried here
# reproduces it.  Rather than invent one, it is left to the generated
# sweep below, which takes every bullet marker against every table line.
CLASS_REPROS: list[tuple[str, str]] = [
    ("class1_plain_text_runs", "**unclosed"),
    ("class2_continuation_indent", "- a\n   b"),
    ("class3_emphasis_scanning", "***both***"),
    ("class5_table_without_separator", "| a | b |\n- li"),
    ("class6_list_nesting_three", "- a\n  - b\n    - c"),
    ("class7_loose_list", "- a\n\n- b"),
    ("class8_break_internal_spaces", "*   *   *"),
    ("class9_plus_bullet", "+ item"),
    ("class9_paren_ordered", "1) one"),
]

# Structural block shapes: every line template the §9.7.3 subset can open
# a block with, plus the near-misses that decide which branch takes the
# line.  The generator below takes them 1, 2 and 3 at a time, so a
# dispatch-order difference between the two parsers shows up as soon as
# two branches compete for the same line.
_BLOCK_LINES: list[str] = [
    "# h1",
    "###### h6",
    "####### seven",
    "#nospace",
    "## trailing ##",
    "```py",
    "~~~",
    "```",
    "code body",
    "---",
    "***",
    "___",
    "*   *   *",
    "- - -",
    "----",
    "> quoted",
    ">nospace",
    ">",
    "- a",
    "* a",
    "+ a",
    "-nospace",
    "1. one",
    "2) two",
    "10. ten",
    "1.nospace",
    "| a | b |",
    "| --- | --- |",
    "| :-: | ---: |",
    "|single",
    "a | b",
    "plain text",
    "  indented two",
    "   indented three",
    "\tindented tab",
    "",
    "   ",
]

# Inline shapes, each parsed inside a one-line paragraph.  Delimiter runs
# of every length up to four, matched and unmatched, because the
# reference's run-length scan and a naive two-character scan agree on the
# matched cases and part company on the rest.
_INLINE_TEXTS: list[str] = [
    "plain",
    "*em*",
    "**strong**",
    "***both***",
    "****quad****",
    "*unclosed",
    "**unclosed",
    "***unclosed",
    "a*b*c",
    "a**b**c",
    "a***b***c",
    "_em_",
    "__strong__",
    "___both___",
    "_unclosed",
    "__unclosed",
    "*a_b*",
    "_a*b_",
    "**a*b**",
    "*a**b*",
    "`code`",
    "``a`b``",
    "```triple```",
    "`unclosed",
    "``unclosed`",
    "` x `",
    "`  `",
    "``",
    "a`b`c",
    "[text](url)",
    "[](url)",
    "[text]()",
    "[unclosed(url)",
    "[text]no-paren",
    "[a[b]c](url)",
    "![alt](src)",
    "![](src)",
    "!not-an-image",
    "![alt]no-paren",
    "[*em*](url)",
    "![*em*](src)",
    "*[link](url)*",
    "`*not em*`",
    "*`code`*",
    "text *em* `code` [l](u) ![i](s) **s** end",
    "*",
    "**",
    "***",
    "_",
    "__",
    "`",
    "[",
    "]",
    "!",
    "![",
    "*a",
    "a*",
    "**a",
    "a**",
    "a * b * c",
    "a ** b ** c",
]

# Delimiter-run boundaries — the shapes that pin §9.7.3's two scan rules
# and separate them from the readings they are easily mistaken for
# (#1386 review).  A code span closes at the next OCCURRENCE of its run
# length, which may be the leading part of a longer run, so `x`` is a
# span plus a literal backtick rather than literal text throughout; and
# an emphasis run of two or more with no closing pair is retried from
# its own second character, so it yields an EMPTY emphasis rather than
# literal text.  Both hosts already agree here — these keep it that way,
# and keep the spec sentence honest about which reading is canonical.
_SPAN_LINES: list[str] = [
    # Named shapes.
    "`a``",
    "``a`",
    "``a``",
    "`a``b`",
    "`a```",
    "```a`",
    "``a```",
    "`a`b`",
    "``a``b``",
    # Unclosed runs of each length, alone and against text.
    "`unclosed",
    "``unclosed",
    "```unclosed",
    "a`b",
    "a``b",
    "a`b`c",
    "a``b``c",
    "x`y``z",
    # Space stripping, which turns on the content's length.
    "` `",
    "`  `",
    "`   `",
    # Emphasis runs: two or more with no closing pair is retried from the
    # run's own second character, so it yields an EMPTY emphasis.
    "*unclosed",
    "**unclosed",
    "***unclosed",
    "****unclosed",
    "**a*b",
    "***a**b",
]

# Every opening run length against every closing run length, bare and
# with trailing text.  The 3x3 matrix is what separates "closes on a run
# of exactly n" from "closes at the next occurrence of n", which are the
# same answer on the diagonal and differ off it (#1386 review).
_SPAN_LINES += [
    f"{'`' * o}a{'`' * c}{tail}"
    for o in (1, 2, 3)
    for c in (1, 2, 3)
    for tail in ("", "b")
]

# Carriage returns: a CRLF document split on "\n" leaves a trailing "\r"
# on every line, and a lone "\r" can appear mid-line.  ECMAScript's "."
# excludes "\r" where Python's does not, so these are the shapes that
# tell a grammar naming its own character classes from one leaning on
# the shorthands (spec §9.7.3, "Character classes").
_CR_LINES: list[str] = [
    "# heading\r",
    "###### six\r",
    "para\r",
    "- item\r",
    "1. item\r",
    "> quote\r",
    "---\r",
    "```py\r",
    "| a | b |\r\n| --- | --- |\r",
    "# a\rb",
    "para\rmore",
    "- a\r- b",
    "\r",
    "a\r\nb\r\n",
]

# Whitespace the two hosts' *shorthands* disagree about.  `String.trim`
# strips U+00A0, U+3000 and U+FEFF where `str.strip` does not, and
# `str.strip` strips U+001C..U+001F and U+0085 where `String.trim` does
# not; a regex `\s` covers a third set again.  The grammar names its own
# class precisely so none of that leaks in, and these are the inputs that
# hold it to it — without them a parser reverting to `trim()` passes the
# whole corpus unnoticed (measured: it did).
_WS_CLASS_LINES: list[str] = [
    "# heading\u00a0",
    "#\u00a0heading",
    "para\u00a0",
    "para\u3000",
    "\ufeffpara",
    "- item\u00a0",
    "-\u00a0item",
    "1.\u00a0item",
    "> quote\u00a0",
    "---\u00a0",
    "\u00a0",
    "\u001c",
    "para\u0085more",
    "```py\u00a0\ncode\n```",
    "|\u00a0a\u00a0|\u00a0b\u00a0|\n| --- | --- |",
    "- a\n\u00a0 b",
]

# Alphabet for the seeded fuzz leg: markdown-significant tokens beside
# ordinary words, so a random draw produces plausible-but-adversarial
# documents rather than noise no parser branch reaches.  Deliberately no
# exotic whitespace — the shared grammar names its whitespace class
# explicitly (spec §9.7.3), and a corpus of U+00A0 would test that
# decision rather than the parsers.
_FUZZ_TOKENS: list[str] = [
    "#", "##", "###", "- ", "* ", "+ ", "1. ", "2) ", "> ", ">", "|",
    "```", "~~~", "---", "***", "___", "`", "``", "*", "**", "_", "__",
    "[", "]", "(", ")", "!", "word", "a", " ", "  ", "   ", "\t", ":",
    "-", "text", "x",
]


def _fuzz_documents(count: int, seed: int) -> list[tuple[str, str]]:
    """Deterministic pseudo-random documents built from `_FUZZ_TOKENS`."""
    rng = random.Random(seed)
    out: list[tuple[str, str]] = []
    for n in range(count):
        lines = []
        for _ in range(rng.randint(1, 5)):
            lines.append(
                "".join(
                    rng.choice(_FUZZ_TOKENS)
                    for _ in range(rng.randint(1, 7))
                )
            )
        out.append((f"fuzz{n:04d}", "\n".join(lines)))
    return out


def md_corpus() -> list[tuple[str, str]]:
    """The full `(case_id, markdown)` corpus, in a stable order.

    Deterministic: the same list on every run and on every platform, so a
    divergence reported by the gate is reproducible from its id alone.
    """
    cases: list[tuple[str, str]] = list(CLASS_REPROS)

    for idx, line in enumerate(_BLOCK_LINES):
        cases.append((f"block1_{idx:02d}", line))
    for i, first in enumerate(_BLOCK_LINES):
        for j, second in enumerate(_BLOCK_LINES):
            cases.append((f"block2_{i:02d}_{j:02d}", f"{first}\n{second}"))
    # Three-line shapes are the ones that reach a continuation *inside* an
    # already-open block (a list item's second line, a quote's lazy third).
    # Taking the full product would be 47k documents; a rotation over the
    # openers keeps every opener paired with every follower twice.
    for i, first in enumerate(_BLOCK_LINES):
        for j, second in enumerate(_BLOCK_LINES):
            third = _BLOCK_LINES[(i + j) % len(_BLOCK_LINES)]
            cases.append(
                (f"block3_{i:02d}_{j:02d}", f"{first}\n{second}\n{third}"),
            )

    for idx, text in enumerate(_INLINE_TEXTS):
        cases.append((f"inline_{idx:02d}", text))
        # The same inline content in the three other positions that reach
        # the inline parser: a heading, a quote, and a table cell.
        cases.append((f"inline_h_{idx:02d}", f"## {text}"))
        cases.append((f"inline_q_{idx:02d}", f"> {text}"))
        cases.append(
            (f"inline_t_{idx:02d}", f"| {text} | b |\n| --- | --- |"),
        )

    for idx, line in enumerate(_CR_LINES):
        cases.append((f"cr_{idx:02d}", line))
    for idx, line in enumerate(_WS_CLASS_LINES):
        cases.append((f"ws_{idx:02d}", line))
    for idx, line in enumerate(_SPAN_LINES):
        cases.append((f"span_{idx:02d}", line))

    cases.extend(_fuzz_documents(600, seed=1301))
    return cases


# ---------------------------------------------------------------------------
# The inputs of the host implementations' own tests
# ---------------------------------------------------------------------------

#: Texts the host-only Markdown tests (`tests/test_markdown.py` and the
#: browser parity batteries in `tests/test_browser.py`) parsed, kept as
#: inputs when those tests went with the host implementations (#1731),
#: less the ones the corpus above already holds.
HOST_TEST_TEXTS: list[str] = [
    '   \n  \n  ',
    '![alt](img.png)',
    '# Hello',
    '# Just a heading',
    '# Title',
    '# Title\n\nIntro line\ncontinued here.\n\n> note one\n> note two\n\n- a\n  b\n- c\n\n```rs\nfn one() {}\nfn two() {}\n```\n\n---\n',
    '# Title\n\nIntro line continued here.\n\n> note one note two\n\n- a b\n- c\n\n```rs\nfn one() {}\nfn two() {}\n```\n\n---',
    '# Title\n\nSome text.',
    '# Title\n\nText',
    '# Title *emph* **strong** `code`\n\nPara [link](https://x.example/) and ![alt](img.png) tail\n\n> quoted *deep* text\n\n- alpha\n- beta\n\n1. one\n2. two\n\n---\n\n| h1 | h2 |\n| --- | --- |\n| *c1* | c2 |\n\n```py\ncode_here()\n```\n',
    '# Welcome\n\nHello, **world**!\n\n```vera\nlet x = 42\n```',
    '## Heading',
    '## Title ##',
    '### Heading',
    '#### Heading',
    '##### Heading',
    '###### Heading',
    '* alpha\n* beta',
    '**bold**',
    '*em* and **strong** and `code` in one line',
    '*em* and **strong** and `code` in one line\n',
    '*emphasis*',
    '*italic*',
    '- ',
    '- \n- b',
    '- a\n- ',
    '- first\n  continued\n',
    '- first\n  continued\n- second\n\n1. one\n   also one\n2. two\n\n> ## Quoted\n>\n> ```py\n> x = 1\n> ```\n',
    '- first continued',
    '- item\n  ```py\n  a = 1\n  b = 2\n  ```',
    '- item\n  ```py\n  a = 1\n  b = 2\n  ```\n',
    '- item 1\n- item 2',
    '- item 1\n- item 2\n- item 3',
    '- one\n- two',
    '---\n>\n',
    '1) first\n2) second',
    '1. a\n2. \n3. c',
    '1. first\n2. second',
    '1. one\n   also one\n2. two\n',
    '1. one also one\n2. two',
    '> # H\n>\n> para\n>\n> ```py\n> x = 1\n> ```',
    '> # H\n>\n> para\n>\n> ```py\n> x = 1\n> ```\n',
    '> ## Quoted\n>\n> ```py\n> x = 1\n> ```',
    '> ## Quoted\n>\n> ```py\n> x = 1\n> ```\n',
    '> ## Quoted heading',
    '> - a\n>   b\n> - c\n',
    '> - a b\n> - c',
    '> ```sh\n> one\n> two\n> ```',
    '> ```sh\n> one\n> two\n> ```\n',
    '> a\n\n>\n\n> b',
    '> a\n\n>\n\n> b\n',
    '> a\n>\n> - b\n> - c',
    '> a\n>\n> - b\n> - c\n',
    '> a\n>\n> b',
    '> a\n>\n> b\n',
    '> a\n> b\n',
    '> a\nb\n',
    '> a b',
    '> line one\n> line two',
    '> no space',
    '> quoted text',
    '>no space\n',
    'Hello world',
    'Some text here.',
    '[click](https://example.com)',
    '[text](http://example.com) then ![alt](img.png)',
    '[text](http://example.com) then ![alt](img.png)\n',
    '```\ncode\n```',
    '```\nline1\nline2\nline3\n```',
    '```\nstuff\n```',
    '```a``b```',
    '```python\ncode\n```',
    '```python\nprint(1)\n```',
    '```python\nprint(1)\n```\n\n```python\nprint(2)\n```',
    '```python\nprint(42)\n```',
    '```python\npy\n```\n\n```rust\nrs\n```',
    '``double``',
    'a\n\nb',
    'above\n\n---\n\nbelow',
    'after',
    'before',
    'hello\nworld\n',
    'hello *world* `code`',
    'hello world',
    'line one\nline two',
    'para one\n\npara two',
    'use `code` here',
    'x `    `',
    'x `   x   `',
    'x `  x  `',
    'x ` `',
    'x ` a`',
    'x ``  `  ``',
    'x ``  `x`  ``',
    'x `` `x ``',
    'x `` x` ``',
    'x ```a``b```',
    'x ``a`b``',
    'x `a `',
    'x `code`',
    '| A | B |\n| --- | --- |\n| 1 | 2 |',
    '| A | B |\n|---|---|\n| 1 | 2 |',
    '| X | Y |\n| --- | --- |\n| a | b |\n| c | d |',
    '~~~\ncode\n~~~',
    '\ufeffhi',
]

#: The large ones, by the expression that builds each.  The two nested
#: 5,000 deep (`'>' * 5000 + ' x'` and `'- ' * 5000 + 'x'`) are not here:
#: they are past the call stack on every runtime, which
#: `tests/test_markdown_in_module_1731.py` pins as a depth test.
HOST_TEST_LARGE: dict[str, str] = {
    "headings-200": "# heading\n\nparagraph text\n\n" * 200,
    "numeral-5000": "9" * 5000 + ". x",
    "siblings-20000": "x\n\n" * 20000,
}

#: Trees the same tests rendered or walked, in the oracle's tuple form
#: (`tests/md_spec_oracle.py`).
HOST_TEST_TREES: list[tuple] = [
    ('heading', 2, [('text', 'Title')]),
    ('para', [('text', 'Hello')]),
    ('codeblock', 'python', 'print(42)'),
    ('break',),
    ('para', [('emph', [('text', 'italic')])]),
    ('para', [('strong', [('text', 'bold')])]),
    ('para', [('link', [('text', 'click')], 'https://example.com')]),
    ('para', [('image', 'alt', 'img.png')]),
    ('doc', [('heading', 1, [('text', 'Hello')])]),
    ('doc', [('para', [('text', 'Some text here.')])]),
    ('doc', [('codeblock', 'python', 'print(42)')]),
    ('doc', [('list', False, [[('para', [('text', 'item 1')])], [('para', [('text', 'item 2')])]])]),
    ('doc', [('list', True, [[('para', [('text', 'first')])], [('para', [('text', 'second')])]])]),
    ('doc', [('quote', [('para', [('text', 'quoted')])])]),
    ('doc', [('table', [[[('text', 'A')], [('text', 'B')]], [[('text', '1')], [('text', '2')]]])]),
    ('doc', [('quote', [('para', [('text', 'a')]), ('para', [('text', 'b')])])]),
    ('doc', [('quote', [('para', [('text', 'a')]), ('list', False, [[('para', [('text', 'b')])], [('para', [('text', 'c')])]])])]),
    ('doc', [('quote', [('heading', 1, [('text', 'H')]), ('para', [('text', 'para')]), ('codeblock', 'py', 'x = 1')])]),
    ('doc', [('break',), ('quote', [])]),
    ('doc', [('quote', [('para', [('text', 'a')])]), ('quote', []), ('quote', [('para', [('text', 'b')])])]),
    ('para', [('code', 'code')]),
    ('para', [('text', 'x '), ('code', 'code')]),
    ('para', [('code', 'a`b')]),
    ('para', [('text', 'x '), ('code', 'a`b')]),
    ('para', [('code', 'a``b')]),
    ('para', [('text', 'x '), ('code', 'a``b')]),
    ('para', [('code', '`x')]),
    ('para', [('text', 'x '), ('code', '`x')]),
    ('para', [('code', 'x`')]),
    ('para', [('text', 'x '), ('code', 'x`')]),
    ('para', [('code', ' ')]),
    ('para', [('text', 'x '), ('code', ' ')]),
    ('para', [('code', ' x ')]),
    ('para', [('text', 'x '), ('code', ' x ')]),
    ('para', [('code', '  ')]),
    ('para', [('text', 'x '), ('code', '  ')]),
    ('para', [('code', '  x  ')]),
    ('para', [('text', 'x '), ('code', '  x  ')]),
    ('para', [('code', ' `x` ')]),
    ('para', [('text', 'x '), ('code', ' `x` ')]),
    ('para', [('code', ' ` ')]),
    ('para', [('text', 'x '), ('code', ' ` ')]),
    ('para', [('code', ' a')]),
    ('para', [('text', 'x '), ('code', ' a')]),
    ('para', [('code', 'a ')]),
    ('para', [('text', 'x '), ('code', 'a ')]),
    ('para', [('code', '`x`')]),
    ('list', False, [[]]),
    ('list', False, [[], [('para', [('text', 'b')])]]),
    ('list', False, [[('para', [('text', 'a')])], []]),
    ('list', True, [[('para', [('text', 'a')])], [], [('para', [('text', 'c')])]]),
    ('doc', [('list', False, []), ('para', [('text', 'after')])]),
    ('doc', [('para', [('text', 'after')])]),
    ('doc', [('para', [('text', 'before')]), ('list', False, [])]),
    ('doc', [('para', [('text', 'before')])]),
    ('doc', [('para', [('text', 'a')]), ('table', []), ('para', [('text', 'b')])]),
    ('doc', [('para', [('text', 'a')]), ('para', [('text', 'b')])]),
    ('quote', [('para', [('text', 'first')]), ('para', [('text', 'second')])]),
    ('doc', [('heading', 1, [('text', 'Title')]), ('para', [('text', 'Text')])]),
    ('doc', [('quote', [('heading', 2, [('text', 'Quoted heading')])])]),
    ('doc', [('codeblock', 'python', 'code')]),
    ('doc', [('codeblock', '', 'code')]),
    ('doc', [('codeblock', 'python', 'print(1)')]),
    ('doc', [('codeblock', 'python', 'print(1)'), ('codeblock', 'python', 'print(2)')]),
    ('doc', [('codeblock', 'python', 'py'), ('codeblock', 'rust', 'rs')]),
    ('doc', [('heading', 1, [('text', 'Welcome')]), ('para', [('text', 'Hello, '), ('strong', [('text', 'world')]), ('text', '!')]), ('codeblock', 'vera', 'let x = 42')]),
    ('heading', 1, [('text', 'Welcome')]),
    ('para', [('text', 'Hello, '), ('strong', [('text', 'world')]), ('text', '!')]),
    ('codeblock', 'vera', 'let x = 42'),
    ('doc', [('heading', 1, [('text', 'Title '), ('emph', [('text', 'emph')]), ('text', ' '), ('strong', [('text', 'strong')]), ('text', ' '), ('code', 'code')]), ('para', [('text', 'Para '), ('link', [('text', 'link')], 'https://x.example/'), ('text', ' and '), ('image', 'alt', 'img.png'), ('text', ' tail')]), ('quote', [('para', [('text', 'quoted '), ('emph', [('text', 'deep')]), ('text', ' text')])]), ('list', False, [[('para', [('text', 'alpha')])], [('para', [('text', 'beta')])]]), ('list', True, [[('para', [('text', 'one')])], [('para', [('text', 'two')])]]), ('break',), ('table', [[[('text', 'h1')], [('text', 'h2')]], [[('emph', [('text', 'c1')])], [('text', 'c2')]]]), ('codeblock', 'py', 'code_here()')]),
    ('doc', [('para', [('text', '\ufeffhi')])]),
    ('doc', [('list', False, [[('para', [('text', 'first continued')])], [('para', [('text', 'second')])]]), ('list', True, [[('para', [('text', 'one also one')])], [('para', [('text', 'two')])]]), ('quote', [('heading', 2, [('text', 'Quoted')]), ('codeblock', 'py', 'x = 1')])]),
    ('list', False, [[('para', [('text', 'first continued')])], [('para', [('text', 'second')])]]),
    ('para', [('text', 'first continued')]),
    ('para', [('text', 'second')]),
    ('list', True, [[('para', [('text', 'one also one')])], [('para', [('text', 'two')])]]),
    ('para', [('text', 'one also one')]),
    ('para', [('text', 'two')]),
    ('quote', [('heading', 2, [('text', 'Quoted')]), ('codeblock', 'py', 'x = 1')]),
    ('heading', 2, [('text', 'Quoted')]),
    ('codeblock', 'py', 'x = 1'),
    ('doc', [('list', False, [[('para', [('text', 'first continued')])]])]),
    ('doc', [('quote', [('para', [('text', 'a b')])])]),
    ('doc', [('quote', [('heading', 2, [('text', 'Quoted')]), ('codeblock', 'py', 'x = 1')])]),
    ('doc', [('para', [('text', 'hello world')])]),
    ('doc', [('list', True, [[('para', [('text', 'one also one')])], [('para', [('text', 'two')])]])]),
    ('doc', [('quote', [('para', [('text', 'no space')])])]),
    ('doc', [('para', [('code', 'a`b')])]),
    ('doc', [('quote', [('list', False, [[('para', [('text', 'a b')])], [('para', [('text', 'c')])]])])]),
    ('doc', [('quote', [('codeblock', 'sh', 'one\ntwo')])]),
    ('doc', [('list', False, [[('para', [('text', 'item')]), ('codeblock', 'py', 'a = 1\nb = 2')]])]),
    ('doc', [('para', [('emph', [('text', 'em')]), ('text', ' and '), ('strong', [('text', 'strong')]), ('text', ' and '), ('code', 'code'), ('text', ' in one line')])]),
    ('doc', [('para', [('link', [('text', 'text')], 'http://example.com'), ('text', ' then '), ('image', 'alt', 'img.png')])]),
    ('doc', [('heading', 1, [('text', 'Title')]), ('para', [('text', 'Intro line continued here.')]), ('quote', [('para', [('text', 'note one note two')])]), ('list', False, [[('para', [('text', 'a b')])], [('para', [('text', 'c')])]]), ('codeblock', 'rs', 'fn one() {}\nfn two() {}'), ('break',)]),
    ('doc', [('para', [('code', 'code')])]),
    ('doc', [('para', [('code', '`x')])]),
    ('doc', [('para', [('code', 'x`')])]),
    ('doc', [('para', [('code', 'double')])]),
    ('doc', [('codeblock', 'a``b```', '')]),
    ('doc', [('para', [('code', '  ')])]),
    ('doc', [('para', [('code', '  x  ')])]),
    ('doc', [('para', [('code', ' ')])]),
    ('doc', [('para', [('code', ' `x` ')])]),
    ('doc', [('para', [('code', ' a')])]),
    ('doc', [('para', [('code', 'a ')])]),
    ('doc', [('para', [('code', '`x`')])]),
    ('doc', [('list', False, [[], [('para', [('text', 'b')])]])]),
    ('doc', [('list', True, [[('para', [('text', 'a')])], [], [('para', [('text', 'c')])]])]),
    ('doc', [('quote', [('codeblock', 'sh', 'one\ntwo\nthree')])]),
    ('doc', [('quote', [('doc', [('para', [('text', 'first')]), ('para', [('text', 'second')])])])]),
    ('doc', [('quote', [('para', [('text', 'first')]), ('para', [('text', 'second')])])]),
    ('doc', [('heading', 1, [('text', 'Title')])]),
    ('heading', 1, [('text', 'Title')]),
    ('codeblock', 'python', 'code'),
    ('doc', [('heading', 1, [('text', 'Just a heading')])]),
    ('doc', [('para', [('emph', [('text', 'emphasis')])])]),
    ('doc', [('para', [('strong', [('text', 'bold')])])]),
    ('doc', [('para', [('text', 'use '), ('code', 'code'), ('text', ' here')])]),
    ('doc', [('para', [('link', [('text', 'click')], 'https://example.com')])]),
    ('doc', [('para', [('image', 'alt', 'img.png')])]),
    ('doc', [('quote', [('para', [('text', 'quoted text')])])]),
    ('doc', [('list', False, [[('para', [('text', 'one')])], [('para', [('text', 'two')])]])]),
    ('doc', [('para', [('text', 'above')]), ('break',), ('para', [('text', 'below')])]),
]
