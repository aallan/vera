"""Class instrument: `html_parse` is the module's own (#1731, spec §9.7.4).

The class is every document on which `html_parse` could give a tree, or an
`Err` sentence, other than the one spec §9.7.4 decides, or a different one
on one runtime than on another, or a tree `html_to_string` stops on or
writes as something else.  The parser is Vera source in
`vera/library/html.vera`, so no runtime holds one of its own.

Every cell is a document, handed on standard input to the driver of
`tests/test_html_in_module_1731.py`, compiled once and run on the native
runtime, in Node (the browser runtime) and as a WASI 0.2 component.  The
driver prints the `Err` sentence, or the tree, what `html_to_string` and
`html_text` give it, and whether parsing what was written gives the tree
again: so **every document any cell accepts is a cell of the round trip**.
The outputs are compared byte for byte with each other and with
`tests/html_spec_oracle.py`, the spec's words in Python.  The cells:

* **tags**: names, the four value forms, whitespace, `/>`, the void names;
* **text elements**: each name whose content is text, in its forms, and the
  near misses of its end tag;
* **contexts**: the places a browser reads a text element's content, or an
  end tag in a string, by another rule (`noscript`, `svg`, `math`, `select`,
  `template`, `frameset`, a `/>`), and the near misses of each;
* **comments and the doctype**, and what stands before and after it;
* **references**: numeric at every boundary, each value the standard's
  table changes, and every one of the 2,125 names, in each place a
  reference is read or is not;
* **refusals**: every row of the `Err` table at five positions, its offset
  counted past characters of one, two and four bytes and inside open
  elements; and pairs of failures, of which the first is named;
* **the generator**: seeded random trees written with random lexical
  choices, whose tree is known without the oracle, and the same documents
  with one mutation, most of which no longer parse.

What a browser reads in the document itself is held apart from the oracle,
by the model of one in `tests/test_html_in_module_1731.py`: every tag,
comment and doctype it finds in a document any cell accepts is one the
grammar read there.

Nesting and length are bounded only by the heap: 20,000 open elements are
read on the three runtimes, and two cost gates hold the parser linear in
the bytes it allocates and the engine's fuel.
"""

from __future__ import annotations

import functools
import random
import re
from html.entities import html5
from pathlib import Path

import pytest

from tests import html_spec_oracle as oracle
from tests import pipeline
from tests.codegen_helpers import wat_fn_names
from tests.kept import kept
from tests.node_helpers import needs_node
from tests.test_html_in_module_1731 import (
    _FUEL_FACTOR, _KILLER_SOURCE, _TERMINATORS, DRIVER, _browser, _compiled, _fuel_of,
    _hosts, _lines, _read_otherwise, _stdin, _tokens, _wasi_proc, _work_of, _x, cm, doc, el, tx,
)

pytestmark = pytest.mark.matrix(decides=[
    "vera/library/html.vera",
    "vera/library/string.vera",
    "vera/builtins.py",
])


def _expected(document: str) -> str:
    tree = oracle.parse(document)
    if isinstance(tree, str):
        return "E" + _x(tree)
    return " ".join(["O", *_tokens(tree), _x(oracle.written(tree)), _x(oracle.text(tree)), "same"])


# ---------------------------------------------------------------------------
# The fixed cells
# ---------------------------------------------------------------------------

_WS = {"tab": "\t", "lf": "\n", "vt": "\x0b", "ff": "\x0c", "cr": "\r", "space": " "}

#: Characters a host's shorthand counts as whitespace, a letter or a digit
#: and the spec's ASCII classes do not.
_NOT_ASCII = {"nbsp": "\u00a0", "bom": "\ufeff", "e-acute": "é", "digit": "\u0663",
              "kelvin": "\u212a", "emoji": "😀", "nul": "\0"}


def _tags() -> dict[str, str]:
    cells = {
        "empty-document": "", "one-element": "<p></p>", "siblings": "<p>a</p><p>b</p>",
        "nested": "<ul><li>a</li><li>b<ul><li>c</li></ul></li></ul>",
        "name-upper": "<DIV></DIV>", "name-mixed": "<DiV></dIv>", "name-digits": "<h1></h1>",
        "name-dash": "<my-El-2></MY-el-2>", "name-ends-in-dash": "<a-></a->",
        "end-tag-space": "<p></p  >", "end-tag-newline": "<p></P\n>",
        "self-closed": "<div/>a", "self-closed-space": "<div />a", "self-closed-attr": '<div a="1"/>a',
        "self-closed-name-attr": "<div a/>b", "self-closed-in-parent": "<p><b/>x</p>",
        "attr-double": '<a href="x">t</a>', "attr-single": "<a href='x'>t</a>",
        "attr-unquoted": "<a href=x>t</a>", "attr-none": "<a href>t</a>",
        "attr-empty": "<a href=\"\" b=''>t</a>", "attr-order": '<a z="1" b="2" m="3" 1="4" 0="5"></a>',
        "attr-upper": '<a HREF="X" DaTa-X=Y></a>', "attr-odd-names": "<a @x=1 :y=2 -=3 é=4 \x01=5 {}=6></a>",
        "attr-quote-in-other": "<a x=\"'\" y='\"'></a>", "attr-gt-in-quotes": '<a x="a>b" y=\'</a>\'></a>',
        "attr-lt-in-quotes": '<a x="<b>"></a>', "attr-newline-in-quotes": '<a x="a\nb\tc"></a>',
        "attr-unquoted-slash": "<a href=/x/y/ b=c></a>", "attr-unquoted-slash-end": "<br x=1/>",
        "attr-unquoted-slash-space": "<div x=1 />a", "attr-unquoted-odd": "<a x=a&b;c?d#e></a>",
        "attr-unquoted-multibyte": "<a x=é😀></a>", "attr-none-then-equals-far": "<a x  =  y></a>",
        "attr-none-then-attr": "<a x y  z></a>", "attr-host-names": "<a __proto__=1 constructor=2></a>",
        "void-in-parent": "<p>a<br>b<img src=x>c</p>", "void-upper": "<BR><Img>",
        "same-name-nested": "<b><b></b></b>", "deep": "<a><b><c><d>x</d></c></b></a>",
    }
    for name in sorted(oracle.VOID):
        cells[f"void-{name}"] = f"<{name}>a"
        cells[f"void-{name}-slash"] = f"<{name}/>a"
        cells[f"void-{name}-attr"] = f"<{name.upper()} a=b >a"
    for ws, ch in _WS.items():
        cells[f"ws-{ws}-in-start-tag"] = f"<a{ch}{ch}x{ch}={ch}'1'{ch}y{ch}>t</a>"
        cells[f"ws-{ws}-unquoted-end"] = f"<a x=1{ch}y=2>t</a>"
        cells[f"ws-{ws}-before-slash"] = f"<a{ch}/>"
        cells[f"ws-{ws}-in-end-tag"] = f"<a></a{ch}>"
        cells[f"ws-{ws}-text"] = f"{ch}<a>{ch}</a>{ch}"
    for name, ch in _NOT_ASCII.items():
        cells[f"other-{name}-in-attr-name"] = f"<a x{ch}y=1></a>"
        cells[f"other-{name}-unquoted"] = f"<a x={ch}></a>"
        cells[f"other-{name}-after-lt"] = f"a<{ch}b"
        cells[f"other-{name}-after-name"] = f"<a{ch}>"
        cells[f"other-{name}-after-end-name"] = f"<a></a{ch}>"
        cells[f"other-{name}-text"] = f"{ch}<a>{ch}</a>"
    return cells


def _texts() -> dict[str, str]:
    cells = {}
    for name, ch in {"letter": "b", "upper": "Z", "slash": "/", "bang": "!", "query": "?", "digit": "1",
                     "space": " ", "lt": "<", "gt": ">", "quote": '"', "amp": "&", "dash": "-",
                     "equals": "=", "at-the-end": "", "multibyte": "é"}.items():
        cells[f"lt-{name}"] = f"a<{ch}"
        cells[f"lt-{name}-in-element"] = f"<p>a<{ch} c</p>"
        cells[f"amp-{name}"] = f"a&{ch}"
        cells[f"amp-{name}-in-element"] = f"<p>a&{ch} c</p>"
    cells["gt-alone"] = "a > b"
    cells["cr-lf"] = "a\r\nb\rc\n"
    cells["nul"] = "a\0b"
    cells["one-run"] = "<p>a < b &amp; c > d &#65; e</p>"
    cells["quotes"] = "a \"b\" 'c' `d`"
    return cells


_TEXT_NAMES = sorted(oracle.RAW | oracle.ESCAPABLE)


def _text_elements() -> dict[str, str]:
    cells = {}
    for name in _TEXT_NAMES:
        for form, body in {
                "empty": "", "text": "a b", "markup": "<b>x</b><!-- c --><br>", "lt": "a < b <", "amp": "a & b",
                "reference": "&amp;&lt;b&gt;&#65;&eacute;", "no-reference": "&bogus;&amp",
                "end-prefix": f"</{name}", "end-longer": f"</{name}x>", "end-space": f"</ {name}>",
                "end-lt-space": f"< /{name}>", "end-dash": f"</{name}->", "end-vt": f"</{name}\x0b>",
                "end-other": "</b></p></textareas>", "end-short": f"</{name[:-1]}>", "bare-ends": "</</>",
                "multibyte": "é😀", "comment-open": "<!-- a", "newline": "\na\r\n"}.items():
            cells[f"{name}-{form}"] = f"<p><{name}>{body}</{name}>z</p>"
        cells[f"{name}-self-closed"] = f"<{name}/>a<b></b>"
        cells[f"{name}-upper"] = f"<{name.upper()}><i></{name.capitalize()}>a"
        cells[f"{name}-attrs"] = f'<{name} a="&lt;" b>x</{name}>'
        cells[f"{name}-not-closed"] = f"é<{name}>a</b>"
        cells[f"{name}-first-end"] = f"<{name}>a</{name}>b</{name}>"
        for term, ch in _TERMINATORS.items():
            cells[f"{name}-end-{term}"] = f"<{name}>a</{name}{ch}>b"
        for around in ("noscript", "svg", "math", "div", "select", "template", "table"):
            cells[f"{name}-in-{around}"] = f"<{around}><{name}>a < b</{name}></{around}>"
            cells[f"{name}-in-{around}-markup"] = f"<{around}><g><{name}>a<b></{name}></g></{around}>"
            cells[f"{name}-in-{around}-end"] = f"é<{around}><{name}>a</{around} ></{name}></{around}>"
            cells[f"{name}-in-{around}-reference"] = f"<{around}><g><{name}>a &lt;</{name}></g></{around}>"
            cells[f"{name}-in-{around}-amps"] = f"<{around}><{name}>a & b &:c &\u00e9 &; && &</{name}></{around}>"
            cells[f"{name}-in-{around}-slash"] = f"<{around}><{name}/></{around}>"
        cells[f"{name}-after-svg"] = f"<svg></svg><{name}><b></{name}>"
        cells[f"{name}-after-noscript"] = f"<noscript></noscript><{name}></noscript></{name}>"
    for term, ch in _TERMINATORS.items():
        cells[f"script-hidden-{term}"] = f"é<script>a<!--b<script{ch}c</script>"
        cells[f"comment-in-noscript-{term}"] = f"é<noscript><p><!--a</noscript{ch}b--></p></noscript>"
    for form, body in {
            "hiding": "<!--\nx = 1;\n// -->", "hidden-upper": "<!-- <SCRIPT >", "ended": "<!--<script>-->",
            "at-once": "<!--><script>", "at-once-dash": "<!---><script>", "dashes": "<!--a--b<script>",
            "bang-end": "<!--a--!><script>", "second": "<!--a--><!--<script>", "twice": "<!--<!--<script>",
            "longer": "<!--<scripts>", "before": "<script><!--", "at-the-end": "<!--<script"}.items():
        cells[f"script-comment-{form}"] = f"<script>{body}</script>"
        cells[f"style-comment-{form}"] = f"<style>{body}</style>"
    cells["noscript-markup"] = '<noscript><img src="x"><b>y</b>&amp;</noscript>'
    cells["noscript-comment-other"] = "<noscript><!--</script></noscripts>--></noscript>"
    cells["noscript-in-noscript"] = "<noscript><noscript></noscript><!--x--></noscript>"
    cells |= _contexts()
    cells["svg-comment"] = "<svg><!--<b>--></svg>"
    cells["svg-in-svg"] = "<svg><svg></svg><style><b></style></svg>"
    cells["svg-both-rules"] = "<noscript><svg><style></noscript></style></svg></noscript>"
    for form in ("<plaintext>", "<PlainText>a", "<plaintext/>", "é<p><plaintext a=1>x</plaintext></p>",
                 "</plaintext>", "<plaintext", "<plaintexts></plaintexts>"):
        cells[f"plaintext-{len(cells)}"] = form
    return cells


def _contexts() -> dict[str, str]:
    """The places a browser reads a text element's content, or an end tag in
    a string, by another rule, and the near misses of each."""
    cells = {
        "select-after": "<select></select><style><b></style>", "select-longer": "<selects><style><b></style></selects>",
        "select-option": "<select><option><style><b></style></option></select>",
        "select-script": "<select><script><b>&lt;</script></select>",
        "select-textarea": "<select><textarea><b>&lt;</textarea></select>",
        "select-slash": "<select/><style></select><b></style>", "select-slash-space": "<select a=b />",
        "select-slash-value": "<select a=b/></select>",
        "template-slash": "<template/><col><style></template><b></style>", "template-in": "<template><p>a</p></template>",
        "col-in-template": "<template><col></template>", "col-first": "<template><col><style></template><b></style></template>",
        "col-after-text": "<template>a<!--b--><col></template>", "col-after-void": "<template><link><meta><col></template>",
        "col-after-element": "<template><p></p><col></template>",
        "col-in-basefont": "<template><basefont><bgsound><col></bgsound></basefont></template>",
        "col-in-div": "<template><div><col></div></template>",
        "col-in-colgroup": "<template><colgroup><col></colgroup><style></template></style></template>",
        "col-in-template-in-template": "<template><p><template><COL></template></p></template>",
        "col-after-template": "<template></template><col>", "col-in-table": "<table><col></table>",
        "col-alone": "<col>", "col-longer": "<template><cols></cols></template>",
        "frameset": "<frameset></frameset>", "frameset-style": "<frameset><style><frame></style></frameset>",
        "frameset-slash": "<frameset/>", "frameset-longer": "<framesets><style><b></style></framesets>",
        "frameset-end": "</frameset>", "frame": "<frame></frame>",
        "noscript-slash": '<noscript/><a b="</noscript><i>"></a>', "noscript-slash-upper": "<NoScript a />",
        "noscript-own-attribute": '<noscript a="</noscript>"></noscript>',
        "noscript-attribute": '<noscript><p a="</noscript><b>"></p></noscript>',
        "noscript-attribute-single": "<noscript><i><p b a='x</NOSCRIPT/'></p></i></noscript>",
        "noscript-attribute-void": '<noscript><img a="</noscript\n"></noscript>',
        "noscript-attribute-longer": '<noscript><p a="</noscripts></noscript"></p></noscript>',
        "noscript-attribute-escaped": '<noscript><p a="&lt;/noscript>"></p></noscript>',
        "noscript-attribute-after": '<noscript></noscript><p a="</noscript>"></p>',
        "noscript-title": "<noscript><title></noscript><b></title></noscript>",
        "noscript-title-escaped": "<noscript><title>&lt;/noscript></title></noscript>",
        # Two of one name are one part of the context, not another part.
        "svg-in-svg-script": "<svg><math><script><b></script></math></svg>",
        "noscript-in-noscript-style": "<noscript><noscript><style><b>&lt;</style></noscript></noscript>",
        "select-in-select-col": "<select><select><col></select><style>a</style></select>",
        "div-slash": '<div/><a b="</div><i>"></a>', "svg-slash": "<svg/><style><b>&lt;</style>",
        "svg-slash-value": "<svg a=b/><style><b></style></svg>",
    }
    # An HTML integration point is still inside the `svg` or the `math`.
    for around, point in (("svg", "foreignObject"), ("svg", "desc"), ("svg", "title-x"), ("math", "mi"),
                          ("math", "mtext"), ("math", 'annotation-xml encoding="text/html"'), ("svg", "p")):
        name = point.split(" ")[0]
        for form, body in {"markup": "<b>", "reference": "&lt;b", "text": "a < b & c"}.items():
            cells[f"point-{name}-{form}"] = f"<{around}><{point}><style>{body}</style></{name}></{around}>"
    return cells


def _comments_and_doctypes() -> dict[str, str]:
    cells = {f"comment-{n}": f"é<p><!--{body}--></p>" for n, body in {
        "text": " a ", "empty": "", "one-dash": "-", "two-dashes": "--", "dashes": "a--b", "dash-end": "a-",
        "dash-first": "-a", "open": "<!--", "open-short": "a<!-", "markup": "<b>&amp;</p>", "gt": "a>b",
        "dash-gt": "a->b", "bang": "a--!b", "gt-first": ">a", "dash-gt-first": "->a", "gt-only": ">",
        "dash-gt-only": "->", "bang-end": "a--!>b", "bang-first": "--!>", "bang-after-gt": ">--!>",
        "multibyte": "é😀", "newline": "\n"}.items()}
    cells |= {
        "comment-ended-first": "<!--a-->b--!>", "comment-two": "<!--a--><!--b-->",
        "comment-not-closed": "é<!--a", "comment-not-closed-dashes": "<!--a--", "comment-only-open": "<!--",
        "comment-shortest": "<!-->", "comment-shorter": "<!--->", "comment-early-not-closed": "<!--a--!>",
        "comment-bang-not-closed": "<!--a--!", "comment-one-dash": "<!-a-->",
        "comment-early-in-noscript": "<noscript><!--a</noscript>--!></noscript>",
    }
    html = "<html></html>"
    cells |= {f"doctype-{n}": d for n, d in {
        "plain": f"<!DOCTYPE html>{html}", "lower": f"<!doctype html>{html}", "mixed": f"<!DocType HTML>{html}",
        "newline": f"<!DOCTYPE html>\n{html}\n", "whitespace-before": f" \t\n<!DOCTYPE html>{html}",
        "whitespace-both": f"\n<!DOCTYPE html>\n{html}", "comment-before": f"<!--a--><!DOCTYPE html>{html}",
        "text-comment-text": f"\n<!--a-->\n<!DOCTYPE html>\n<!--b-->{html}",
        "comment-both": f"<!--a--><!DOCTYPE html><!--b-->{html}",
        "text-after": " <!DOCTYPE html> a", "alone": "<!DOCTYPE html>",
        "long": '<!DOCTYPE html PUBLIC "-//W3C//DTD XHTML 1.0//EN" "http://x/&amp;<b">',
        "empty": "<!DOCTYPE >", "whitespace-alone": "<!DOCTYPE \t\n>", "trailing-space": "<!DOCTYPE html >",
        "multibyte": "<!DOCTYPE é😀>", "tab": "<!DOCTYPE\thtml>", "vt": "<!DOCTYPE\x0bhtml>",
        "no-space": "<!DOCTYPE>", "no-space-name": "<!DOCTYPEhtml>", "short": "<!DOCTYP html>",
        "reference-before": "&#32;<!DOCTYPE html>", "nbsp-before": "\u00a0<!DOCTYPE html>",
        "reference-text-before": "&nbsp;<!DOCTYPE html>",
        "bom-before": "\ufeff<!DOCTYPE html>", "text-before": "a<!DOCTYPE html>",
        "text-far-before": "a<!--c--> <!DOCTYPE html>",
        "void-before": "<br><!DOCTYPE html>", "after-element": f"{html}<!DOCTYPE html>",
        "second": "<!DOCTYPE html><!DOCTYPE html>", "second-far": "<!DOCTYPE html>\n<!--a--><!DOCTYPE b>",
        "in-element": "<p><!DOCTYPE html></p>", "in-first-element": "<!--a--><p><!DOCTYPE html>",
        "not-closed": "é<!--a--><!DOCTYPE html", "not-closed-space": " <!DOCTYPE ",
        "not-closed-inside": "<p><!DOCTYPE html"}.items()}
    return cells


#: Every place a reference is read, and those where it is not.
_PLACES = {
    "text": "é{}b", "element": "<p>{}</p>", "double": '<a x="a{}b"></a>', "single": "<a x='{}'></a>",
    "unquoted": "<a x=a{}b></a>", "title": "<title>{}</title>", "textarea": "<textarea>a{}</textarea>",
    "script": "<script>{}</script>", "xmp": "<xmp>a{}b</xmp>", "comment": "<!--{}-->",
    "doctype": "<!DOCTYPE {}>",
}

_FORMS = {
    "decimal": "&#65;", "hex": "&#x41;", "hex-upper": "&#X6a;", "hex-digits": "&#x1F600;", "named": "&eacute;",
    "named-two": "&NotEqualTilde;", "unknown": "&bogus;", "no-semicolon": "&copy", "amp-no-semicolon": "&amp",
    "bare": "&", "empty-name": "&;", "amp-amp": "&&amp;", "twice": "&amp;amp;", "name-case": "&AMP;&Amp;",
    "escaped": "&lt;b&gt;&quot;&apos;&amp;",
}

_BAD_FORMS = {
    "bare": "&#", "semicolon": "&#;", "no-semicolon": "&#65", "letter": "&#a;", "hex-in-decimal": "&#6a;",
    "hex-bare": "&#x;", "hex-letter": "&#xg;", "hex-no-semicolon": "&#x41", "space": "&# 65;", "sign": "&#+65;",
    "other-digit": "&#\u0663;", "underscore": "&#6_5;",
}

#: Numeric values at each boundary of the rule.
_VALUES = [0, 1, 9, 0x7F, *range(0x80, 0xA0), 0xA0, 0x7FF, 0x800, 0xD7FF, 0xD800, 0xDBFF, 0xDC00, 0xDFFF,
           0xE000, 0xFFFD, 0xFFFE, 0xFFFF, 0x10000, 0x10FFFF, 0x110000, 0x7FFFFFFF, 0xFFFFFFFF, 2**63, 2**64 + 65]

_NAMES = sorted(k[:-1] for k in html5 if k.endswith(";"))
_NAMES_PER_CELL = 125


def _references() -> dict[str, str]:
    cells = {}
    for place, around in _PLACES.items():
        for form, ref in {**_FORMS, **{f"bad-{k}": v for k, v in _BAD_FORMS.items()}}.items():
            cells[f"reference-{form}-in-{place}"] = around.format(ref)
    for n in _VALUES:
        cells[f"value-{n:x}"] = f"&#{n};|&#x{n:x};|&#X{n:X};|&#000{n};|&#x0000{n:X};"
    cells["value-long"] = f"&#{'9' * 5000};|&#x{'F' * 5000};|&#{'0' * 5000}65;|&#x{'0' * 5000}41;"
    for i in range(0, len(_NAMES), _NAMES_PER_CELL):
        cells[f"names-{i:04d}"] = "|".join(f"&{n};" for n in _NAMES[i:i + _NAMES_PER_CELL])
    # Each table name less its last letter, more a letter and in the other
    # case: another name, or text.
    for i in range(0, len(_NAMES), 40 * 11):
        some = _NAMES[i:i + 40 * 11:11]
        cells[f"near-names-{i:04d}"] = "|".join(f"&{n[:-1]};&{n}x;&{n.swapcase()};&{n}" for n in some)
    for name, ref in {"first": f"&{_NAMES[0]};", "last": f"&{_NAMES[-1]};", "before-first": "&A;&0;",
                      "after-last": "&zzzzzzzz;", "long": f"&{'a' * 300};", "digits": "&frac12;&sup1;&there4;",
                      "legacy": "&copy;&copy2;&notit;&not;"}.items():
        cells[f"entity-{name}"] = ref
    return cells


#: Every row of spec §9.7.4's `Err` table: documents that fail by it, and
#: words of its sentence the oracle's must hold.
_ROWS = {
    "not-closed": (["<x>", "<x><y>", "<x><y></y>", "<title>a", "<style></b>", "<x></x><y a=1>t<br>"], "> at byte", "is not closed"),
    "void-end": (["</br>", "<p></br></p>", "</IMG >"], "</", "closes a void element, which has no end tag"),
    "nothing-open": (["</x>", "<x></x></x>", "<br></X>"], "</x>", "has no open element to close"),
    "mismatch": (["<x></y>", "<x><y></x></y>", "<x><br></xy>"], "</", "the open element"),
    "plaintext": (["<plaintext>", "<x><plaintext a=b/>"], "<plaintext>", "can never be closed"),
    "ignores": (["<frameset></frameset>", "<x><FRAMESET/>", "<template><col></template>",
                 "<template>a<x></x><link><COL a=b/>", "<template><basefont><col>"], "> at byte", "makes a browser ignore the elements after it"),
    "slash": (["<style/>", "<title a=b />", "<x><SCRIPT/></x>", "<noscript/>", "<select/>", "<template />", "<svg><style/></svg>"], "> at byte", 'is not closed by its "/>"'),
    "tag-not-closed": (["<x", "<x ", "<x y", "<x y=", "<x y='", '<x y="a>', "<x y=a", "<x /", "</x", "</x "], "the tag", "is not closed"),
    "unexpected": (["<x / y>", '<x y="1"z>', "<x y=>", "<x =1>", "<x y==1>", '<x y=a"b>', "<x y=a`>", "<o:p>",
                    "<x<y>", "<x y=1<", "</x y>", "</x/>", "<x//>", "<xé>", "</x\x01>", "<x '>",
                    "<x\x0b>", "<x\x0by=1>", "<x y\x0b>", "<x y=1\x0bz>", "<x y=\x0b'1'>", "<x y\x0b=1>", "</x\x0b>"], "unexpected", "in a tag"),
    "twice": (["<x y y>", '<x y=1 z Y="2">', "<x éa éa=1>", "<x y z=1 y"], "the attribute", "appears twice in the tag"),
    "no-end-name": (["</", "</>", "</ x>", "</1>", "</é>"], '"</"', "does not begin an end tag"),
    "bang": (["<!", "<!x>", "<![CDATA[x]]>", "<!DOCTYPE>", "<!-x-->", "<!>"], '"<!"', "begins neither a comment nor a doctype"),
    "query": (["<?", "<?xml version='1.0'?>", "<?>"], '"<?"', "begins a processing instruction"),
    "doctype-place": (["<x><!DOCTYPE x></x>", "<br><!doctype x>", "a<!DOCTYPE x>", "<!DOCTYPE x><!DOCTYPE x>", "<x></x> <!DOCTYPE x"], "the doctype", "is not at the start of the document"),
    "doctype-open": (["<!DOCTYPE ", " <!--a--><!doctype x"], "the doctype", "is not closed"),
    "comment-early": (["<!-->", "<!--->-->", "<!--a--!>-->", "<!--a--!>"], '"', "ends a comment early"),
    "comment-open": (["<!--", "<!--a--", "<!--a-- >", "<!--a--!"], "the comment", "is not closed"),
    "script-hidden": (["<script><!--<script></script>", "<script>é<!-- <SCRIPT x</script>"], '"<script"', "which hides the script's end tag"),
    "noscript-end": (["<noscript><!--é</noscript>--></noscript>", "<NOSCRIPT><xmp></NoScript/></xmp></NOSCRIPT>",
                      '<noscript><x a="é</noscript>"></x></noscript>', "<noscript><title></noscript ></title></noscript>"], '"</noscript"', "ends the open <noscript> early"),
    "foreign-markup": (["<svg><style>é<b></style></svg>", "<math><x><XMP></b></xmp></x></math>", "<svg><title>é<b></title></svg>",
                        "<select><noframes>é<!</noframes></select>", "<select><title></x></title></select>"], '"<"', "inside <svg>, <math> or <select>"),
    "foreign-reference": (["<svg><style>é&lt;</style></svg>", "<math><x><script>a&&b</script></x></math>", "<select><XMP>&#</XMP></select>",
                           "<svg><iframe>é&0</iframe></svg>"], '"&"', "may begin a reference in the text of <"),
    "numeric": (["&#", "&#;", "&#x", "a&#xg;", "<x y=&#>", "<x y='&#1'>", "<title>&#65</title>"], '"&#"', 'does not begin a numeric reference ending in ";"'),
}

#: Where the refused document stands: at the start, after characters of
#: one, two and four bytes, and inside three open elements.
_POSITIONS = {"start": "", "ascii": "abc", "two-byte": "é", "four-byte": "<b>\n</b>😀", "deep": "<i><b>é<u>"}


def _refusals() -> dict[str, str]:
    cells = {}
    for row, (documents, _, _) in _ROWS.items():
        for i, document in enumerate(documents):
            for position, before in _POSITIONS.items():
                # Before a doctype, text and elements are another row's; in
                # an open element, "no open element" is the mismatch row's.
                if position != "start" and (row == "doctype-open" or row == "nothing-open" and position == "deep"):
                    continue
                cells[f"refusal-{row}-{i}-{position}"] = before + document
    return cells


#: Two failures in one document: the first, reading left to right, is named.
_PAIRS = {
    "reference-then-open-quote": '<a x="&#;', "reference-then-open-title": "<title>&#x;",
    "open-title-then-end": "<title>a</b>", "twice-then-value": "<a x x=>", "twice-then-open": "<a x x",
    "tag-then-void": "</br", "tag-then-mismatch": "<a></b", "unexpected-then-mismatch": "<a></b c>",
    "comment-early-then-open": "<!-->", "comment-hidden-then-open": "<noscript><!--</noscript>",
    "script-hidden-then-noscript": "<noscript><script></noscript><!--<script></script></noscript>",
    "script-hidden-then-foreign": "<svg><script><b><!--<script></script></svg>",
    "noscript-then-foreign": "<svg><noscript><style><b></noscript></style></noscript></svg>",
    "plaintext-attr": "<plaintext x x>", "plaintext-reference": "<plaintext x=&#>",
    "mismatch-then-open": "<a><b></a>", "open-innermost": "<a><b><c></c>", "doctype-place-then-open": "a<!DOCTYPE",
    "doctype-place-then-end": "a<!DOCTYPE x", "raw-open-then-hidden": "<script><!--<script>",
    "raw-open-in-svg": "<svg><style><b>", "title-open-in-svg": "<svg><title><b>",
    "title-markup-then-reference": "<svg><title><b>&#;</title></svg>",
    "reference-then-markup": "<svg><style>&lt;<b></style></svg>",
    "reference-then-noscript": "<svg><noscript><style>&lt;</noscript></style></noscript></svg>",
    "noscript-value-then-twice": '<noscript><p a="</noscript>" a>', "slash-then-noscript-value": '<noscript><style a="</noscript>"/>',
    "ignores-then-slash": "<template><frameset/>", "ignores-then-noscript-value": '<noscript><frameset a="</noscript>">',
    "plaintext-slash": "<noscript><plaintext a='</noscript>'/>", "text-then-bang": "&#<!x", "bad-value-then-twice": "<a x=&# x>",
}


@functools.cache
def _cells() -> dict[str, str]:
    groups = (_tags(), _texts(), _text_elements(), _comments_and_doctypes(), _references(), _refusals(),
              {f"pair-{k}": v for k, v in _PAIRS.items()}, {k: d for k, (d, _) in _generated().items()},
              _mutated())
    cells: dict[str, str] = {}
    for group in groups:
        assert not cells.keys() & group.keys()
        cells |= group
    return cells


@pytest.mark.parametrize("row", sorted(_ROWS))
def test_every_refusal_document_fails_by_its_row(row: str) -> None:
    """Each document of a row is refused by the row's sentence, alone and at
    each position, so no cell of a row tests another."""
    documents, subject, words = _ROWS[row]
    cells = {n: d for n, d in _refusals().items() if n.startswith(f"refusal-{row}-")}
    assert len(cells) >= len(documents)
    for name, document in cells.items():
        got = oracle.parse(document)
        assert isinstance(got, str) and words in got and subject in got, (name, document, got)


# ---------------------------------------------------------------------------
# The generator: a tree written with random lexical choices
# ---------------------------------------------------------------------------

_GEN_NAMES = ("div", "p", "span", "a", "ul", "br", "img", "hr", "script", "style", "textarea", "title", "xmp",
              "iframe", "noembed", "noframes", "noscript", "svg", "math", "x-y", "h1", "select", "template", "template", "col", "colgroup")
_GEN_ATTRS = ("class", "id", "href", "data-x", "1", "é", "@on", "x:y")
_ALPHABET = ("a", "b", "q", "&", "<", ">", '"', "'", " ", "\t", "\n", "\x0b", "\x0c", "\r", "é", "😀", "--",
             "/", "!", "?", "=", "`", ";", "#", "amp;", "\0", "\x80", "</b>", "<!--", "-->", "<script>",
             "</noscript>", "\u00a0", "&lt", "</select>", "</template>")


def _string(rng: random.Random, n: int = 6) -> str:
    return "".join(rng.choice(_ALPHABET) for _ in range(rng.randint(0, n)))


def _tree(rng: random.Random, depth: int, inside: oracle.Path) -> oracle.Node | None:
    """A random node `html_parse` could return, or None: the draw is dropped
    when the oracle's writing rule refuses it."""
    roll = rng.random()
    if depth == 0 or roll < 0.3:
        node = tx(_string(rng) or "a") if rng.random() < 0.75 else cm(_string(rng))
    else:
        name = rng.choice(_GEN_NAMES)
        attrs = [(k, _string(rng)) for k in rng.sample(_GEN_ATTRS, rng.randint(0, 3))]
        if name in oracle.VOID:
            node = el(name, attrs)
        elif oracle.is_text_element(name):
            body = _string(rng)
            node = el(name, attrs, *([tx(body)] if body else []))
        else:
            return el(name, attrs, *_nodes(rng, depth - 1, (*inside, name), 4))
    return node if oracle.writable(node, inside, False) else None


def _nodes(rng: random.Random, depth: int, inside: oracle.Path, width: int) -> list[oracle.Node]:
    out: list[oracle.Node] = []
    for _ in range(rng.randint(0, width)):
        node = _tree(rng, depth, inside)
        if node is None or node[0] == "text" and out and out[-1][0] == "text":
            continue
        out.append(node)
    return out


def _characters(rng: random.Random, s: str, must: str) -> str:
    """The string with each character of `must`, every `&`, and some others,
    written as a reference."""
    named = {"&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&apos;", "é": "&eacute;",
             "\u00a0": "&nbsp;", "\t": "&Tab;"}
    out = []
    for ch in s:
        n = ord(ch)
        # The values a numeric reference cannot spell.
        numeric = n != 0 and not 0x80 <= n <= 0x9F
        if ch not in must and ch != "&" and rng.random() < 0.85 or ch not in named and not numeric:
            out.append(ch)
        elif ch in named and (not numeric or rng.random() < 0.5):
            out.append(named[ch])
        else:
            out.append(rng.choice((f"&#{n};", f"&#x{n:x};", f"&#X{n:X};", f"&#00{n};")))
    return "".join(out)


#: The elements a browser leaves open at a "/>" and reads what follows by
#: another rule in.
_NOT_BY_SLASH = oracle.RAW | oracle.ESCAPABLE | {"noscript", "select", "template"}


def _written(rng: random.Random, node: oracle.Node, scripts_end: bool = False) -> str:
    """The node, with `scripts_end` inside a `noscript`."""
    def case(s: str) -> str:
        return "".join(c.upper() if c.isascii() and rng.random() < 0.2 else c for c in s)

    def space(least: int = 0) -> str:
        # U+000B is no space in a tag.
        return "".join(rng.choice("\t\n\x0c\r ") for _ in range(max(least, rng.choice((0, 0, 0, 1, 2)))))

    if node[0] == "text":
        return _characters(rng, node[1], "<")
    if node[0] == "comment":
        return f"<!--{node[1]}-->"
    _, name, attrs, children = node
    out = ["<", case(name)]
    for k, v in attrs:
        out += [space(1), case(k)]
        forms = ["double", "single"]
        if v and not set(v) & set("\t\n\x0b\x0c\r \"'=<>`"):
            forms.append("unquoted")
        if not v:
            forms.append("none")
        form = rng.choice(forms)
        if form == "none":
            continue
        out += [space(), "=", space()]
        if form == "unquoted":
            # Followed by whitespace, so a "/" that ends the tag is not the
            # value's.
            out += [_characters(rng, v, "\"'"), space(1)]
        else:
            quote = '"' if form == "double" else "'"
            out += [quote, _characters(rng, v, quote + "<" * scripts_end), quote]
    void = name in oracle.VOID
    if (void or not children) and name not in _NOT_BY_SLASH and rng.random() < 0.3:
        return "".join([*out, space(1), "/>"])
    out += [space(), ">"]
    if void:
        return "".join(out)
    if name in oracle.RAW:
        out += [c[1] for c in children]
    else:
        out += [_written(rng, c, scripts_end or name == "noscript") for c in children]
    return "".join([*out, "</", case(name), space(), ">"])


_SEEDS = (1731, 2047, 97040)
_PER_SEED = 400


@functools.cache
def _generated() -> dict[str, tuple[str, oracle.Node]]:
    cells = {}
    for seed in _SEEDS:
        rng = random.Random(seed)
        for i in range(_PER_SEED):
            nodes = _nodes(rng, 4, (), 5)
            doctype = None
            before: list[oracle.Node] = []
            if rng.random() < 0.3:
                doctype = _string(rng).replace(">", "").lstrip("\t\n\x0b\x0c\r ")
                if rng.random() < 0.5:
                    before = [cm(" x ")]
            out = "".join(_written(rng, n) for n in before)
            if doctype is not None:
                out += f"<!{rng.choice(('DOCTYPE', 'doctype', 'DocType'))} {doctype}>"
            cells[f"gen-{seed}-{i:04d}"] = (out + "".join(_written(rng, n) for n in nodes),
                                            doc(doctype, *before, *nodes))
    return cells


@functools.cache
def _mutated() -> dict[str, str]:
    """Each generated document with one change: characters dropped, doubled
    or exchanged, or a piece of markup put in."""
    cells = {}
    pieces = ("<", ">", "&", "&#", '"', "'", "/", "=", "</p>", "<!", "<?", "<![CDATA[", "<!DOCTYPE x>", "-->",
              "--!>", "<plaintext>", "é", "\0", " ", "&#1114112;", "<!--", "</", "<br", "</br>",
              "<style/>", "<frameset>", "<title></noscript></title>", "&lt;", "</x>", "<script><!--<script></script>")
    rng = random.Random(20)
    for name, (document, _) in _generated().items():
        if not document:
            continue
        at = rng.randrange(len(document))
        n = rng.choice((1, 1, 1, 3))
        roll = rng.randrange(4)
        # At a character of the syntax, where a change tells most.
        marks = [m.start() for m in re.finditer("[<>&;\"'=/]", document)]
        if marks and rng.random() < 0.7:
            at = rng.choice(marks)
        if roll == 0:
            changed = document[:at] + document[at + n:]
        elif roll == 1:
            changed = document[:at] + document[at:at + n] * 2 + document[at + n:]
        else:
            changed = document[:at] + rng.choice(pieces) + document[at:]
        cells["mutated-" + name] = changed
    return cells


def test_the_oracle_reads_every_generated_document_as_its_tree() -> None:
    """A witness of the oracle that shares nothing with it: the document was
    written from the tree."""
    for name, (document, tree) in _generated().items():
        assert oracle.parse(document) == tree, (name, document)


def test_the_mutations_reach_most_rows() -> None:
    refused = {row for row, (_, subject, words) in _ROWS.items() for d in _mutated().values()
               if isinstance(got := oracle.parse(d), str) and words in got and subject in got}
    assert len(refused) >= len(_ROWS) - 4, sorted(set(_ROWS) - refused)


def test_every_document_the_oracle_reads_is_one_the_rule_writes() -> None:
    """Spec §9.7.4, "The round trip", over every cell, by the oracle: for
    every document accepted, the tree satisfies `html_to_string`'s
    `requires`, and parsing what is written gives the tree."""
    accepted = 0
    for name, document in _cells().items():
        tree = oracle.parse(document)
        if isinstance(tree, str):
            continue
        accepted += 1
        assert oracle.writable(tree), (name, document)
        assert oracle.parse(oracle.written(tree)) == tree, (name, document)
    assert accepted > 1500


def test_repro_a_browser_reads_no_other_markup_in_a_document_accepted() -> None:
    """Over every cell: each tag, comment and doctype a browser reads in a
    document `html_parse` accepts, by any of the model's eight browsers, is
    one the grammar read there.  So no attribute value, text or comment of
    the tree is markup to a browser given the document itself."""
    accepted = 0
    for name, document in _cells().items():
        if isinstance(oracle.parse(document), str):
            continue
        accepted += 1
        assert _read_otherwise(document, oracle.markup_of(document)) == [], (name, document)
    assert accepted > 1500


# ---------------------------------------------------------------------------
# The three runtimes, each run once over every cell
# ---------------------------------------------------------------------------

def _line(document: str) -> str:
    return "p " + _x(document)


@kept
def _outputs(tmp: str) -> dict[str, dict[str, str]]:
    cells = _cells()
    names = sorted(cells)
    lines = [_line(cells[n]) for n in names]
    hosts = _hosts(DRIVER, "html_driver.vera", _stdin(lines), len(lines), Path(tmp))
    return {name: {host: out[i] for host, out in hosts.items()} for i, name in enumerate(names)}


@pytest.fixture(scope="module")
def outputs(tmp_path_factory: pytest.TempPathFactory) -> dict[str, dict[str, str]]:
    return _outputs(str(tmp_path_factory.mktemp("html_parse_in_module")))


@pytest.mark.parametrize("cell", sorted(_cells()))
def test_cell(cell: str, outputs: dict[str, dict[str, str]]) -> None:
    """The runtimes agree byte for byte, and with the spec; and the tree of
    an accepted document is written, and read back the same."""
    got = outputs[cell]
    expected = _expected(_cells()[cell])
    assert set(got.values()) == {expected}, (cell, _cells()[cell], got, expected)


@needs_node
def test_the_browser_leg_ran(outputs: dict[str, dict[str, str]]) -> None:
    """Every cell has the browser's output beside the other two."""
    assert all(set(got) == {"native", "browser", "wasi"} for got in outputs.values())


# ---------------------------------------------------------------------------
# The module holds the parser, and declares no import for it
# ---------------------------------------------------------------------------

def test_repro_the_parser_declares_no_host_import() -> None:
    wat = _compiled(DRIVER, "html_driver.vera").wat
    assert '(import "vera" "html' not in wat
    assert "html_parse" in wat_fn_names(wat)


def test_repro_the_wasi_target_takes_the_parser() -> None:
    """`--target wasi-p2` refused a program calling `html_parse`."""
    from vera.codegen.wasi import emit_wasi_component
    emit_wasi_component(_compiled(DRIVER, "html_driver.vera"))


# ---------------------------------------------------------------------------
# The mutant killers, each written from the spec's words in this file, not
# read from the oracle
# ---------------------------------------------------------------------------

def _one(document: str) -> str:
    """The driver's line for the document on the native runtime: an `Err`'s
    sentence, or the tree's tokens."""
    import base64
    ran = pipeline.run(_compiled(DRIVER.split("private fn each")[0] + _KILLER_SOURCE, "html_one.vera"),
                       stdin=_line(document) + "\n", budget_s=300).execution
    line = ran.stdout.strip("\n")
    if line[0] == "E":
        return base64.b64decode(line[2:]).decode("utf-8")
    assert line.endswith(" same"), line
    return line


def _reads(document: str, tree: oracle.Node) -> None:
    assert _one(document).split(" ")[1:-3] == _tokens(tree), document


def test_repro_siblings_are_siblings() -> None:
    """Each element was nested inside the one before it on the native host,
    and a document needed one root element."""
    _reads("<li>a</li><li>b</li>", doc(None, el("li", None, tx("a")), el("li", None, tx("b"))))


def test_repro_the_doctype_is_the_documents() -> None:
    _reads("\n<!DOCTYPE html>\n<p></p>", doc("html", tx("\n\n"), el("p")))
    _reads("<!--a--><!doctype  x y >", doc("x y ", cm("a")))
    assert _one("<p></p><!DOCTYPE html>") == (
        "html_parse: the doctype at byte 7 is not at the start of the document")


def test_repro_text_is_one_run() -> None:
    """Text between two tags is one node, its references read."""
    _reads("<p>a < b &amp; c&#33;</p>", doc(None, el("p", None, tx("a < b & c!"))))


def test_repro_a_reference_needs_its_semicolon() -> None:
    _reads("&copy;&copy &amp &bogus;", doc(None, tx("\u00a9&copy &amp &bogus;")))


def test_repro_numeric_references() -> None:
    _reads("&#x80;&#xD7FF;&#xD800;&#xDFFF;&#xE000;&#x10FFFF;&#x110000;&#0;&#x81;&#x9F;",
           doc(None, tx("\u20ac\ud7ff\ufffd\ufffd\ue000\U0010ffff\ufffd\ufffd\x81\u0178")))


def test_repro_every_raw_text_name_reads_no_reference() -> None:
    for name in ("script", "style", "xmp", "iframe", "noembed", "noframes"):
        _reads(f"<{name}>&amp;<b></{name} >", doc(None, el(name, None, tx("&amp;<b>"))))
    for name in ("textarea", "title"):
        _reads(f"<{name}>&amp;<b></{name}>", doc(None, el(name, None, tx("&<b>"))))
    _reads("<noscript>&amp;<b></b></noscript>", doc(None, el("noscript", None, tx("&"), el("b"))))


#: One document for each row of the `Err` table, with the sentence the table
#: gives it.
_SENTENCES = {
    "not-closed": ("é<p><b>a", "<b> at byte 5 is not closed"),
    "void-end": ("</br>", "</br> at byte 0 closes a void element, which has no end tag"),
    "nothing-open": ("<p></p></p>", "</p> at byte 7 has no open element to close"),
    "mismatch": ("<p><b></P>", "</p> at byte 6 does not close <b>, the open element"),
    "plaintext": ("<p><PLAINTEXT>", "<plaintext> at byte 3 can never be closed"),
    "ignores-frameset": ("é<Frameset>", "<frameset> at byte 2 makes a browser ignore the elements after it"),
    "ignores-col": ("<template><p></p><link><col>", "<col> at byte 23 makes a browser ignore the elements after it"),
    "slash": ("<p><style/>", '<style> at byte 3 is not closed by its "/>"'),
    "slash-template": ("<template />", '<template> at byte 0 is not closed by its "/>"'),
    "tag-not-closed": ("é<p a", "the tag at byte 2 is not closed"),
    "unexpected": ("<a / b>", 'unexpected "/" at byte 3 in a tag'),
    "unexpected-code-point": ("<aé>", 'unexpected "\\u{E9}" at byte 2 in a tag'),
    "unexpected-vertical-tab": ("<style\x0b><b></style>", 'unexpected "\\u{B}" at byte 6 in a tag'),
    "unexpected-vertical-tab-value": ("<p a=1\x0bb='>'>", 'unexpected "\\u{B}" at byte 6 in a tag'),
    "unexpected-four-bytes": ("<a😀>", 'unexpected "\\u{1F600}" at byte 2 in a tag'),
    "unexpected-control": ("</a\x01>", 'unexpected "\\u{1}" at byte 3 in a tag'),
    "no-end-name": ("a</>", '"</" at byte 1 does not begin an end tag'),
    "bang": ("<![CDATA[x]]>", '"<!" at byte 0 begins neither a comment nor a doctype'),
    "query": ("<?xml?>", '"<?" at byte 0 begins a processing instruction, which HTML does not have'),
    "doctype-place": ("a<!DOCTYPE html>", "the doctype at byte 1 is not at the start of the document"),
    "doctype-open": (" <!DOCTYPE html", "the doctype at byte 1 is not closed"),
    "comment-gt": ("<!-->", '">" at byte 4 ends a comment early'),
    "comment-dash-gt": ("<!--->-->", '"->" at byte 4 ends a comment early'),
    "comment-bang": ("<!--a--!>-->", '"--!>" at byte 5 ends a comment early'),
    "comment-open": ("é<!--a", "the comment at byte 2 is not closed"),
    "script-hidden": ("<script><!--<script></script>",
                      '"<script" at byte 12 follows "<!--" in a script, which hides the script\'s end tag'),
    "noscript-end": ("<noscript><!--</noscript>--></noscript>",
                     '"</noscript" at byte 14 ends the open <noscript> early'),
    "noscript-end-attribute": ('<noscript><p a="</noscript>"></p></noscript>',
                               '"</noscript" at byte 16 ends the open <noscript> early'),
    "noscript-end-title": ("<noscript><title>é</noscript></title></noscript>",
                           '"</noscript" at byte 19 ends the open <noscript> early'),
    "foreign-markup": ("<svg><style>a<b></style></svg>",
                       '"<" at byte 13 begins markup in the text of <style> inside <svg>, <math> or <select>'),
    "foreign-markup-title": ("<svg><title>&amp;<b></title></svg>",
                             '"<" at byte 17 begins markup in the text of <title> inside <svg>, <math> or <select>'),
    "select-markup": ("<select><xmp></select>", "<xmp> at byte 8 is not closed"),
    "select-markup-closed": ("<select><xmp></select><img src=x></xmp></select>",
                             '"<" at byte 13 begins markup in the text of <xmp> inside <svg>, <math> or <select>'),
    "foreign-reference": ("<svg><style>é&lt;b</style></svg>",
                          '"&" at byte 14 may begin a reference in the text of <style> inside <svg>, <math> or <select>'),
    "numeric": ("é&#65", '"&#" at byte 2 does not begin a numeric reference ending in ";"'),
}


@pytest.mark.parametrize("name", sorted(_SENTENCES))
def test_repro_each_sentence(name: str) -> None:
    document, sentence = _SENTENCES[name]
    assert _one(document) == "html_parse: " + sentence


def test_repro_an_attribute_twice() -> None:
    assert _one("é<a x=1 X=2>") == "html_parse: the attribute x appears twice in the tag at byte 2"


# ---------------------------------------------------------------------------
# Depth and length: 20,000 levels on the three runtimes
# ---------------------------------------------------------------------------

_DEPTH = 20_000

#: Reads a shape and its size, builds the document as a string, and prints
#: the length of what `html_to_string` writes for its tree.
_PARSE_SHAPES = """
public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  let @Array<String> = string_split(result_unwrap_or(IO.read_line(()), ""), " ");
  let @Nat = match parse_nat(if array_length(@Array<String>.0) > 1 then { @Array<String>.0[1] } else { "0" }) {
    Ok(@Nat) -> @Nat.0,
    Err(@String) -> 0
  };
  let @String = if array_length(@Array<String>.0) > 0 then { @Array<String>.0[0] } else { "" };
  let @String = if @String.0 == "nest" then {
    string_concat(string_repeat("<div>", @Nat.0), string_concat("x", string_repeat("</div>", @Nat.0)))
  } else {
    if @String.0 == "flat" then {
      string_repeat("<p class=\\"x y\\">some &amp; text<br><!--c--></p>", @Nat.0)
    } else {
      if @String.0 == "text" then {
        string_repeat("a &amp; b < c ", @Nat.0)
      } else {
        if @String.0 == "attrs" then {
          string_repeat("<a b='c &lt; d'></a>", @Nat.0)
        } else {
          if @String.0 == "raw" then {
            string_concat("<script>", string_concat(string_repeat("a </scrip> <!-- b --> ", @Nat.0), "</script>"))
          } else {
            string_concat("<!--", string_concat(string_repeat("a -- b ", @Nat.0), "-->"))
          }
        }
      }
    }
  };
  match html_parse(@String.0) {
    Ok(@HtmlNode) -> IO.print(nat_to_string(string_length(html_to_string(@HtmlNode.0)))),
    Err(@String) -> IO.print(@String.0)
  }
}
"""


def _shape_document(shape: str, n: int) -> str:
    return {"nest": "<div>" * n + "x" + "</div>" * n,
            "flat": '<p class="x y">some &amp; text<br><!--c--></p>' * n,
            "text": "a &amp; b < c " * n, "attrs": "<a b='c &lt; d'></a>" * n,
            "raw": "<script>" + "a </scrip> <!-- b --> " * n + "</script>",
            "comment": "<!--" + "a -- b " * n + "-->"}[shape]


_SHAPES = ("nest", "flat", "text", "attrs", "raw", "comment")


def _shape_expected(shape: str, n: int) -> str:
    """The length of what is written: the document's own, but for the `<`
    a text writes as `&lt;` and the quotes of `attrs`, which are as long."""
    return str(len(_shape_document(shape, n)) + (3 * n if shape == "text" else 0))


@pytest.mark.parametrize("shape", _SHAPES)
def test_the_shape_lengths_agree_with_the_oracle(shape: str) -> None:
    for n in (0, 1, 7):
        tree = oracle.parse(_shape_document(shape, n))
        assert not isinstance(tree, str)
        assert str(len(oracle.written(tree))) == _shape_expected(shape, n)


def test_repro_depth_20000_native() -> None:
    ran = pipeline.run(_compiled(_PARSE_SHAPES, "html_parse_shapes.vera"), stdin=f"nest {_DEPTH}\n",
                       budget_s=600).execution
    assert ran.stdout == _shape_expected("nest", _DEPTH)


def test_repro_depth_20000_wasi(tmp_path: Path) -> None:
    proc = _wasi_proc(_PARSE_SHAPES, "html_parse_shapes.vera", f"nest {_DEPTH}\n", tmp_path)
    assert proc.returncode == 0, proc.stderr[-2000:].decode("utf-8", "replace")
    assert pipeline.written_text(proc.stdout).rstrip("\n") == _shape_expected("nest", _DEPTH)


@needs_node
def test_repro_depth_20000_node(tmp_path: Path) -> None:
    got = _browser(_PARSE_SHAPES, "html_parse_shapes.vera", f"nest {_DEPTH}\n", 1, tmp_path)
    assert got == [_shape_expected("nest", _DEPTH)]


# ---------------------------------------------------------------------------
# The cost gates
# ---------------------------------------------------------------------------

_COST_SMALL = 50
_COST_FACTOR = 8


def _parse_work(shape: str, n: int) -> dict[str, int]:
    return _work_of(_PARSE_SHAPES, "html_parse_shapes_cost.vera", f"{shape} {n}\n", _shape_expected(shape, n))


@pytest.mark.parametrize("counter", ["alloc_bytes", "copied_bytes"])
@pytest.mark.parametrize("shape", _SHAPES)
def test_costs_grow_linearly(shape: str, counter: str) -> None:
    """Eight times the document costs at most sixteen times the bytes, the
    building and the writing included: no token copies what was read before
    it."""
    small, large = _parse_work(shape, _COST_SMALL), _parse_work(shape, _COST_SMALL * _COST_FACTOR)
    assert large[counter] / max(small[counter], 1) <= 16, (shape, counter, small, large)


@pytest.mark.parametrize("shape", _SHAPES)
def test_repro_no_shape_grows_faster_than_its_length(shape: str) -> None:
    """At four times the length the parser runs at most `_FUEL_FACTOR` times
    four times the instructions: a scan that starts again at every token
    allocates nothing more, and only its time grows."""
    small, large = (_fuel_of(_PARSE_SHAPES, "html_parse_shapes.vera", f"{shape} {n}\n",
                             _shape_expected(shape, n)) for n in (1000, 4000))
    assert large <= _FUEL_FACTOR * 4 * small, (shape, small, large)


# ---------------------------------------------------------------------------
# Eager collection
# ---------------------------------------------------------------------------

def test_eager_collection_sample(monkeypatch: pytest.MonkeyPatch) -> None:
    """A sample of cells with a collection on every allocation."""
    monkeypatch.setenv("VERA_EAGER_GC", "1")
    compiled = pipeline.compile(DRIVER, file="html_driver_eager.vera")
    assert compiled.ok, compiled
    cells = _cells()
    names = [n for n in sorted(cells) if not n.startswith(("names-", "value-long"))][::29]
    ran = pipeline.run(compiled, stdin=_stdin([_line(cells[n]) for n in names]), budget_s=900)
    got = _lines(ran.execution.stdout, len(names))
    assert got == [_expected(cells[n]) for n in names]
