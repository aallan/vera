"""The standard library compiled into the module (part of #1731).

The library is Vera source in the package (``vera/library/*.vera``), and a
compiled module holds a library function exactly when the program reaches
it (spec section 9.1.2): the one set the typed program computes
(``TypedProgram.library``).  The library's own bodies verify once, here,
against their own contracts, and a failure inside a library body is told
against the program's call, never a line of the library's source (spec
sections 0.5.1 and 11.8.5).

The class instrument crosses every library function with every way a
program can reach it (called directly, only through another library
function, inside a function value, only in a contract, only from a generic
instance) and both hosts, and asserts that the module's functions, read
from the binary's name section, are the reachable set this file computes
from the library's own call graph, and that the program prints what the
function computes.

A second instrument crosses every position code generation can lower a
library call from (a body, each contract, an `assert`, a `where` helper, a
closure, a handler, a generic reached directly or through another, a
template no instance needs, and a refinement alias's predicate on a
parameter, a return, a `let`, a constructor field, an array element, an
option payload, a function type, an `Exn` payload, a `State` cell, a
quantifier's index, through another alias and in an imported module) with a
library function from each file, and asserts that the module holds exactly
the function and its library callees, that the module's own code calls each,
and, where the call is in a check, that a wrong value traps.  The corpus
differential holds every corpus program's module to the same.  The
red-first pins are the ``repro`` functions.
"""

from __future__ import annotations

import collections
import dataclasses
import functools
import json
import re
import shutil
import subprocess
from collections.abc import Callable, Iterator
from pathlib import Path

import pytest

from tests import pipeline
from tests.kept import kept
from tests.node_helpers import needs_node, run_harness
from vera import ast
from vera.builtins import BUILTINS

pytestmark = pytest.mark.matrix(decides=[
    "vera/typed.py",
    "vera/prelude.py",
    "vera/codegen/core.py",
    "vera/obligations/table.py",
])

ROOT = Path(__file__).resolve().parent.parent
LIBRARY = ROOT / "vera" / "library"


# ---------------------------------------------------------------------------
# The library's call graph, read from its files here, not from the compiler
# ---------------------------------------------------------------------------


def _nodes(node: object) -> Iterator[ast.Node]:
    """Every AST node under *node*, *node* included."""
    stack: list[object] = [node]
    while stack:
        item = stack.pop()
        if isinstance(item, ast.Node):
            yield item
            stack.extend(getattr(item, f.name)
                         for f in dataclasses.fields(item))
        elif isinstance(item, (list, tuple)):
            stack.extend(item)


#: Spec section 9.1.2: the function `io_op` in `io.vera` is the definition
#: of the operation `IO.op`, so a qualified call `IO.op(...)` calls it, and
#: `random_op` in `random.vera` that of `Random.random_op` (#1502).
#: Stated here from the spec, not read from the compiler.
_OPERATION_PREFIX = {"IO": "io_", "Random": ""}
_OPERATION_NAMES = {"IO": "io_", "Random": "random_"}


def _called(node: object) -> set[str]:
    called = {n.name for n in _nodes(node) if isinstance(n, ast.FnCall)}
    called |= {_OPERATION_PREFIX[n.qualifier] + n.name for n in _nodes(node)
               if isinstance(n, ast.QualifiedCall)
               and n.qualifier in _OPERATION_PREFIX}
    # A built-in's declared `requires` is compiled at its call, so what the
    # clause calls is called there too (#509), read from the record's text.
    for name in list(called):
        domain = BUILTINS[name].domain if name in BUILTINS else None
        if domain is not None:
            called |= set(re.findall(r"([a-z_][a-z_0-9]*)\(", domain.requires))
    return called


def _head_of(name: str) -> str:
    """The contracts and effect row of a function that uses the library
    function *name*: an operation's definition needs its effect."""
    if _defines_operation(name):
        effect = next(e for e, start in _OPERATION_NAMES.items()
                      if name.startswith(start))
        return _HEAD.replace("effects(pure)", f"effects(<{effect}>)")
    return _HEAD


def _defines_operation(name: str) -> bool:
    """Whether the library function *name* defines an effect operation
    (spec section 9.1.2) rather than being a built-in a program calls."""
    return any(name.startswith(prefix)
               for prefix in _OPERATION_NAMES.values())


@functools.cache
def library_graph() -> dict[str, frozenset[str]]:
    """Each library function, and the library functions its declaration
    (contracts and body) calls."""
    decls: dict[str, ast.FnDecl] = {}
    for path in sorted(LIBRARY.glob("*.vera")):
        program = pipeline.parse(path).program
        for tld in program.declarations:
            if isinstance(tld.decl, ast.FnDecl):
                decls[tld.decl.name] = tld.decl
    return {name: frozenset(_called(decl) & decls.keys())
            for name, decl in decls.items()}


def reachable(source: str) -> set[str]:
    """The library functions a program reaches: those its own code calls,
    closed under the library's call graph."""
    graph = library_graph()
    found = _called(pipeline.parse(source).program) & graph.keys()
    pending = list(found)
    while pending:
        for callee in graph[pending.pop()]:
            if callee not in found:
                found.add(callee)
                pending.append(callee)
    return found


# ---------------------------------------------------------------------------
# The module's functions, read from the binary
# ---------------------------------------------------------------------------


def _uleb(data: bytes, at: int) -> tuple[int, int]:
    result = shift = 0
    while True:
        byte = data[at]
        at += 1
        result |= (byte & 0x7F) << shift
        shift += 7
        if not byte & 0x80:
            return result, at


def _name(data: bytes, at: int) -> tuple[str, int]:
    size, at = _uleb(data, at)
    return data[at:at + size].decode("utf-8"), at + size


def _limits(data: bytes, at: int) -> int:
    flags, at = _uleb(data, at)
    _, at = _uleb(data, at)
    if flags & 1:
        _, at = _uleb(data, at)
    return at


def module_functions(wasm: bytes) -> set[str]:
    """The names of the functions the module defines (its imports left
    out), from the name section's function names."""
    assert wasm[:4] == b"\0asm", "not a WebAssembly module"
    at, imported, names = 8, 0, {}
    while at < len(wasm):
        section = wasm[at]
        size, at = _uleb(wasm, at + 1)
        end = at + size
        if section == 2:
            count, cur = _uleb(wasm, at)
            for _ in range(count):
                _, cur = _name(wasm, cur)
                _, cur = _name(wasm, cur)
                kind = wasm[cur]
                cur += 1
                if kind == 0:  # function: a type index
                    imported += 1
                    _, cur = _uleb(wasm, cur)
                elif kind == 1:  # table: a reference type, limits
                    cur = _limits(wasm, cur + 1)
                elif kind == 2:  # memory: limits
                    cur = _limits(wasm, cur)
                elif kind == 3:  # global: a value type, mutability
                    cur += 2
                elif kind == 4:  # tag: an attribute, a type index
                    _, cur = _uleb(wasm, cur + 1)
                else:
                    raise AssertionError(f"import kind {kind}")
        elif section == 0:
            title, cur = _name(wasm, at)
            while title == "name" and cur < end:
                sub, cur = wasm[cur], cur + 1
                sub_size, cur = _uleb(wasm, cur)
                if sub == 1:
                    count, inner = _uleb(wasm, cur)
                    for _ in range(count):
                        index, inner = _uleb(wasm, inner)
                        names[index], inner = _name(wasm, inner)
                cur += sub_size
        at = end
    return {name for index, name in names.items() if index >= imported}


def held_library(wasm: bytes) -> set[str]:
    """The library functions the module holds: each defined function whose
    source name (a clone's base, the symbol's ``:`` dropped) is one."""
    graph = library_graph()
    return {name.removeprefix(":").split("$")[0]
            for name in module_functions(wasm)} & graph.keys()


# ---------------------------------------------------------------------------
# Programs
# ---------------------------------------------------------------------------

_HEAD = "  requires(true)\n  ensures(true)\n  effects(pure)\n"

#: Helpers a cell's expression may call, none of them a library function.
_HELPERS = f"""\
private fn fix_obj(@Unit -> @Json)
{_HEAD}{{
  JObject(map_insert(map_insert(map_insert(map_insert(map_insert(map_insert(
    map_new(), "n", JNumber(2.0)), "s", JString("xy")), "b", JBool(true)),
    "f", JBool(false)), "arr", fix_arr(())),
    "o", JObject(map_insert(map_new(), "k", JNumber(1.0)))))
}}

private fn fix_arr(@Unit -> @Json)
{_HEAD}{{
  JArray([JNumber(1.0), JNumber(2.0), JNumber(3.0)])
}}

private fn fix_html(@Unit -> @HtmlNode)
{_HEAD}{{
  HtmlElement("a", map_insert(map_new(), "href", "u"), [])
}}

private forall<T> fn some_flag(@Option<T> -> @Int)
{_HEAD}{{
  match @Option<T>.0 {{
    Some(@T) -> 1,
    None -> 0
  }}
}}

private fn int_or_zero(@Option<Int> -> @Int)
{_HEAD}{{
  match @Option<Int>.0 {{
    Some(@Int) -> @Int.0,
    None -> 0
  }}
}}

private fn ok_or_zero(@Result<Int, String> -> @Int)
{_HEAD}{{
  match @Result<Int, String>.0 {{
    Ok(@Int) -> @Int.0,
    Err(@String) -> 0
  }}
}}

private fn bool_code(@Option<Bool> -> @Int)
{_HEAD}{{
  match @Option<Bool>.0 {{
    Some(@Bool) -> if @Bool.0 then {{ 1 }} else {{ 2 }},
    None -> 3
  }}
}}

private fn len_or_zero(@Option<String> -> @Int)
{_HEAD}{{
  match @Option<String>.0 {{
    Some(@String) -> nat_to_int(string_length(@String.0)),
    None -> 0
  }}
}}
"""

#: Each library function: an `@Int` expression that calls it on fixed
#: values, and the value it computes, from the function's definition
#: (spec sections 9.3 and 9.7) and the fixtures above.
USES: dict[str, tuple[str, int]] = {
    "json_get": ('some_flag(json_get(fix_obj(()), "s"))', 1),
    "json_array_get": ("some_flag(json_array_get(fix_arr(()), 1))", 1),
    "json_array_length": ("json_array_length(fix_arr(()))", 3),
    "json_keys": ("array_length(json_keys(fix_obj(())))", 6),
    "json_has_field": (
        'if json_has_field(fix_obj(()), "b") then { 7 } else { 0 }', 7),
    "json_type": ("nat_to_int(string_length(json_type(fix_obj(()))))", 6),
    "json_as_string": ('some_flag(json_as_string(JString("xy")))', 1),
    "json_as_number": ("some_flag(json_as_number(JNumber(2.5)))", 1),
    # A payload of each value and a `None`, each its own digit, so a
    # constant `Some(true)` or a dropped payload prints another number.
    "json_as_bool": (
        "bool_code(json_as_bool(JBool(true))) * 100"
        " + bool_code(json_as_bool(JBool(false))) * 10"
        " + bool_code(json_as_bool(JNull))", 123),
    "json_as_int": ("int_or_zero(json_as_int(JNumber(7.0)))", 7),
    "json_as_array": ("some_flag(json_as_array(fix_arr(())))", 1),
    "json_as_object": ("some_flag(json_as_object(fix_obj(())))", 1),
    "json_get_string": ('some_flag(json_get_string(fix_obj(()), "s"))', 1),
    "json_get_number": ('some_flag(json_get_number(fix_obj(()), "n"))', 1),
    "json_get_bool": (
        'bool_code(json_get_bool(fix_obj(()), "b")) * 100'
        ' + bool_code(json_get_bool(fix_obj(()), "f")) * 10'
        ' + bool_code(json_get_bool(fix_obj(()), "n"))', 123),
    "json_get_int": ('int_or_zero(json_get_int(fix_obj(()), "n"))', 2),
    "json_get_array": ('some_flag(json_get_array(fix_obj(()), "arr"))', 1),
    # `fix_arr` holds `[1, 2, 3]`, which prints in seven bytes.
    "json_parse": ('match json_parse("[1, 2, 3, 4]") '
                   "{ Ok(@Json) -> json_array_length(@Json.0), Err(@String) -> 0 }", 4),
    "json_stringify": ("nat_to_int(string_length(json_stringify(fix_arr(()))))", 7),
    # A function in the library's reserved namespace (#1731) is not a
    # program's to call: its use is a built-in whose body reaches it.
    "vera_json_cell": ("nat_to_int(string_length(json_stringify("
                       "JArray([JNull, JBool(true)]))))", 11),
    # Closing the quote reads the document's frame back: one block.
    "vera_frame": ('match md_parse("> a") { MdDocument(@Array<MdBlock>) -> '
                   "array_length(@Array<MdBlock>.0), _ -> 0 }", 1),
    # A one-character text read to its end, and an escape for a character of
    # two bytes.
    "vera_byte_at": ('match json_parse("7") { Ok(@Json) -> 8, Err(@String) -> 0 }', 8),
    "vera_utf8": ('match json_parse("\\"\\\\u00e9\\"") { Ok(@Json) -> '
                  'match @Json.0 { JString(@String) -> nat_to_int(string_length(@String.0)), '
                  "_ -> 0 }, Err(@String) -> 0 }", 2),
    # Spec §9.7.3: a heading and a paragraph are two blocks; `# a` is a
    # heading of level 1 rendered in three bytes; the walks look inside a
    # document.
    "md_parse": ('match md_parse("# a\\n\\nb") { '
                 "MdDocument(@Array<MdBlock>) -> array_length(@Array<MdBlock>.0), "
                 "_ -> 0 }", 2),
    "md_render": ('nat_to_int(string_length(md_render(MdHeading(1, [MdText("a")]))))', 3),
    "md_has_heading": (
        "if md_has_heading(MdDocument([MdHeading(2, [])]), 2) then { 5 } else { 0 }", 5),
    "md_has_code_block": (
        'if md_has_code_block(MdDocument([MdCodeBlock("py", "x")]), "py") '
        "then { 6 } else { 0 }", 6),
    "md_extract_code_blocks": (
        'array_length(md_extract_code_blocks(MdDocument([MdCodeBlock("py", "x"), '
        'MdCodeBlock("sh", "y"), MdCodeBlock("py", "z")]), "py"))', 2),
    "html_attr": ('some_flag(html_attr(fix_html(()), "href"))', 1),
    # Spec §9.7.4 (#1731): the parser and the three readers, and the
    # library's own functions they share, each reached through one of them.
    # `fix_html` is written `<a href="u"></a>`, sixteen bytes.
    "html_to_string": ("nat_to_int(string_length(html_to_string(fix_html(()))))", 16),
    "html_text": ('nat_to_int(string_length(html_text(HtmlElement("p", map_new(), '
                  '[HtmlText("ab"), HtmlComment("c")]))))', 2),
    "html_query": ('match html_query(HtmlElement("div", map_new(), [fix_html(()), '
                   'HtmlElement("b", map_new(), [fix_html(())])]), "div a") '
                   '{ Ok(@Array<HtmlNode>) -> array_length(@Array<HtmlNode>.0), '
                   'Err(@String) -> 0 }', 2),
    "vera_html_walk": ('nat_to_int(string_length(html_text(HtmlElement("p", map_new(), '
                       '[HtmlElement("b", map_new(), [HtmlText("xyz")])]))))', 3),
    "vera_html_step": ('nat_to_int(string_length(html_to_string(HtmlElement("p", '
                       'map_new(), [HtmlText("<")]))))', 11),
    "vera_html_void": ('nat_to_int(string_length(html_to_string(HtmlElement("br", '
                       'map_new(), []))))', 4),
    # Each function the parser and the writer share is reached through one of
    # them, by an answer another reading of it would change.
    "html_parse": ('match html_parse("<p>a&eacute;</p>") '
                   '{ Ok(@HtmlNode) -> nat_to_int(string_length(html_to_string(@HtmlNode.0))), '
                   'Err(@String) -> 0 }', 10),
    "vera_html_class": ('match html_parse("<p a=1 >x</p>") '
                        '{ Ok(@HtmlNode) -> nat_to_int(string_length(html_to_string(@HtmlNode.0))), '
                        'Err(@String) -> 0 }', 14),
    "vera_html_span": ('match html_parse("<p  a>x</p>") '
                       '{ Ok(@HtmlNode) -> nat_to_int(string_length(html_to_string(@HtmlNode.0))), '
                       'Err(@String) -> 0 }', 13),
    "vera_html_char": ('match html_parse("<p =>") '
                       '{ Ok(@HtmlNode) -> 0, '
                       'Err(@String) -> nat_to_int(string_length(@String.0)) }', 45),
    "vera_html_content": ('nat_to_int(string_length(html_to_string(HtmlElement("style", '
                          'map_new(), [HtmlText("<")]))))', 16),
    "vera_html_within": ('match html_parse("<noscript><!--</noscript>--></noscript>") '
                         '{ Ok(@HtmlNode) -> 1, '
                         'Err(@String) -> 2 }', 2),
    "vera_html_spells": ('match html_parse("<!DocType x>") '
                         '{ Ok(@HtmlNode) -> nat_to_int(string_length(html_to_string(@HtmlNode.0))), '
                         'Err(@String) -> 0 }', 12),
    "vera_html_tag_at": ('match html_parse("<style></styles></style>") '
                         '{ Ok(@HtmlNode) -> nat_to_int(string_length(html_to_string(@HtmlNode.0))), '
                         'Err(@String) -> 0 }', 24),
    "vera_html_end": ('match html_parse("<xmp></b></XMP>") '
                      '{ Ok(@HtmlNode) -> nat_to_int(string_length(html_to_string(@HtmlNode.0))), '
                      'Err(@String) -> 0 }', 15),
    "vera_html_opens": ('match html_parse("a < b") '
                        '{ Ok(@HtmlNode) -> nat_to_int(string_length(html_to_string(@HtmlNode.0))), '
                        'Err(@String) -> 0 }', 8),
    "vera_html_comment_end": ('match html_parse("<!--a--!>") '
                              '{ Ok(@HtmlNode) -> 1, '
                              'Err(@String) -> 2 }', 2),
    "vera_html_held": ('match html_parse("<svg><style><b></style></svg>") '
                       '{ Ok(@HtmlNode) -> 1, '
                       'Err(@String) -> 2 }', 2),
    # The parts of a context: a `select` inside a `noscript` is both.
    "vera_html_in": ('match html_parse("<noscript><select><style><b></style></select></noscript>") '
                     '{ Ok(@HtmlNode) -> 1, '
                     'Err(@String) -> nat_to_int(string_length(@String.0)) }', 96),
    "vera_html_lost": ('match html_parse("<template><col></template>") '
                       '{ Ok(@HtmlNode) -> 1, '
                       'Err(@String) -> 2 }', 2),
    "vera_html_refers": ('match html_parse("<svg><style>a&b</style></svg>") '
                         '{ Ok(@HtmlNode) -> 1, '
                         'Err(@String) -> 2 }', 2),
    "vera_html_kept": ('match html_query(HtmlElement("i", map_new(), [HtmlElement("b", map_new(), [])]), "i b") '
                       '{ Ok(@Array<HtmlNode>) -> array_length(@Array<HtmlNode>.0), Err(@String) -> 0 }', 1),
    "vera_html_writable": ('nat_to_int(string_length(html_to_string(HtmlElement("i", '
                           'map_new(), []))))', 7),
    "option_unwrap_or": ("option_unwrap_or(Some(5), 0)", 5),
    "option_map": (
        "int_or_zero(option_map(Some(5), "
        "fn(@Int -> @Int) effects(pure) { @Int.0 + 1 }))", 6),
    "option_and_then": (
        "int_or_zero(option_and_then(Some(5), "
        "fn(@Int -> @Option<Int>) effects(pure) { Some(@Int.0 * 2) }))", 10),
    "result_unwrap_or": (
        "result_unwrap_or(ok_four(()), 0)", 4),
    "result_map": (
        "ok_or_zero(result_map(ok_four(()), "
        "fn(@Int -> @Int) effects(pure) { @Int.0 + 1 }))", 5),
    # The string classifiers (#509): a string that holds of the class and
    # one whose first character alone does, so a first-byte reading prints 0.
    "string_is_digit": (
        'if string_is_digit("12") then { if string_is_digit("1a") then { 0 }'
        " else { 7 } } else { 0 }", 7),
    "string_is_alpha": (
        'if string_is_alpha("aB") then { if string_is_alpha("a1") then { 0 }'
        " else { 3 } } else { 0 }", 3),
    "string_is_alphanumeric": (
        'if string_is_alphanumeric("a1") then {'
        ' if string_is_alphanumeric("a 1") then { 0 } else { 4 } } else { 0 }',
        4),
    "string_is_whitespace": (
        'if string_is_whitespace(" \\t") then {'
        ' if string_is_whitespace(" x") then { 0 } else { 5 } } else { 0 }', 5),
    "string_is_upper": (
        'if string_is_upper("A1") then { if string_is_upper("Ab") then { 0 }'
        " else { 6 } } else { 0 }", 6),
    "string_is_lower": (
        'if string_is_lower("a1") then { if string_is_lower("aB") then { 0 }'
        " else { 8 } } else { 0 }", 8),
    "string_capitalize": (
        'if string_capitalize("aBC") == "Abc" then { 9 } else { 0 }', 9),
    # The text functions (#509), each at a character outside ASCII, so a
    # reading of ASCII alone prints 0; a sigma that ends a word has a lower
    # case of its own, and a flag is two characters and one cluster.
    "string_upper": ('if string_upper("aß") == "ASS" then { 41 } else { 0 }', 41),
    "string_lower": ('if string_lower("ΑΣ") == "ας" then { 42 } else { 0 }', 42),
    "string_strip": (
        'if string_strip("\\u{3000}a \\u{00A0}") == "a" then { 43 } else { 0 }', 43),
    "string_trim_start": (
        'if string_trim_start("\\u{3000}a ") == "a " then { 44 } else { 0 }', 44),
    "string_trim_end": (
        'if string_trim_end(" a\\u{3000}") == " a" then { 45 } else { 0 }', 45),
    "string_words": ('array_length(string_words("a\\u{3000}b c"))', 3),
    "string_graphemes": (
        'array_length(string_graphemes("a\\r\\n\\u{1F1EC}\\u{1F1E7}"))', 3),
    # The regular expressions (#1731), each at a match a search that takes
    # the first or the longest alternative alone would put elsewhere.
    "regex_match": (
        'match regex_match("xaab", "a{2}b$") {'
        ' Ok(@Bool) -> if @Bool.0 then { 46 } else { 0 }, Err(@String) -> 0 }', 46),
    "regex_find": (
        'match regex_find("xaab", "x{2}|a+b") {'
        ' Ok(@Option<String>) -> string_length(option_unwrap_or(@Option<String>.0, "")),'
        ' Err(@String) -> 0 }', 3),
    "regex_find_all": (
        'match regex_find_all("a1b22c333", "[0-9]+") {'
        ' Ok(@Array<String>) -> array_length(@Array<String>.0), Err(@String) -> 0 }', 3),
    "regex_replace": (
        'match regex_replace("ab-cd", "([a-z])([a-z])", "\\\\2\\\\1") {'
        ' Ok(@String) -> if @String.0 == "ba-cd" then { 47 } else { 0 },'
        ' Err(@String) -> 0 }', 47),
    # The character boundary and the functions by character (#509): a
    # character of two bytes, so a byte reading prints another number.
    "string_is_char_boundary": (
        'if string_is_char_boundary("\u00e9", 1) then { 0 } else {'
        ' if string_is_char_boundary("\u00e9", 2) then { 2 } else { 0 } }', 2),
    "string_chars": ('array_length(string_chars("a\u00e9"))', 2),
    "string_reverse": (
        'if string_reverse("a\u00e9") == "\u00e9a" then { 3 } else { 0 }', 3),
    "base64_decode": (
        'match base64_decode("/w==") { Ok(@String) -> 1, Err(@String) -> 4 }',
        4),
    # An escaped character of two bytes, then an escape that is no
    # character, so a decoder that drops a byte or keeps `%FF` prints 0
    # (#509).
    "url_decode": (
        'match url_decode("%C3%A9") { Ok(@String) -> if @String.0 == "é" then {'
        ' match url_decode("%FF") { Ok(@String) -> 0, Err(@String) -> 11 } } else { 0 },'
        " Err(@String) -> 0 }", 11),
    # The maths functions (#1731), each at an argument whose FDLIBM result
    # is written out in full, so a result one bit off prints 0.  `sin` is
    # taken past 2^20 pi/2, on `__kernel_rem_pio2`'s path.  A cell of a
    # library-private maths function runs its first public reacher's use
    # (`cos`'s, for the reduction's helpers) and asserts the module holds
    # the function, not that the use runs it.
    "log": ("if log(8.0) == 2.0794415416798357 then { 11 } else { 0 }", 11),
    "log2": ("if log2(3.0) == 1.584962500721156 then { 12 } else { 0 }", 12),
    "log10": ("if log10(4.0) == 0.6020599913279624 then { 13 } else { 0 }", 13),
    "sin": ("if sin(10000000000000000000000.0) == 0.0 - 0.8522008497671888"
            " then { 14 } else { 0 }", 14),
    "cos": ("if cos(6.0) == 0.9601702866503661 then { 15 } else { 0 }", 15),
    "tan": ("if tan(7.0) == 0.8714479827243187 then { 16 } else { 0 }", 16),
    "asin": ("if asin(0.25) == 0.25268025514207865 then { 17 } else { 0 }", 17),
    "acos": ("if acos(0.5) == 1.0471975511965979 then { 18 } else { 0 }", 18),
    "atan": ("if atan(8.0) == 1.446441332248135 then { 19 } else { 0 }", 19),
    "atan2": ("if atan2(1.0, 2.0) == 0.4636476090008061 then { 20 } else { 0 }", 20),
    # `Decimal` (#1731, spec section 9.7.2): each printed text by hand, but
    # where the function's own answer is no `Decimal`.
    "decimal_from_int": (
        'if decimal_to_string(decimal_from_int(-1234)) == "-1234" then { 31 } else { 0 }',
        31),
    "decimal_from_float": (
        'if decimal_to_string(decimal_from_float(0.1)) == "0.1" then { 32 } else { 0 }',
        32),
    "decimal_to_string": (
        'if decimal_to_string(decimal_round(decimal_from_float(2.5), 3)) == "2.500" then { 33 } else { 0 }',
        33),
    "decimal_add": (
        'if decimal_to_string(decimal_add(decimal_from_int(7), decimal_from_float(0.25))) == "7.25" then { 34 } else { 0 }',
        34),
    "decimal_sub": (
        'if decimal_to_string(decimal_sub(decimal_from_int(7), decimal_from_float(0.25))) == "6.75" then { 35 } else { 0 }',
        35),
    "decimal_mul": (
        'if decimal_to_string(decimal_mul(decimal_from_int(-3), decimal_from_float(1.5))) == "-4.5" then { 36 } else { 0 }',
        36),
    "decimal_neg": (
        'if decimal_to_string(decimal_neg(decimal_from_int(8))) == "-8" then { 37 } else { 0 }',
        37),
    "decimal_abs": (
        'if decimal_to_string(decimal_abs(decimal_from_int(-9))) == "9" then { 38 } else { 0 }',
        38),
    "decimal_round": (
        'if decimal_to_string(decimal_round(decimal_from_float(0.125), 2)) == "0.13" then { 39 } else { 0 }',
        39),
    "decimal_div": (
        "match decimal_div(decimal_from_int(1), decimal_from_int(8)) {"
        ' Some(@Decimal) -> if decimal_to_string(@Decimal.0) == "0.125"'
        " then { 40 } else { 0 }, None -> 0 }", 40),
    "decimal_from_string": (
        'match decimal_from_string("-1.50e2") {'
        ' Some(@Decimal) -> if decimal_to_string(@Decimal.0) == "-150"'
        " then { 41 } else { 0 }, None -> 0 }", 41),
    "decimal_to_float": (
        "if decimal_to_float(decimal_from_float(0.25)) == 0.25"
        " then { 42 } else { 0 }", 42),
    "decimal_compare": (
        "match decimal_compare(decimal_from_int(2), decimal_from_float(1.5)) {"
        " Less -> 0, Equal -> 0, Greater -> 43 }", 43),
    "decimal_eq": (
        "if decimal_eq(decimal_from_int(2), decimal_from_float(2.0))"
        " then { 44 } else { 0 }", 44),
    # The operations the library defines, called as operations.  A path
    # under a directory that does not exist fails on every host, the
    # browser's included, so the cell writes nothing and reads nothing.
    "io_read_file": (
        'match IO.read_file("no-such-dir/in.txt") '
        "{ Ok(@String) -> 1, Err(@String) -> 2 }", 2),
    "io_write_file": (
        'match IO.write_file("no-such-dir/out.txt", "x") '
        "{ Ok(@Unit) -> 1, Err(@String) -> 3 }", 3),
    # Every cell runs with CELL_STDIN on standard input: the line is its
    # two characters, and the first character of what is left is "y".
    "io_read_line": (
        "match IO.read_line(()) { Ok(@String) -> "
        'if @String.0 == "xy" then { 5 } else { 0 }, Err(@String) -> 0 }', 5),
    "io_read_char": (
        "match IO.read_char(()) { Ok(@String) -> "
        'if @String.0 == "x" then { 6 } else { 0 }, Err(@String) -> 0 }', 6),
    # The Random operations defined over `Random.random_bits` (#1502), each
    # read by what holds of every draw.
    "random_int": ("Random.random_int(8, 8)", 8),
    "random_float": (
        "if Random.random_float(()) < 1.0 then { 3 } else { 0 }", 3),
    "random_bool": ("if Random.random_bool(()) then { 2 } else { 2 }", 2),
}

#: The standard input every cell is run with, on both hosts, so a cell that
#: reads it reads the same bytes wherever it runs (#1731).
CELL_STDIN = b"xy\n"

_OK_FOUR = f"""\
private fn ok_four(@Unit -> @Result<Int, String>)
{_HEAD}{{
  Ok(4)
}}
"""

#: The ways a program reaches a library function.
WAYS = ("direct", "via_library", "function_value", "contract", "generic")


def _main(call: str) -> str:
    return (
        "public fn main(@Unit -> @Unit)\n  requires(true)\n  ensures(true)\n"
        "  effects(<IO, Random>)\n{\n"
        f"  IO.print(int_to_string({call}));\n  ()\n}}\n")


def program(expr: str, digest: int, way: str, head: str = _HEAD) -> str:
    """A program whose `main` prints *expr*'s value, reached *way*, from
    a function declared with *head* (its contracts and effect row)."""
    if way == "function_value":
        body = (f"array_map([0], fn(@Int -> @Int) effects(pure) "
                f"{{ {expr} }})[0]")
        use = f"private fn use_it(@Unit -> @Int)\n{_HEAD}{{\n  {body}\n}}\n"
        call = "use_it(())"
    elif way == "contract":
        use = (f"private fn use_it(@Unit -> @Int)\n  requires(true)\n"
               f"  ensures(@Int.result == {expr})\n  effects(pure)\n"
               f"{{\n  {digest}\n}}\n")
        call = "use_it(())"
    elif way == "generic":
        use = (f"private forall<T> fn use_it(@T -> @Int)\n{head}"
               f"{{\n  {expr}\n}}\n")
        call = "use_it(0)"
    else:
        use = f"private fn use_it(@Unit -> @Int)\n{head}{{\n  {expr}\n}}\n"
        call = "use_it(())"
    return "\n".join([_HELPERS, _OK_FOUR, use, _main(call)])


def _callers(name: str) -> list[str]:
    """The library functions that call *name* and that a program's call can
    reach: not the two only a handler's host calls."""
    from vera.prelude import HOST_CALLED
    return sorted(g for g, calls in library_graph().items()
                  if name in calls and g not in HOST_CALLED)


def library_private(name: str) -> bool:
    """Whether *name* is in the library's reserved namespace (#1731): a
    function the library's own functions call and a program cannot, reached
    through a public one where the table gives it no use of its own."""
    from vera.prelude import in_library_namespace
    return in_library_namespace(name)


def _public_reachers(name: str) -> list[str]:
    """The public library functions whose call graph reaches *name*."""
    return sorted(g for g in library_graph()
                  if not library_private(g) and name in closure(g) - {g})


def _public_reacher(name: str) -> str:
    """The first public library function whose call graph reaches *name*."""
    return _public_reachers(name)[0]


def _cells() -> Iterator[tuple[str, str]]:
    """Each library function with each way a program can reach it; one
    reached only through another library function where some library
    function calls it."""
    for name in sorted(library_graph()):
        for way in WAYS:
            if library_private(name) and way != "via_library":
                continue
            if way == "via_library" and not _callers(name):
                continue
            # An operation's definition has an effect row: a pure closure
            # or a contract cannot call it.
            if _defines_operation(name) and way in ("function_value",
                                                    "contract"):
                continue
            yield name, way


CELLS = list(_cells())


def _cell_program(name: str, way: str) -> tuple[str, int]:
    """The program of a cell, and what it prints.  A public function's
    `via_library` cell is its first caller's.  A library-private function's
    runs its own use where it has one (a public call that reaches it), and
    its first public reacher's where it has none."""
    if way == "via_library" and not library_private(name):
        name = _callers(name)[0]
    if way == "via_library" and name not in USES:
        name = _public_reacher(name)
    expr, digest = USES[name]
    return program(expr, digest, way if way != "via_library" else "direct",
                   _head_of(name)), digest


@kept
def _compiled(name: str, way: str) -> tuple[str, int, bytes, str]:
    source, digest = _cell_program(name, way)
    compiled = pipeline.compile(source, file=f"cell_{name}_{way}.vera")
    assert compiled.ok, [d.description for d in compiled.diagnostics]
    return (source, digest, compiled.wasm_bytes,
            pipeline.run(compiled, stdin=CELL_STDIN).stdout)


def _node(wasm: bytes, tmp_path: Path) -> str:
    path = tmp_path / "cell.wasm"
    path.write_bytes(wasm)
    proc = run_harness(path, stdin=CELL_STDIN, timeout=60)
    assert proc.returncode == 0, proc.stderr
    out = json.loads(proc.stdout)
    return str(out["stdout"])


def test_every_library_function_has_a_use() -> None:
    """A library function the instrument has no use for would escape it:
    each public one has a use, and each private one has one or is reached
    through a public one that has.  What only a handler's host reaches
    has its uses in `tests/test_serve_rules_1731.py`."""
    from vera.prelude import HOST_CALLED
    graph = library_graph()
    assert {name for name in graph if not library_private(name)} <= set(USES)
    assert set(USES) <= set(graph)
    hosts = set().union(*map(closure, HOST_CALLED))
    for name in graph:
        if name in hosts and not _public_reachers(name):
            continue
        if library_private(name) and name not in USES:
            assert _public_reacher(name) in USES, name


def test_a_private_function_s_own_use_is_what_its_cell_runs() -> None:
    """A library-private function with a use of its own (a public call
    that reaches it on a path the public reacher's use does not take) has
    that use run, not the reacher's."""
    for name in USES:
        if library_private(name):
            assert USES[name][0] in _cell_program(name, "via_library")[0], name


#: Where a document lists the library's files, in a parenthesis after
#: these words.
_FILE_LISTS = {
    "spec/09-standard-library.md": "one file per group in the package's `library/` directory",
    "vera/README.md": "The standard library's Vera source, one file per group",
}


@pytest.mark.parametrize("path", sorted(_FILE_LISTS))
def test_each_list_of_the_library_files_is_the_library_s(path: str) -> None:
    """Each list names every file `vera/library/` holds, in the order the
    prelude injects them (`prelude.LIBRARY_FILES`)."""
    from vera.prelude import LIBRARY_FILES
    text = (ROOT / path).read_text(encoding="utf-8")
    at = text.index(_FILE_LISTS[path])
    listed = text[text.index("(", at) + 1:text.index(")", at)]
    assert tuple(re.findall(r"`(\w+)`", listed)) == LIBRARY_FILES
    assert sorted(LIBRARY_FILES) == sorted(p.stem for p in LIBRARY.glob("*.vera"))


def test_every_import_the_runtime_chapter_names_is_a_host_import() -> None:
    """A `vera.<name>` spec chapter 12 writes is an import a module can
    declare: a function the library defines is no host's."""
    from vera.builtins import host_import
    text = (ROOT / "spec" / "12-runtime.md").read_text(encoding="utf-8")
    named = set(re.findall(r"`vera\.(\w+)`", text))
    assert named
    assert {n for n in named if host_import(n) is None} == set()


@pytest.mark.parametrize("path", sorted(LIBRARY.glob("*.vera")),
                         ids=lambda p: p.stem)
def test_each_library_file_is_canonical(path: Path) -> None:
    """The library's source is in the form `vera fmt` writes (spec 9.1.2),
    read as the compiler reads it, UTF-8 with its line ends normalised."""
    from vera.formatter import format_source
    from vera.parser import read_source

    text = read_source(path)
    assert format_source(text) == text


def test_the_package_data_carries_every_library_file() -> None:
    """The wheel and the sdist carry `vera/library/*.vera`: the package-data
    glob in `pyproject.toml` names them, and the distribution check
    requires each (`scripts/check_distribution.py`)."""
    import importlib.util
    import tomllib

    data = tomllib.loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))
    globs = data["tool"]["setuptools"]["package-data"]["vera"]
    files = sorted(LIBRARY.glob("*.vera"))
    assert files
    for path in files:
        relative = path.relative_to(ROOT / "vera").as_posix()
        assert any(Path(relative).match(glob) for glob in globs), relative
    spec = importlib.util.spec_from_file_location(
        "check_distribution", ROOT / "scripts" / "check_distribution.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    assert module._library_files() == {
        path.relative_to(ROOT).as_posix() for path in files}


def test_the_distribution_check_refuses_a_wheel_without_a_library_file(
        tmp_path: Path) -> None:
    """An archive that drops one library file is refused, naming it."""
    import importlib.util
    import zipfile

    spec = importlib.util.spec_from_file_location(
        "check_distribution", ROOT / "scripts" / "check_distribution.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    name, version = module._project_identity()
    info = f"{name}-{version}.dist-info"
    members = {
        "vera/__init__.py": "", "vera/cli.py": "", "vera/grammar.lark": "",
        "vera/browser/harness.mjs": "", "vera/browser/runtime.mjs": "",
        f"{info}/METADATA": f"Name: {name}\nVersion: {version}\n",
        f"{info}/entry_points.txt": "[console_scripts]\nvera = vera.cli:main\n",
        f"{info}/RECORD": "", f"{info}/licenses/LICENSE": "",
        f"{info}/licenses/THIRD_PARTY_LICENSES.md": "",
        **{path: "" for path in module._library_files()},
    }
    whole = tmp_path / "whole.whl"
    with zipfile.ZipFile(whole, "w") as archive:
        for member, text in members.items():
            archive.writestr(member, text)
    module._check_wheel(whole, name, version)
    dropped = "vera/library/json.vera"
    short = tmp_path / "short.whl"
    with zipfile.ZipFile(short, "w") as archive:
        for member, text in members.items():
            if member != dropped:
                archive.writestr(member, text)
    with pytest.raises(ValueError, match=dropped):
        module._check_wheel(short, name, version)
    stale = "vera/library/stale.vera"
    extra = tmp_path / "extra.whl"
    with zipfile.ZipFile(extra, "w") as archive:
        for member, text in {**members, stale: ""}.items():
            archive.writestr(member, text)
    with pytest.raises(ValueError, match=f"unexpected .*{stale}"):
        module._check_wheel(extra, name, version)
    module._library_files = lambda: set()
    with pytest.raises(ValueError, match="holds no .vera files"):
        module._check_wheel(whole, name, version)


def test_the_library_files_named_are_the_files_on_disk() -> None:
    """`LIBRARY_FILES` states the order the files are injected in, which
    the files on disk do not; the names it lists are the files there, no
    more and no fewer."""
    from vera.prelude import LIBRARY_FILES

    assert len(set(LIBRARY_FILES)) == len(LIBRARY_FILES)
    assert set(LIBRARY_FILES) == {p.stem for p in LIBRARY.glob("*.vera")}


def _installed_copy(site: Path) -> Path:
    """The files a wheel holds (every module of the `vera*` packages and
    the package data `pyproject.toml` names), copied under *site*; the
    copy's `vera` package is returned."""
    import tomllib

    data = tomllib.loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))
    package_data = data["tool"]["setuptools"]["package-data"]
    for source in (ROOT / "vera").rglob("*"):
        if not source.is_file() or "__pycache__" in source.parts:
            continue
        relative = source.relative_to(ROOT)
        wanted = source.suffix == ".py" or any(
            source.is_relative_to(ROOT.joinpath(*owner.split(".")))
            and source.relative_to(ROOT.joinpath(*owner.split("."))).match(glob)
            for owner, globs in package_data.items() for glob in globs)
        if wanted:
            target = site / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target)
    return site / "vera"


#: The start of a script run in an isolated interpreter that imports only
#: the copy under ``sys.argv[1]``.
_IN_COPY = (
    "import json, sys; sys.path.insert(0, sys.argv[1]); import vera; "
    "assert vera.__file__.startswith(sys.argv[1]), vera.__file__; ")

#: ``vera`` with the arguments after the copy's site.
_CLI = (_IN_COPY + "from vera.cli import main; "
        "sys.argv = ['vera', *sys.argv[2:]]; sys.exit(main())")

#: Each named built-in's record: its parameter and result types, or null.
_RECORDS = (
    _IN_COPY + "from vera.builtins import BUILTINS; "
    "from vera.types import pretty_type; "
    "print(json.dumps({n: [[pretty_type(p) for p in BUILTINS[n].signature.params], "
    "pretty_type(BUILTINS[n].signature.ret)] if n in BUILTINS else None "
    "for n in sys.argv[2:]}))")


def _in_copy(site: Path, script: str, *args: str | Path) -> list[str]:
    """The command that runs *script* in an isolated interpreter importing
    only the copy under *site*, with *args*; each test runs it itself."""
    import sys

    return [sys.executable, "-I", "-c", script, str(site), *map(str, args)]


def test_an_installed_copy_compiles_a_program_that_calls_the_library(
        tmp_path: Path) -> None:
    """The files a wheel holds, copied outside the checkout, compile and
    run a program that calls a library function, in an isolated
    interpreter that imports only that copy."""
    site = tmp_path / "site"
    assert (_installed_copy(site) / "library" / "json.vera").is_file()
    program = tmp_path / "length.vera"
    program.write_text(
        "public fn main(@Unit -> @Unit)\n  requires(true)\n  ensures(true)\n"
        "  effects(<IO>)\n{\n"
        '  IO.print(int_to_string(json_array_length(JArray([JNull, JNull]))));'
        "\n  ()\n}\n", encoding="utf-8")
    ran = subprocess.run(
        _in_copy(site, _CLI, "run", program), cwd=site.parent,
        capture_output=True, text=True, encoding="utf-8", timeout=120,
        check=False)
    assert ran.returncode == 0, ran.stderr
    assert ran.stdout.strip() == "2"


# --- the registry's record of a library function is its declaration's ------

_IS_NULL = """
private fn json_is_null(@Json -> @Bool)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @Json.0 {
    JNull -> true,
    JBool(@Bool) -> false,
    JNumber(@Float64) -> false,
    JString(@String) -> false,
    JArray(@Array<Json>) -> false,
    JObject(@Map<String, Json>) -> false
  }
}
"""


def _edit_the_library(package: Path) -> None:
    """In the copy *package*: `json_array_get`'s index retyped `@Nat` and a
    function, `json_is_null`, added, each in the library file alone, and
    the added function's `since` given, the one fact of its record a
    declaration has no place for."""
    json_file = package / "library" / "json.vera"
    text = json_file.read_text(encoding="utf-8")
    start = text.index("private fn json_array_get(@Json, @Int -> @Option<Json>)")
    end = text.index("\nprivate fn", start)
    text = text[:start] + text[start:end].replace("@Int", "@Nat") + text[end:]
    json_file.write_text(text + _IS_NULL, encoding="utf-8")
    registry = package / "builtins.py"
    since = "LIBRARY_SINCE: Mapping[str, str] = {\n"
    registry.write_text(registry.read_text(encoding="utf-8").replace(
        since, since + '    "json_is_null": "0.2.12",\n'), encoding="utf-8")


_CALLS_THE_EDITED_LIBRARY = """\
public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  IO.print(if json_is_null(JNull) then { "null" } else { "other" });
  ()
}
"""


def test_repro_the_registry_follows_the_library_file(tmp_path: Path) -> None:
    """A function added to a library file, and a parameter type changed in
    one, reach the registry, `vera builtins --json` and the checker with
    no edit to a signature anywhere else: the record is built from the
    declaration."""
    site = tmp_path / "site"
    _edit_the_library(_installed_copy(site))
    records = subprocess.run(
        _in_copy(site, _RECORDS, "json_array_get", "json_is_null"),
        cwd=site.parent,
        capture_output=True, text=True, encoding="utf-8", timeout=120,
        check=False)
    assert records.returncode == 0, records.stderr
    assert json.loads(records.stdout) == {
        "json_array_get": [["Json", "Nat"], "Option<Json>"],
        "json_is_null": [["Json"], "Bool"],
    }
    listed = subprocess.run(
        _in_copy(site, _CLI, "builtins", "--json"), cwd=site.parent,
        capture_output=True, text=True, encoding="utf-8", timeout=120,
        check=False)
    assert listed.returncode == 0, listed.stderr
    assert {"name": "json_is_null", "module": "core", "kind": "function",
            "since": "0.2.12"} in json.loads(listed.stdout)["items"]
    program = tmp_path / "is_null.vera"
    program.write_text(_CALLS_THE_EDITED_LIBRARY, encoding="utf-8")
    ran = subprocess.run(
        _in_copy(site, _CLI, "run", program), cwd=site.parent,
        capture_output=True, text=True, encoding="utf-8", timeout=120,
        check=False)
    assert ran.returncode == 0, ran.stdout + ran.stderr
    assert ran.stdout.strip() == "null"


def test_a_library_function_without_a_since_is_refused(tmp_path: Path) -> None:
    """`LIBRARY_SINCE` holds the one fact a declaration cannot state, and
    the registry refuses to build when its keys are not exactly the
    library's built-ins."""
    site = tmp_path / "site"
    package = _installed_copy(site)
    json_file = package / "library" / "json.vera"
    json_file.write_text(
        json_file.read_text(encoding="utf-8") + _IS_NULL, encoding="utf-8")
    listed = subprocess.run(
        _in_copy(site, _CLI, "builtins", "--json"), cwd=site.parent,
        capture_output=True, text=True, encoding="utf-8", timeout=120,
        check=False)
    assert listed.returncode != 0
    assert "LIBRARY_SINCE must name exactly the library's built-ins" in listed.stderr
    assert "missing ['json_is_null']" in listed.stderr


def test_repro_every_library_record_came_from_the_library() -> None:
    """The registry says where each record came from: every function a
    library file declares has a record built from that file, and no
    other record is lowered as a library body."""
    from vera.builtins import BUILTINS, Prelude

    declared: dict[str, str] = {}
    for path in sorted(LIBRARY.glob("*.vera")):
        for tld in pipeline.parse(path).program.declarations:
            if isinstance(tld.decl, ast.FnDecl):
                declared[tld.decl.name] = path.stem
    assert declared
    came_from = {
        name: getattr(spec.lowering, "file", None)
        for name, spec in BUILTINS.items()
        if isinstance(spec.lowering, Prelude)}
    # An operation's definition is not a built-in, and nor is a function
    # in the library's reserved namespace (spec section 9.1.2, #1731).
    from vera.prelude import in_library_namespace

    assert came_from == {name: file for name, file in declared.items()
                         if not _defines_operation(name)
                         and not in_library_namespace(name)}


def test_the_call_graph_is_not_empty() -> None:
    """The graph has edges: a reading that found none would make the
    `via_library` axis empty and every cell's set a single function."""
    assert any(library_graph().values())
    assert _callers("json_get")


@pytest.mark.parametrize(("name", "way"), CELLS,
                         ids=[f"{n}-{w}" for n, w in CELLS])
def test_native_module_holds_the_reachable_library(name: str, way: str) -> None:
    source, digest, wasm, stdout = _compiled(name, way)
    assert held_library(wasm) == reachable(source)
    assert name in held_library(wasm)
    assert stdout == str(digest)


@needs_node
@pytest.mark.parametrize(("name", "way"), CELLS,
                         ids=[f"{n}-{w}" for n, w in CELLS])
def test_browser_module_holds_the_reachable_library(
        name: str, way: str, tmp_path: Path) -> None:
    source, digest, wasm, _stdout = _compiled(name, way)
    assert held_library(wasm) == reachable(source)
    assert _node(wasm, tmp_path) == str(digest)


# ---------------------------------------------------------------------------
# Every position a library call can be lowered from
# ---------------------------------------------------------------------------
#
# The class: every place in a program code generation can lower a call to a
# library function from.  Each position below writes one library call there
# and nowhere else, and each cell asserts that the program compiles and runs
# to its value on both hosts, that the module holds exactly the function and
# its library callees (named, from the library's own call graph above, an
# oracle that knows nothing of the compiler's walk), that the typed
# program's set is that set, and that something the module emits calls each
# one it holds (`called_library`, read from the module's text).


def called_library(wat: str) -> set[str]:
    """The library functions the module's own code calls: those reachable
    from a function that is not a library function's, through `call`,
    `return_call`, `ref.func` and the function table, read from the module's
    text."""
    graph = library_graph()
    bodies: dict[str, set[str]] = {}
    for chunk in wat.split("\n  (func ")[1:]:
        name = chunk.split(None, 1)[0]
        bodies[name] = set(re.findall(
            r"(?:return_call|call|ref\.func) (\$[^\s)]+)", chunk))
    table = set(re.findall(r"\$[^\s)]+", " ".join(
        re.findall(r"\(elem[^\n]*", wat))))

    def base(symbol: str) -> str:
        return symbol.removeprefix("$").removeprefix(":").split("$")[0]

    library = {n for n in bodies if base(n) in graph}
    seen = {n for n in bodies if n not in library} | (table & bodies.keys())
    # What a handler's host calls is what the module exports of the library.
    seen |= {f"$:{n}" for n in re.findall(r'\(export "(vera_\w+)"', wat)} & library
    pending = list(seen)
    while pending:
        for target in bodies.get(pending.pop(), ()):
            if target not in seen:
                seen.add(target)
                pending.append(target)
    return {base(n) for n in library & seen}


def closure(name: str) -> set[str]:
    """*name* and the library functions it reaches, from the library's own
    call graph."""
    graph = library_graph()
    found, pending = {name}, [name]
    while pending:
        for callee in graph[pending.pop()]:
            if callee not in found:
                found.add(callee)
                pending.append(callee)
    return found


#: A spread of library functions, one from each library file that declares
#: functions, one that calls others and two generic ones: an `@Int`
#: expression calling it, and its value.
SPREAD: dict[str, tuple[str, int]] = {
    "json_array_length": ("json_array_length(fix_arr(()))", 3),
    "json_get_string": ('len_or_zero(json_get_string(fix_obj(()), "s"))', 2),
    "html_attr": ('len_or_zero(html_attr(fix_html(()), "href"))', 1),
    "option_unwrap_or": ("option_unwrap_or(Some(5), 0)", 5),
    "result_map": USES["result_map"],
}


def _use(params: str, ret: str, body: str, *, requires: str = "true",
         ensures: str = "true", extra: str = "", name: str = "use_it",
         vis: str = "private") -> str:
    return (f"{vis} fn {name}({params} -> {ret})\n  requires({requires})\n"
            f"  ensures({ensures})\n{extra}  effects(pure)\n{{\n  {body}\n}}\n")


def _alias(expr: str, want: int) -> str:
    return f"type Named = {{ @Int | @Int.0 == {want} && {expr} == {want} }};\n"


@dataclasses.dataclass(frozen=True)
class Position:
    """One place a call is lowered from.  *build* takes the call's
    expression, the value a check demands (*want*) and the value the
    program carries (*value*), and gives the program's files (`main.vera`
    the entry), which print *value* when the two agree.  *check* says a
    program with ``value != want`` traps: the call is in a run-time check."""

    build: Callable[[str, int, int], dict[str, str]]
    check: bool = False
    #: A type declaration's text: a generic call there fixes no instance,
    #: and code generation refuses it (E617), as it did before the library
    #: moved into the module.
    in_type: bool = False
    #: A template's own body, lowered at its erased types: a generic call
    #: there fixes no instance either.
    in_template: bool = False


def _one(*parts: str) -> dict[str, str]:
    return {"main.vera": "\n".join(parts)}


def _p_alias(params: str, body: str, call: str) -> Callable[
        [str, int, int], dict[str, str]]:
    return lambda e, w, v: _one(
        _alias(e, w), _HELPERS, _OK_FOUR,
        _use(params, "@Int", body), _main(call.format(v=v)))


POSITIONS: dict[str, Position] = {
    "body": Position(lambda e, w, v: _one(
        _HELPERS, _OK_FOUR, _use("@Unit", "@Int", f"{e} + {v - w}"),
        _main("use_it(())"))),
    "requires": Position(lambda e, w, v: _one(
        _HELPERS, _OK_FOUR, _use("@Int", "@Int", "@Int.0",
                                 requires=f"{e} == @Int.0"),
        _main(f"use_it({v})")), check=True),
    "ensures": Position(lambda e, w, v: _one(
        _HELPERS, _OK_FOUR, _use("@Int", "@Int", "@Int.0",
                                 ensures=f"@Int.result == {e}"),
        _main(f"use_it({v})")), check=True),
    "decreases": Position(lambda e, w, v: _one(
        _HELPERS, _OK_FOUR, _use(
            "@Nat", "@Int",
            f"if @Nat.0 == 0 then {{ {v} }} else {{ use_it(@Nat.0 - 1) + 0 }}",
            extra=(f"  decreases(if {e} == {w} then {{ @Nat.0 }}"
                   " else { @Nat.0 })\n")),
        _main("use_it(2)"))),
    "assert": Position(lambda e, w, v: _one(
        _HELPERS, _OK_FOUR, _use("@Int", "@Int",
                                 f"assert({e} == @Int.0);\n  @Int.0"),
        _main(f"use_it({v})")), check=True),
    "where": Position(lambda e, w, v: _one(
        _HELPERS, _OK_FOUR,
        _use("@Unit", "@Int", "helper(())").rstrip("\n")
        + f"\nwhere {{\n  fn helper(@Unit -> @Int)\n{_HEAD}  {{\n"
          f"    {e} + {v - w}\n  }}\n}}\n",
        _main("use_it(())"))),
    "closure": Position(lambda e, w, v: _one(
        _HELPERS, _OK_FOUR, _use(
            "@Unit", "@Int",
            f"array_map([0], fn(@Int -> @Int) effects(pure) {{ {e} }})[0]"
            f" + {v - w}"),
        _main("use_it(())"))),
    "handler": Position(lambda e, w, v: _one(
        _HELPERS, _OK_FOUR, _use(
            "@Unit", "@Int",
            f"handle[Exn<Int>] {{ throw(@Int) -> {e} + {v - w} }}"
            " in { throw(1) }"),
        _main("use_it(())"))),
    "generic": Position(lambda e, w, v: _one(
        _HELPERS, _OK_FOUR,
        f"private forall<T> fn use_it(@T -> @Int)\n{_HEAD}"
        f"{{\n  {e} + {v - w}\n}}\n", _main("use_it(0)"))),
    "generic_through_generic": Position(lambda e, w, v: _one(
        _HELPERS, _OK_FOUR,
        f"private forall<T> fn inner(@T -> @Int)\n{_HEAD}"
        f"{{\n  {e} + {v - w}\n}}\n",
        f"private forall<T> fn use_it(@T -> @Int)\n{_HEAD}"
        "{\n  inner(@T.0)\n}\n", _main("use_it(0)"))),
    # A public template no instance needs, its type parameter unused: code
    # generation lowers it at its erased types and exports it.
    "template_unused": Position(lambda e, w, v: _one(
        _HELPERS, _OK_FOUR,
        f"public forall<T> fn tpl(@Int -> @Int)\n{_HEAD}"
        f"{{\n  {e} + @Int.0\n}}\n", _main(f"{v}")),
        in_template=True),
    "template_erased": Position(lambda e, w, v: _one(
        _HELPERS, _OK_FOUR,
        f"private forall<T> fn tpl(@Option<T> -> @Int)\n{_HEAD}"
        f"{{\n  {e}\n}}\n", _main(f"{v}")), in_template=True),
    "alias_parameter": Position(
        _p_alias("@Named", "@Named.0", "use_it({v})"), check=True,
        in_type=True),
    "alias_return": Position(lambda e, w, v: _one(
        _alias(e, w), _HELPERS, _OK_FOUR, _use("@Int", "@Named", "@Int.0"),
        _main(f"use_it({v})")), check=True, in_type=True),
    "alias_let": Position(
        _p_alias("@Int", "let @Named = @Int.0;\n  @Named.0", "use_it({v})"),
        check=True, in_type=True),
    "alias_constructor_field": Position(lambda e, w, v: _one(
        _alias(e, w), "private data Box {\n  Box(Named)\n}\n", _HELPERS,
        _OK_FOUR, _use("@Int", "@Int",
                       "match Box(@Int.0) {\n    Box(@Named) -> @Named.0\n  }"),
        _main(f"use_it({v})")), check=True, in_type=True),
    "alias_array_element": Position(
        _p_alias("@Array<Named>", "@Array<Named>.0[0]", "use_it([{v}])"),
        check=True, in_type=True),
    "alias_option_payload": Position(_p_alias(
        "@Option<Named>",
        "match @Option<Named>.0 {\n    Some(@Named) -> @Named.0,\n"
        "    None -> 0\n  }", "use_it(Some({v}))"), check=True, in_type=True),
    "alias_of_alias": Position(lambda e, w, v: _one(
        _alias(e, w), "type Again = Named;\n", _HELPERS, _OK_FOUR,
        _use("@Again", "@Int", "@Again.0"), _main(f"use_it({v})")),
        check=True, in_type=True),
    "alias_function_type": Position(lambda e, w, v: _one(
        _alias(e, w), "type Taker = fn(Named -> Int) effects(pure);\n",
        _HELPERS, _OK_FOUR,
        _use("@Taker", "@Int", f"apply_fn(@Taker.0, {v})"),
        _main("use_it(fn(@Named -> @Int) effects(pure) { @Named.0 })")),
        check=True, in_type=True),
    "alias_exn_payload": Position(_p_alias(
        "@Int", "handle[Exn<Named>] { throw(@Named) -> @Named.0 }"
        " in { throw(@Int.0) }", "use_it({v})"), check=True, in_type=True),
    "alias_state_cell": Position(_p_alias(
        "@Int", "handle[State<Named>](@Named = @Int.0) {\n"
        "    get(@Unit) -> resume(@Named.0),\n    put(@Named) -> resume(())\n"
        "  } in { get(()) }", "use_it({v})"), check=True, in_type=True),
    "alias_quantifier_index": Position(lambda e, w, v: _one(
        _alias(e, w), _HELPERS, _OK_FOUR, _use(
            "@Unit", "@Int",
            "if forall(@Named, 1, fn(@Int -> @Bool) effects(pure) { true })"
            f" then {{ {v} }} else {{ 0 }}"),
        _main("use_it(())")), in_type=True),
    # A module's own alias, which no other file can name (spec 8.4.1), on
    # the parameter of a function the entry imports.
    "alias_in_a_module": Position(lambda e, w, v: {
        "main.vera": "import lib.named;\n\n" + _main(f"use_it({v})"),
        "lib/named.vera": "\n".join([
            "module lib.named;\n", _alias(e, w), _HELPERS, _OK_FOUR,
            _use("@Named", "@Int", "@Named.0", vis="public")]),
    }, check=True, in_type=True),
}

#: The positions where the call is written but not lowered: an `assume` is
#: taken on trust and never evaluated (spec section 6.2.6).
UNLOWERED: dict[str, Position] = {
    "assume": Position(lambda e, w, v: _one(
        _HELPERS, _OK_FOUR, _use("@Int", "@Int",
                                 f"assume({e} == {w});\n  @Int.0"),
        _main(f"use_it({v})"))),
}


def _position_cells() -> Iterator[tuple[str, str]]:
    generic = {"option_unwrap_or", "result_map"}
    for position, spec in {**POSITIONS, **UNLOWERED}.items():
        for name in SPREAD:
            # A generic call fixes an instance wherever it is written, an
            # `assume` included, and none in a type's text or a template's
            # own body: those cells are about instances, not this class.
            if name in generic and (spec.in_type or spec.in_template
                                    or position in UNLOWERED):
                continue
            yield position, name


POSITION_CELLS = list(_position_cells())


@functools.cache
def _site() -> Path:
    import tempfile
    return Path(tempfile.mkdtemp(prefix="vera_1731_"))


def _write(position: str, name: str, value_off: int) -> Path:
    """The cell's files, under a directory of its own; the entry's path."""
    expr, digest = SPREAD[name]
    spec = {**POSITIONS, **UNLOWERED}[position]
    files = spec.build(expr, digest, digest + value_off)
    where = _site() / f"{position}-{name}-{value_off}"
    for rel, text in files.items():
        target = where / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text, encoding="utf-8")
    return where / "main.vera"


@kept
def _position_compiled(position: str, name: str,
                       value_off: int = 0) -> pipeline.Compiled:
    compiled = pipeline.compile(_write(position, name, value_off))
    assert compiled.ok, [d.description for d in compiled.diagnostics]
    return compiled


def _expected(position: str, name: str) -> set[str]:
    return set() if position in UNLOWERED else closure(name)


@pytest.mark.parametrize(("position", "name"), POSITION_CELLS,
                         ids=[f"{p}-{n}" for p, n in POSITION_CELLS])
def test_native_position_holds_exactly_what_it_calls(
        position: str, name: str) -> None:
    compiled = _position_compiled(position, name)
    expected = _expected(position, name)
    assert held_library(compiled.wasm_bytes) == expected
    assert compiled.checked.typed.library == expected
    assert called_library(compiled.wat) == expected
    assert pipeline.run(compiled).stdout == str(SPREAD[name][1])


@needs_node
@pytest.mark.parametrize(("position", "name"), POSITION_CELLS,
                         ids=[f"{p}-{n}" for p, n in POSITION_CELLS])
def test_browser_position_runs(position: str, name: str,
                               tmp_path: Path) -> None:
    compiled = _position_compiled(position, name)
    assert _node(compiled.wasm_bytes, tmp_path) == str(SPREAD[name][1])


CHECK_CELLS = [(p, n) for p, n in POSITION_CELLS
               if p in POSITIONS and POSITIONS[p].check]


@pytest.mark.parametrize(("position", "name"), CHECK_CELLS,
                         ids=[f"{p}-{n}" for p, n in CHECK_CELLS])
def test_a_check_that_calls_the_library_fails_on_a_wrong_value(
        position: str, name: str) -> None:
    """The same program carrying a value the check refuses traps: the call
    is in a check the module runs, not only in a function it holds."""
    compiled = _position_compiled(position, name, 1)
    ran = pipeline.run(compiled)
    assert ran.trap is not None, ran.stdout
    assert str(SPREAD[name][1] + 1) not in ran.stdout


def test_repro_an_alias_predicate_reaches_the_library() -> None:
    """A refinement alias whose predicate calls `json_has_field`, on a
    parameter of a function whose body calls nothing: the guard calls it,
    so the module holds it (at the base commit, E617: the call target was
    not registered in the module)."""
    source = (
        'type Named = { @Json | json_has_field(@Json.0, "name") };\n\n'
        "public fn probe(@Named -> @Int)\n" + _HEAD + "{\n  1\n}\n")
    compiled = pipeline.compile(source, file="alias.vera")
    assert compiled.ok, [d.description for d in compiled.diagnostics]
    assert held_library(compiled.wasm_bytes) == {"json_has_field"}
    assert called_library(compiled.wat) == {"json_has_field"}


_TEMPLATE = """\
public forall<T> fn tpl(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  json_array_length(JArray([JNull, JNull])) + @Int.0
}

public fn main(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  7
}
"""


def test_repro_a_template_no_instance_needs_keeps_its_library_callees() -> None:
    """A public generic whose type parameter is unused and which nothing
    instantiates is lowered at its erased types and exported, as it was
    before the library moved into the module; its body's library call is
    held (at the base commit, E602 skipped it and its export was gone)."""
    compiled = pipeline.compile(_TEMPLATE, file="template.vera")
    assert compiled.ok
    assert not [d for d in compiled.diagnostics if d.error_code == "E602"]
    assert "tpl" in compiled.exports
    assert held_library(compiled.wasm_bytes) == {"json_array_length"}
    assert pipeline.run(compiled, fn="tpl", args=[3]).value == 5


_BARE_TEMPLATE = _TEMPLATE.replace("fn tpl(@Int -> @Int)", "fn tpl(@T -> @Int)"
                                   ).replace(" + @Int.0", "")


def test_a_template_code_generation_cannot_lower_still_holds_its_callees() -> None:
    """The one place the module holds more than its code calls: a template
    with a bare type-variable parameter, which nothing instantiates.  The
    typed program counts its body as lowered, as the obligation table lists
    its rows; code generation cannot represent `@T` and skips it (E600).
    Pinned both ways, so a change to either side is seen."""
    compiled = pipeline.compile(_BARE_TEMPLATE, file="bare.vera")
    assert compiled.ok
    assert [d.error_code for d in compiled.diagnostics] == ["E600"]
    assert held_library(compiled.wasm_bytes) == {"json_array_length"}
    assert called_library(compiled.wat) == set()


def test_an_uninstantiated_generic_reaches_only_its_own_call() -> None:
    """An instantiated generic beside one nothing instantiates, each
    calling a different library function: both are lowered (the first by
    its clone, the second at its erased types), so the module holds both
    and nothing else, named here rather than by `reachable`."""
    source = "\n".join([
        f"private forall<T> fn used(@T -> @Int)\n{_HEAD}"
        "{\n  json_array_length(JArray([JNull]))\n}\n",
        f"private forall<T> fn unused(@Option<T> -> @Int)\n{_HEAD}"
        '{\n  if json_has_field(JNull, "k") then { 1 } else { 0 }\n}\n',
        _main("used(0)")])
    compiled = pipeline.compile(source, file="two.vera")
    assert compiled.ok
    assert held_library(compiled.wasm_bytes) == {
        "json_array_length", "json_has_field"}
    assert pipeline.run(compiled).stdout == "1"


# ---------------------------------------------------------------------------
# The corpus differential
# ---------------------------------------------------------------------------


@functools.cache
def _negative_fixtures() -> frozenset[str]:
    """The conformance programs the manifest says are refused."""
    manifest = json.loads((ROOT / "tests" / "conformance" / "manifest.json")
                          .read_text(encoding="utf-8"))
    return frozenset(entry["file"] for entry in manifest
                     if entry.get("expected_error"))


def _corpus() -> list[Path]:
    from tests.corpus_helpers import parseable
    return parseable([*sorted((ROOT / "examples").glob("*.vera")),
                      *sorted((ROOT / "tests" / "conformance").glob("*.vera"))])


@pytest.mark.parametrize("path", _corpus(),
                         ids=lambda p: f"{p.parent.name}/{p.stem}")
def test_corpus_module_holds_what_its_code_calls(path: Path) -> None:
    """Over every corpus program code generation accepts: no library call
    is left without its function, the module holds exactly the typed
    program's set, and its own code, or a handler's host, calls every
    library function it holds."""
    if path.name in _negative_fixtures():
        pytest.skip("a negative fixture: refused by design")
    compiled = pipeline.compile(path)
    if [d.error_code for d in compiled.errors] == ["E614"]:
        pytest.skip("a typed hole, which code generation refuses (E614)")
    assert compiled.ok, [d.description for d in compiled.diagnostics]
    assert not [d.description for d in compiled.diagnostics
                if "not registered in this module" in d.description]
    held = held_library(compiled.wasm_bytes)
    assert held == compiled.checked.typed.library
    assert held == called_library(compiled.wat)


# ---------------------------------------------------------------------------
# The red-first pins
# ---------------------------------------------------------------------------

_ONE_ACCESSOR = f"""\
public fn name_of(@Json -> @Option<String>)
{_HEAD}{{
  json_get_string(@Json.0, "name")
}}
"""

_JSON_UNCALLED = f"""\
public fn zero(@Json -> @Int)
{_HEAD}{{
  0
}}
"""

_NO_LIBRARY = f"""\
public fn twice(@Int -> @Int)
{_HEAD}{{
  @Int.0 + @Int.0
}}
"""


def test_repro_one_accessor_holds_it_and_its_callees_and_nothing_else() -> None:
    """`json_get_string` calls `json_get` and `json_as_string`: the module
    holds those three, and none of the other sixteen Json functions."""
    compiled = pipeline.compile(_ONE_ACCESSOR, file="one.vera")
    assert compiled.ok
    assert held_library(compiled.wasm_bytes) == {
        "json_get_string", "json_get", "json_as_string"}


def test_repro_a_program_calling_no_library_function_holds_none() -> None:
    """Naming `Json` takes the json file into the program, and calling none
    of its functions puts none of them in the module."""
    for source in (_JSON_UNCALLED, _NO_LIBRARY):
        compiled = pipeline.compile(source, file="none.vera")
        assert compiled.ok
        assert held_library(compiled.wasm_bytes) == set()


def test_repro_the_typed_program_names_the_library_it_holds() -> None:
    """The set is the typed program's, and code generation reads it."""
    typed = pipeline.typed(_ONE_ACCESSOR, file="one.vera")
    assert typed.library == {"json_get_string", "json_get", "json_as_string"}
    assert {tld.decl.name for tld in typed.prelude
            if isinstance(tld.decl, ast.FnDecl)} == typed.library


def test_repro_a_work_stack_s_frame_is_read_by_one_library_function() -> None:
    """The walks of the Markdown and HTML files keep their frames in an
    array and read one back by its index plus one.  That read was a `where`
    helper in each of seven walks, each with a made-up frame for a bound it
    did not state; it is `vera_frame`, whose `requires` states the bound."""
    from vera.prelude import LIBRARY_FILES, _library_file

    def fns(decl: ast.FnDecl):
        yield decl
        for helper in decl.where_fns or ():
            yield from fns(helper)

    named = [fn for file in LIBRARY_FILES
             for tld in _library_file(file).declarations
             if isinstance(tld.decl, ast.FnDecl)
             for fn in fns(tld.decl) if fn.name.endswith("_frame")]
    assert [fn.name for fn in named] == ["vera_frame"]
    assert not any(isinstance(c, ast.Requires) and isinstance(c.expr, ast.BoolLit)
                   for c in named[0].contracts)


# --- the library verifies once ---------------------------------------------

#: Each library function's obligations when its body is verified against
#: its own contract, by status and kind.  A move names its function.
LIBRARY_VERIFIED: dict[str, dict[tuple[str, str], int]] = {
    **{name: {("verified", "requires"): 1, ("verified", "ensures"): 1}
       for name in USES},
    "json_array_get": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                       ("tier3", "index_bounds"): 1},
    "json_array_length": {("verified", "requires"): 1, ("tier3", "ensures"): 1},
    "json_as_int": {("verified", "requires"): 1, ("tier3", "ensures"): 2,
                    ("tier3", "float_to_int_domain"): 2},
    # A function's `where` helpers count as the function's.  #1731: one
    # helper each fewer than before, the three-cell constructor json_parse
    # and json_stringify each held, now the library's `vera_json_cell`.
    # #509: each `string_slice` call's character boundaries are checked at
    # run time (4 `tier3` `call_pre` in json_parse, 3 in json_stringify);
    # `string_from_char_code`'s code below 128 is proved at its 5 calls, as
    # are `jp_hex_digit`'s and `js_hex_digit`'s new `requires(@Nat.0 < 16)`
    # at their 6, whose bound also proves `55 + @Nat.0` and `87 + @Nat.0`
    # (one `int_overflow` each from `tier3` to `verified`); `js_escape_byte`'s
    # `requires(@Nat.0 < 256)` is checked at run time over `string_char_code`.
    # #1731: its reader of a byte and its UTF-8 encoder are the library's
    # `vera_byte_at` and `vera_utf8`, which took their obligations with them;
    # the code point it hands the encoder is an `Int` bound to a `Nat` twice.
    "json_parse": {("verified", "requires"): 30, ("verified", "ensures"): 30,
                   ("verified", "div_zero"): 7, ("verified", "int_overflow"): 14,
                   ("tier3", "call_pre"): 8, ("verified", "call_pre"): 7,
                   ("tier3", "nat_bind"): 2,
                   ("tier3", "decreases"): 6,
                   ("tier3", "index_bounds"): 6, ("tier3", "int_overflow"): 50,
                   ("tier3", "nat_sub"): 6,
                   # JNumber's refined field: proved where a parsed value is
                   # placed in an array or a map, checked at run time over
                   # parse_float64's Ok (a built-in states no ensures).
                   ("verified", "refine_bind"): 2, ("tier3", "refine_bind"): 1},
    "json_stringify": {("verified", "requires"): 14, ("verified", "ensures"): 14,
                       ("verified", "div_zero"): 2, ("verified", "index_bounds"): 1,
                       ("verified", "int_overflow"): 13, ("verified", "nat_bind"): 5,
                       ("verified", "refine_bind"): 3, ("tier3", "call_pre"): 10,
                       ("verified", "call_pre"): 4,
                       ("tier3", "decreases"): 5, ("tier3", "index_bounds"): 7,
                       ("tier3", "nat_bind"): 1, ("tier3", "nat_sub"): 2},
    # Spec §9.7.3.  A loop's measure is guarded by the loop's own test, so
    # a bound below its index is proved harmless rather than refuted.
    # #1731: a byte is read by the library's `vera_byte_at`; a condition that
    # calls it is not one the verifier reads, so three subtractions it guards
    # moved from proved to checked at run time.
    "md_parse": {("verified", "requires"): 59, ("verified", "ensures"): 59,
                 ("verified", "call_pre"): 7, ("verified", "index_bounds"): 8,
                 ("verified", "int_overflow"): 62,
                 ("verified", "nat_sub"): 6, ("verified", "refine_bind"): 35,
                 # #509: each `string_slice` call requires its positions on
                 # character boundaries, a clause checked at run time (E532):
                 # 8 calls' preconditions checked at run time become 25, less
                 # the one in the reader of a byte.
                 ("tier3", "call_pre"): 27, ("tier3", "decreases"): 24,
                 ("tier3", "index_bounds"): 1, ("tier3", "int_overflow"): 83,
                 # Each frame the two parse walks push is bound before its
                 # append (21 proved and 12 checked at run time while the
                 # frame was written inside the append, which checked the
                 # whole stack): its fields are judged where it is bound.
                 # #2137: `mp_cells` takes 1 from `string_length` of a slot
                 # under a condition that reads the same call as greater than
                 # a `Nat`, so that binding is proved.
                 ("verified", "nat_bind"): 22, ("tier3", "nat_bind"): 3,
                 ("tier3", "nat_sub"): 11,
                 ("tier3", "refine_bind"): 31},
    "md_render": {("verified", "requires"): 31, ("verified", "ensures"): 31,
                  ("verified", "index_bounds"): 1, ("verified", "int_overflow"): 28,
                  ("verified", "nat_bind"): 9, ("verified", "nat_sub"): 1,
                  # #509: one `string_slice` boundary clause, checked at run
                  # time (E532): 5 -> 6.
                  ("verified", "refine_bind"): 88, ("tier3", "call_pre"): 9,
                  ("tier3", "decreases"): 9, ("tier3", "index_bounds"): 8,
                  ("tier3", "int_overflow"): 16, ("tier3", "nat_bind"): 1,
                  ("tier3", "nat_sub"): 1, ("tier3", "refine_bind"): 40},
    # The two walks: each frame's fields read from the log by index.
    **{name: {("verified", "requires"): 2, ("verified", "ensures"): 2,
              ("verified", "int_overflow"): overflow, ("verified", "nat_bind"): 3,
              ("verified", "refine_bind"): 3, ("tier3", "decreases"): 1,
              ("tier3", "index_bounds"): 2, ("tier3", "call_pre"): 1, ("tier3", "int_overflow"): 2}
       for name, overflow in (("md_has_heading", 10),
                              ("md_extract_code_blocks", 11))},
    # The string functions #509 wrote in Vera.  `string_is_char_boundary`
    # reads a byte through `string_char_code`, whose index domain is checked
    # at run time; `string_chars`' two helpers walk the text by a measure
    # the verifier leaves to the run, and cut it with `string_slice`.
    "string_is_char_boundary": {("verified", "requires"): 1,
                                ("verified", "ensures"): 1, ("tier3", "call_pre"): 1},
    "string_chars": {("verified", "requires"): 2, ("verified", "ensures"): 2,
                     ("verified", "int_overflow"): 1, ("tier3", "call_pre"): 1,
                     ("tier3", "decreases"): 1, ("tier3", "nat_sub"): 1},
    # #1731: the work stack's cell json_parse and json_stringify share, a
    # function in the library's reserved namespace (spec section 9.1.2).
    "vera_json_cell": {("verified", "requires"): 1, ("verified", "ensures"): 1},
    # #1731: the read of a work stack's frame the walks of the Markdown and
    # HTML files share, counted over its instances: its index is in bounds
    # by its `requires`, which each caller's `call_pre` checks at run time,
    # and each `Nat` field of the frame it returns is checked there.
    "vera_frame": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                   ("verified", "int_overflow"): 1, ("tier3", "index_bounds"): 1,
                   ("tier3", "refine_bind"): 22},
    # #1731: the byte at a position and a code point's UTF-8, which the
    # library's parsers share.
    "vera_byte_at": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                     ("tier3", "call_pre"): 1},
    "vera_utf8": {("verified", "requires"): 2, ("verified", "ensures"): 2,
                  ("verified", "div_zero"): 12, ("verified", "int_overflow"): 9},
    # #1731: the HTML parser and the three readers (spec §9.7.4) and the
    # library's own functions they share.  A walk's measure is a step budget,
    # and a byte loop's the bytes left, which the verifier cannot bound, so every `decreases` is checked where it runs;
    # a step or a frame is read from its log by an index the log's length
    # does not bound, so each read is checked too.  `html_to_string`'s own
    # `requires`, `vera_html_writable` of its argument, is checked at run
    # time, where its callers' calls are; each `string_slice` and
    # `string_char_code` call of the selector's reader checks its position.
    "html_to_string": {("verified", "requires"): 4, ("verified", "ensures"): 5,
                       ("tier3", "requires"): 1, ("tier3", "decreases"): 2,
                       ("verified", "index_bounds"): 2, ("tier3", "index_bounds"): 1,
                       ("verified", "int_overflow"): 4},
    "html_text": {("verified", "requires"): 2, ("verified", "ensures"): 2,
                  ("tier3", "decreases"): 1, ("tier3", "index_bounds"): 1,
                  ("verified", "int_overflow"): 3},
    "html_query": {("verified", "requires"): 8, ("verified", "ensures"): 8,
                   ("verified", "index_bounds"): 1, ("verified", "int_overflow"): 6,
                   ("verified", "nat_bind"): 1, ("verified", "refine_bind"): 1,
                   ("tier3", "call_pre"): 4, ("tier3", "decreases"): 3,
                   ("tier3", "index_bounds"): 1, ("tier3", "nat_sub"): 2,
                   ("tier3", "refine_bind"): 1},
    "vera_html_step": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                       ("tier3", "index_bounds"): 1, ("verified", "int_overflow"): 2,
                       ("tier3", "refine_bind"): 1},
    "vera_html_walk": {("verified", "requires"): 3, ("verified", "ensures"): 3,
                       ("verified", "int_overflow"): 3, ("verified", "nat_bind"): 2,
                       ("verified", "refine_bind"): 3, ("tier3", "decreases"): 1,
                       ("tier3", "index_bounds"): 1, ("tier3", "call_pre"): 1, ("tier3", "int_overflow"): 1},
    "vera_html_writable": {("verified", "requires"): 8, ("verified", "ensures"): 8,
                           ("verified", "index_bounds"): 1,
                           ("verified", "int_overflow"): 6, ("tier3", "decreases"): 3,
                           ("tier3", "index_bounds"): 2},
    "html_parse": {("verified", "requires"): 32, ("verified", "ensures"): 32,
                   ("verified", "call_pre"): 3, ("verified", "div_zero"): 1,
                   ("verified", "int_overflow"): 24, ("verified", "nat_bind"): 4,
                   ("verified", "nat_sub"): 2, ("verified", "refine_bind"): 27,
                   ("tier3", "call_pre"): 12, ("tier3", "decreases"): 8,
                   ("tier3", "index_bounds"): 2, ("tier3", "int_overflow"): 43,
                   ("tier3", "nat_bind"): 1, ("tier3", "nat_sub"): 6,
                   ("tier3", "refine_bind"): 8},
    "vera_html_char": {("verified", "requires"): 2, ("verified", "ensures"): 2,
                       ("verified", "div_zero"): 3, ("verified", "int_overflow"): 1,
                       ("tier3", "call_pre"): 2, ("tier3", "decreases"): 1,
                       ("tier3", "int_overflow"): 1},
    "vera_html_class": {("verified", "requires"): 1, ("verified", "ensures"): 1},
    "vera_html_comment_end": {("verified", "requires"): 2, ("verified", "ensures"): 2,
                              ("verified", "int_overflow"): 1,
                              ("tier3", "decreases"): 1, ("tier3", "nat_sub"): 1,
                              ("tier3", "refine_bind"): 2},
    "vera_html_content": {("verified", "requires"): 1, ("verified", "ensures"): 1},
    "vera_html_end": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                      ("verified", "int_overflow"): 1, ("tier3", "decreases"): 1,
                      ("tier3", "nat_sub"): 1},
    "vera_html_held": {("verified", "requires"): 4, ("verified", "ensures"): 4,
                       ("verified", "int_overflow"): 5,
                       ("verified", "nat_bind"): 1, ("tier3", "decreases"): 2,
                       ("tier3", "int_overflow"): 3, ("tier3", "nat_sub"): 2,
                       ("tier3", "refine_bind"): 2},
    "vera_html_kept": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                       ("verified", "index_bounds"): 1,
                       ("verified", "int_overflow"): 2},
    "vera_html_opens": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                        ("tier3", "int_overflow"): 1},
    "vera_html_span": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                       ("verified", "int_overflow"): 1, ("tier3", "call_pre"): 1,
                       ("tier3", "decreases"): 1, ("tier3", "nat_sub"): 1},
    "vera_html_spells": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                         ("verified", "int_overflow"): 2, ("tier3", "call_pre"): 1,
                         ("tier3", "decreases"): 1, ("tier3", "int_overflow"): 1,
                         ("tier3", "nat_sub"): 1},
    "vera_html_tag_at": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                         ("tier3", "int_overflow"): 1},
    "vera_html_in": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                     ("verified", "div_zero"): 7},
    "vera_html_lost": {("verified", "requires"): 1, ("verified", "ensures"): 1},
    "vera_html_refers": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                         ("tier3", "int_overflow"): 1},
    "vera_html_within": {("verified", "requires"): 2, ("verified", "ensures"): 2,
                         ("verified", "div_zero"): 1, ("verified", "int_overflow"): 1,
                         ("tier3", "int_overflow"): 1},
    # `url_decode`'s decoder reads its bytes through `string_char_code`,
    # three reads whose index domain is checked at run time; its measure is
    # left to the run here, as every library measure is.
    "url_decode": {("verified", "requires"): 3, ("verified", "ensures"): 3,
                   ("tier3", "call_pre"): 3, ("tier3", "decreases"): 1,
                   ("verified", "int_overflow"): 8, ("verified", "nat_sub"): 2},
    # #1502: `random_int` and its helpers.  Each redraw loop's fuel is a `Nat`
    # the verifier cannot bound, so its `decreases` is checked where it runs.
    "random_int": {("verified", "requires"): 4, ("verified", "ensures"): 4,
                   ("tier3", "decreases"): 2, ("verified", "call_pre"): 4,
                   ("verified", "int_overflow"): 9, ("verified", "nat_bind"): 5,
                   ("verified", "div_zero"): 1, ("verified", "nat_sub"): 1},
    "random_float": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                     ("verified", "div_zero"): 1},
    "random_bool": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                    ("verified", "div_zero"): 1},
    # #1731: the two reads.  A read loop's fuel is a `Nat` the
    # verifier cannot bound, so its `decreases` is checked where it runs.
    "io_read_line": {("verified", "requires"): 3, ("verified", "ensures"): 3,
                     ("tier3", "decreases"): 1, ("verified", "int_overflow"): 1,
                     ("verified", "nat_bind"): 1},
    "io_read_char": {("verified", "requires"): 3, ("verified", "ensures"): 3,
                     ("tier3", "decreases"): 1, ("verified", "int_overflow"): 2,
                     ("verified", "nat_bind"): 2},
    # #1731: the maths functions, FDLIBM 5.3 (spec section 9.6.10), and the
    # library-private functions two or more of them share.  Every Tier 3
    # record but three is on `__kernel_rem_pio2`'s path (`vera_krp` and the
    # functions it calls), whose loops and array sizes the verifier cannot
    # bound, so they are checked where they run.
    **{name: {("verified", "requires"): 1, ("verified", "ensures"): 1}
       for name in ('vera_asin_ratio', 'vera_floor_small', 'vera_huge', 'vera_tiny', 'vera_trunc_small')},
    "acos": {("verified", "div_zero"): 1, ("verified", "ensures"): 1, ("verified", "requires"): 1},
    "asin": {("verified", "div_zero"): 1, ("verified", "ensures"): 2, ("verified", "requires"): 2},
    "atan": {("verified", "div_zero"): 1, ("verified", "ensures"): 5, ("verified", "requires"): 5},
    "atan2": {("tier3", "int_overflow"): 1, ("verified", "call_pre"): 1, ("verified", "div_zero"): 3, ("verified", "ensures"): 3, ("verified", "int_overflow"): 2, ("verified", "requires"): 3},
    "cos": {("verified", "div_zero"): 1, ("verified", "ensures"): 1, ("verified", "requires"): 1},
    "log": {("verified", "call_pre"): 3, ("verified", "div_zero"): 5, ("verified", "ensures"): 4, ("verified", "int_overflow"): 7, ("verified", "requires"): 4},
    "log10": {("verified", "call_pre"): 2, ("verified", "div_zero"): 3, ("verified", "ensures"): 3, ("verified", "int_overflow"): 6, ("verified", "requires"): 3},
    "log2": {("verified", "call_pre"): 2, ("verified", "div_zero"): 2, ("verified", "ensures"): 2, ("verified", "int_overflow"): 4, ("verified", "requires"): 2},
    "sin": {("verified", "div_zero"): 1, ("verified", "ensures"): 1, ("verified", "requires"): 1},
    "tan": {("verified", "div_zero"): 1, ("verified", "ensures"): 1, ("verified", "requires"): 1},
    "vera_from_words": {("verified", "div_zero"): 2, ("verified", "ensures"): 1, ("verified", "int_overflow"): 3, ("verified", "requires"): 1},
    "vera_high_word": {("verified", "div_zero"): 1, ("verified", "ensures"): 1, ("verified", "requires"): 1},
    "vera_int_small": {("verified", "div_zero"): 1, ("verified", "ensures"): 1, ("verified", "int_overflow"): 1, ("verified", "requires"): 1},
    "vera_k_cos": {("verified", "div_zero"): 1, ("verified", "ensures"): 1, ("verified", "int_overflow"): 1, ("verified", "requires"): 1},
    "vera_k_sin": {("verified", "div_zero"): 1, ("verified", "ensures"): 1, ("verified", "requires"): 1},
    "vera_k_tan": {("verified", "div_zero"): 1, ("verified", "ensures"): 3, ("verified", "requires"): 3},
    "vera_krp": {("tier3", "call_pre"): 1, ("verified", "div_zero"): 1, ("verified", "ensures"): 1, ("verified", "int_overflow"): 4, ("verified", "requires"): 1},
    "vera_krp_chop_zero": {("tier3", "call_pre"): 2, ("tier3", "decreases"): 1, ("tier3", "int_overflow"): 1, ("verified", "ensures"): 1, ("verified", "int_overflow"): 5, ("verified", "requires"): 1},
    "vera_krp_complement": {("tier3", "call_pre"): 3, ("tier3", "decreases"): 1, ("tier3", "int_overflow"): 3, ("verified", "ensures"): 1, ("verified", "int_overflow"): 6, ("verified", "requires"): 1},
    "vera_krp_convert": {("tier3", "call_pre"): 5, ("verified", "div_zero"): 1, ("verified", "ensures"): 1, ("verified", "int_overflow"): 2, ("verified", "requires"): 1},
    "vera_krp_distill": {("tier3", "call_pre"): 2, ("tier3", "decreases"): 1, ("verified", "ensures"): 1, ("verified", "int_overflow"): 3, ("verified", "requires"): 1},
    "vera_krp_fq": {("tier3", "call_pre"): 1, ("verified", "ensures"): 1, ("verified", "int_overflow"): 1, ("verified", "requires"): 1},
    "vera_krp_fq_sum": {("tier3", "call_pre"): 1, ("tier3", "decreases"): 1, ("tier3", "int_overflow"): 1, ("verified", "ensures"): 2, ("verified", "int_overflow"): 3, ("verified", "requires"): 2},
    "vera_krp_get": {("verified", "ensures"): 1, ("verified", "index_bounds"): 1, ("verified", "requires"): 1},
    "vera_krp_iget": {("verified", "div_zero"): 1, ("verified", "ensures"): 1, ("verified", "index_bounds"): 1, ("verified", "requires"): 1},
    "vera_krp_needed": {("tier3", "call_pre"): 1, ("tier3", "decreases"): 1, ("tier3", "ensures"): 1, ("tier3", "int_overflow"): 1, ("verified", "int_overflow"): 3, ("verified", "requires"): 1},
    "vera_krp_q": {("verified", "ensures"): 3, ("verified", "int_overflow"): 2, ("verified", "requires"): 3},
    "vera_krp_qs": {("tier3", "call_pre"): 1, ("tier3", "decreases"): 1, ("verified", "ensures"): 1, ("verified", "int_overflow"): 2, ("verified", "requires"): 1},
    "vera_krp_round": {("tier3", "call_pre"): 14, ("tier3", "decreases"): 1, ("tier3", "int_overflow"): 3, ("verified", "call_pre"): 4, ("verified", "div_zero"): 5, ("verified", "ensures"): 5, ("verified", "int_overflow"): 17, ("verified", "requires"): 5},
    "vera_krp_set_last": {("verified", "ensures"): 1, ("verified", "int_overflow"): 1, ("verified", "requires"): 1},
    "vera_krp_sum_down": {("tier3", "call_pre"): 2, ("tier3", "decreases"): 1, ("verified", "ensures"): 1, ("verified", "int_overflow"): 2, ("verified", "requires"): 1},
    "vera_krp_sum_up": {("tier3", "call_pre"): 2, ("tier3", "decreases"): 1, ("tier3", "int_overflow"): 1, ("verified", "ensures"): 1, ("verified", "int_overflow"): 2, ("verified", "requires"): 1},
    "vera_krp_zero_above": {("tier3", "call_pre"): 1, ("tier3", "decreases"): 1, ("verified", "ensures"): 1, ("verified", "int_overflow"): 1, ("verified", "requires"): 1},
    "vera_low_word": {("verified", "div_zero"): 1, ("verified", "ensures"): 1, ("verified", "requires"): 1},
    "vera_rem_pio2": {("tier3", "call_pre"): 1, ("tier3", "int_overflow"): 1, ("verified", "div_zero"): 14, ("verified", "ensures"): 5, ("verified", "int_overflow"): 7, ("verified", "requires"): 5},
    "vera_scalbn": {("tier3", "call_pre"): 2, ("verified", "div_zero"): 7, ("verified", "ensures"): 2, ("verified", "int_overflow"): 9, ("verified", "requires"): 2},
    "vera_trig_finish": {("verified", "div_zero"): 2, ("verified", "ensures"): 1, ("verified", "int_overflow"): 2, ("verified", "requires"): 1},
    # #1731: the natural numbers of any length and `Decimal` over them (spec
    # section 9.7.2).  A loop over a number's limbs counts down from the
    # array's length, which the verifier does not bound, so its measure is
    # checked where it runs, as are a limb read's narrowing to a `Nat` below
    # the limb's bound and the sums of two exponents.
    "decimal_abs": {("verified", "ensures"): 1, ("verified", "requires"): 1},
    "decimal_add": {("verified", "ensures"): 1, ("verified", "requires"): 1},
    "decimal_compare": {("verified", "ensures"): 2, ("verified", "requires"): 2},
    "decimal_div": {("tier3", "call_pre"): 1, ("tier3", "int_overflow"): 9, ("tier3", "nat_bind"): 1, ("tier3", "nat_sub"): 1, ("verified", "ensures"): 2, ("verified", "requires"): 2},
    "decimal_eq": {("verified", "ensures"): 1, ("verified", "requires"): 1},
    "decimal_from_float": {("tier3", "int_overflow"): 1, ("verified", "ensures"): 1, ("verified", "requires"): 1},
    "decimal_from_int": {("verified", "ensures"): 1, ("verified", "requires"): 1},
    "decimal_from_string": {("tier3", "call_pre"): 4, ("tier3", "decreases"): 4, ("tier3", "int_overflow"): 7, ("tier3", "nat_bind"): 1, ("verified", "ensures"): 7, ("verified", "int_overflow"): 10, ("verified", "nat_bind"): 4, ("verified", "nat_sub"): 1, ("verified", "requires"): 7},
    "decimal_mul": {("tier3", "int_overflow"): 1, ("verified", "ensures"): 1, ("verified", "requires"): 1},
    "decimal_neg": {("verified", "ensures"): 1, ("verified", "requires"): 1},
    "decimal_round": {("tier3", "call_pre"): 1, ("tier3", "int_overflow"): 5, ("verified", "call_pre"): 1, ("verified", "ensures"): 2, ("verified", "nat_bind"): 1, ("verified", "requires"): 2},
    "decimal_sub": {("verified", "ensures"): 1, ("verified", "requires"): 1},
    "decimal_to_float": {("verified", "ensures"): 1, ("verified", "requires"): 1},
    "decimal_to_string": {("tier3", "call_pre"): 5, ("tier3", "int_overflow"): 2, ("verified", "ensures"): 1, ("verified", "int_overflow"): 1, ("verified", "nat_bind"): 3, ("verified", "requires"): 1},
    "vera_decimal_adjusted": {("tier3", "int_overflow"): 2, ("verified", "ensures"): 1, ("verified", "requires"): 1},
    "vera_decimal_coefficient": {("verified", "ensures"): 1, ("verified", "requires"): 1},
    "vera_decimal_digits": {("verified", "ensures"): 1, ("verified", "requires"): 1},
    "vera_decimal_drop": {("tier3", "call_pre"): 1, ("tier3", "div_zero"): 1, ("tier3", "nat_bind"): 1, ("verified", "div_zero"): 3, ("verified", "ensures"): 1, ("verified", "int_overflow"): 2, ("verified", "requires"): 1},
    "vera_decimal_exponent": {("verified", "ensures"): 1, ("verified", "requires"): 1},
    "vera_decimal_in_range": {("verified", "ensures"): 1, ("verified", "requires"): 1},
    "vera_decimal_make": {("tier3", "call_pre"): 1, ("verified", "ensures"): 1, ("verified", "requires"): 1},
    "vera_decimal_negative": {("verified", "ensures"): 1, ("verified", "requires"): 1},
    "vera_decimal_sign": {("verified", "ensures"): 1, ("verified", "requires"): 1},
    "vera_decimal_written_at": {("tier3", "int_overflow"): 1, ("tier3", "nat_bind"): 1, ("verified", "ensures"): 1, ("verified", "requires"): 1},
    "vera_nat_add": {("tier3", "decreases"): 1, ("tier3", "int_overflow"): 2, ("verified", "div_zero"): 2, ("verified", "ensures"): 2, ("verified", "int_overflow"): 1, ("verified", "nat_bind"): 3, ("verified", "requires"): 2},
    "vera_nat_compare": {("tier3", "decreases"): 1, ("tier3", "nat_bind"): 2, ("verified", "ensures"): 2, ("verified", "int_overflow"): 3, ("verified", "nat_bind"): 2, ("verified", "requires"): 2},
    "vera_nat_digits": {("tier3", "decreases"): 1, ("tier3", "int_overflow"): 2, ("verified", "div_zero"): 1, ("verified", "ensures"): 2, ("verified", "int_overflow"): 2, ("verified", "nat_bind"): 1, ("verified", "requires"): 2},
    "vera_nat_divide": {("tier3", "call_pre"): 3, ("tier3", "decreases"): 2, ("tier3", "div_zero"): 1, ("tier3", "int_overflow"): 3, ("tier3", "nat_bind"): 3, ("tier3", "refine_bind"): 1, ("verified", "div_zero"): 1, ("verified", "ensures"): 3, ("verified", "int_overflow"): 7, ("verified", "nat_bind"): 4, ("verified", "requires"): 3},
    "vera_nat_divide_small": {("tier3", "decreases"): 1, ("tier3", "int_overflow"): 2, ("tier3", "nat_bind"): 1, ("verified", "call_pre"): 2, ("verified", "div_zero"): 2, ("verified", "ensures"): 2, ("verified", "int_overflow"): 2, ("verified", "nat_bind"): 2, ("verified", "requires"): 2},
    "vera_nat_drop": {("tier3", "call_pre"): 2, ("verified", "div_zero"): 4, ("verified", "ensures"): 1, ("verified", "requires"): 1},
    "vera_nat_limb": {("verified", "ensures"): 1, ("verified", "index_bounds"): 1, ("verified", "requires"): 1},
    "vera_nat_multiply": {("tier3", "decreases"): 2, ("tier3", "int_overflow"): 4, ("tier3", "nat_bind"): 1, ("tier3", "refine_bind"): 2, ("verified", "div_zero"): 4, ("verified", "ensures"): 3, ("verified", "int_overflow"): 7, ("verified", "nat_bind"): 5, ("verified", "nat_sub"): 1, ("verified", "requires"): 3},
    "vera_nat_power_of_ten": {("verified", "ensures"): 1, ("verified", "requires"): 1},
    "vera_nat_read": {("tier3", "call_pre"): 1, ("tier3", "decreases"): 1, ("verified", "ensures"): 2, ("verified", "int_overflow"): 1, ("verified", "nat_bind"): 1, ("verified", "requires"): 2},
    "vera_nat_scale": {("tier3", "decreases"): 1, ("tier3", "int_overflow"): 2, ("tier3", "nat_bind"): 1, ("verified", "div_zero"): 2, ("verified", "ensures"): 2, ("verified", "int_overflow"): 1, ("verified", "nat_bind"): 2, ("verified", "requires"): 2},
    "vera_nat_shift": {("tier3", "call_pre"): 2, ("tier3", "decreases"): 1, ("verified", "div_zero"): 5, ("verified", "ensures"): 2, ("verified", "requires"): 2},
    "vera_nat_subtract": {("tier3", "decreases"): 1, ("tier3", "int_overflow"): 2, ("tier3", "nat_bind"): 2, ("verified", "div_zero"): 1, ("verified", "ensures"): 2, ("verified", "int_overflow"): 1, ("verified", "nat_bind"): 2, ("verified", "nat_sub"): 1, ("verified", "requires"): 2},
    "vera_nat_text": {("tier3", "decreases"): 1, ("tier3", "nat_bind"): 1, ("verified", "call_pre"): 1, ("verified", "ensures"): 2, ("verified", "int_overflow"): 3, ("verified", "nat_bind"): 2, ("verified", "requires"): 2},
    "vera_nat_top": {("verified", "ensures"): 1, ("verified", "index_bounds"): 1, ("verified", "int_overflow"): 1, ("verified", "requires"): 1},
    "vera_nat_trailing_zeros": {("tier3", "decreases"): 2, ("tier3", "int_overflow"): 4, ("verified", "div_zero"): 2, ("verified", "ensures"): 3, ("verified", "int_overflow"): 1, ("verified", "nat_bind"): 2, ("verified", "requires"): 3},
    "vera_nat_trim": {("tier3", "decreases"): 1, ("tier3", "nat_bind"): 1, ("verified", "ensures"): 2, ("verified", "int_overflow"): 2, ("verified", "nat_bind"): 2, ("verified", "requires"): 2},
    # #509: the text functions, and what they share.  Every loop's measure is
    # the bytes left, which the verifier leaves to the run, as it does the
    # boundaries of each `string_slice` and what a table's digits add up to.
    # The predicates, and the tables, which are constants, have nothing to
    # check.
    **{name: {("verified", "requires"): 1, ("verified", "ensures"): 1} for name in (
        "vera_alphabetic", "vera_ascii_case", "vera_case_classes",
        "vera_case_ignorable", "vera_case_of", "vera_grapheme_classes",
        "vera_is_alpha", "vera_is_digit", "vera_is_space",
        "vera_lower_rows", "vera_lower_text", "vera_nd", "vera_title_rows",
        "vera_title_text", "vera_upper_rows", "vera_upper_text")},
    "string_capitalize": {("verified", "requires"): 2, ("verified", "ensures"): 2,
                          ("tier3", "call_pre"): 2},
    "string_graphemes": {("verified", "requires"): 6, ("verified", "ensures"): 6,
                         ("verified", "div_zero"): 7, ("verified", "int_overflow"): 5,
                         ("tier3", "call_pre"): 2, ("tier3", "decreases"): 1,
                         ("tier3", "int_overflow"): 1, ("tier3", "nat_sub"): 1},
    "string_is_lower": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                        ("verified", "div_zero"): 1},
    "string_strip": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                     ("tier3", "call_pre"): 1},
    "string_trim_end": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                        ("tier3", "call_pre"): 1},
    "string_trim_start": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                          ("tier3", "call_pre"): 1},
    "string_upper": {("verified", "requires"): 2, ("verified", "ensures"): 2,
                     ("verified", "int_overflow"): 1, ("tier3", "call_pre"): 2,
                     ("tier3", "decreases"): 1, ("tier3", "nat_sub"): 1},
    "string_words": {("verified", "requires"): 2, ("verified", "ensures"): 2,
                     ("tier3", "call_pre"): 1, ("tier3", "decreases"): 1,
                     ("tier3", "int_overflow"): 2},
    "vera_ascii_end": {("verified", "requires"): 1, ("tier3", "ensures"): 1,
                       ("tier3", "decreases"): 1, ("tier3", "int_overflow"): 3},
    "vera_ascii_lower": {("verified", "requires"): 2, ("verified", "ensures"): 2,
                         ("verified", "int_overflow"): 1, ("tier3", "decreases"): 1,
                         ("tier3", "int_overflow"): 1, ("tier3", "nat_sub"): 1},
    "vera_ascii_upper": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                         ("tier3", "int_overflow"): 1},
    "vera_char_end": {("verified", "requires"): 1, ("tier3", "ensures"): 1,
                      ("tier3", "decreases"): 1, ("tier3", "int_overflow"): 3},
    "vera_char_start": {("verified", "requires"): 1, ("verified", "int_overflow"): 3,
                        ("verified", "nat_bind"): 2, ("tier3", "ensures"): 1,
                        ("tier3", "decreases"): 1, ("tier3", "nat_bind"): 1},
    "vera_class_in": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                      ("tier3", "call_pre"): 1, ("tier3", "int_overflow"): 2,
                      ("tier3", "nat_bind"): 1},
    "vera_code_point": {("verified", "requires"): 2, ("verified", "ensures"): 2,
                        ("verified", "div_zero"): 5, ("verified", "int_overflow"): 3,
                        ("verified", "nat_bind"): 1, ("tier3", "decreases"): 1,
                        ("tier3", "int_overflow"): 4},
    "vera_digit": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                   ("verified", "div_zero"): 1, ("tier3", "int_overflow"): 1},
    "vera_digits_end": {("verified", "requires"): 1,
                        ("verified", "int_overflow"): 1, ("tier3", "ensures"): 1,
                        ("tier3", "decreases"): 1, ("tier3", "nat_sub"): 1},
    "vera_every": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                   ("verified", "int_overflow"): 1, ("tier3", "decreases"): 1,
                   ("tier3", "nat_sub"): 1},
    "vera_in_set": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                    ("verified", "div_zero"): 1, ("tier3", "call_pre"): 1},
    "vera_lower_from": {("verified", "requires"): 5, ("verified", "ensures"): 5,
                        ("verified", "int_overflow"): 2, ("tier3", "call_pre"): 2,
                        ("tier3", "decreases"): 3, ("tier3", "nat_sub"): 2},
    "vera_mapped": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                    ("verified", "div_zero"): 1, ("verified", "int_overflow"): 1,
                    ("verified", "nat_bind"): 1, ("verified", "nat_sub"): 2,
                    ("tier3", "call_pre"): 2, ("tier3", "int_overflow"): 5},
    "vera_number": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                    ("tier3", "int_overflow"): 9},
    "vera_rows_to": {("verified", "requires"): 2, ("verified", "ensures"): 2,
                     ("verified", "call_pre"): 3, ("verified", "div_zero"): 2,
                     ("verified", "int_overflow"): 1, ("verified", "nat_sub"): 1,
                     ("tier3", "decreases"): 1, ("tier3", "int_overflow"): 2},
    "vera_space_edge": {("verified", "requires"): 1, ("verified", "int_overflow"): 1,
                        ("tier3", "ensures"): 1, ("tier3", "decreases"): 1,
                        ("tier3", "nat_sub"): 1},
    "vera_text_end": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                      ("tier3", "decreases"): 1},
    "vera_upper_char": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                        ("tier3", "call_pre"): 1},
    # The regular expressions (#1731): the readers and the search are loops over
    # positions, whose sums and measures the verifier leaves to the run.
    "regex_find": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                   ("tier3", "call_pre"): 1},
    "regex_find_all": {("verified", "requires"): 3, ("verified", "ensures"): 3,
                       ("tier3", "call_pre"): 1, ("tier3", "decreases"): 1,
                       ("tier3", "int_overflow"): 1},
    "regex_match": {("verified", "requires"): 1, ("verified", "ensures"): 1},
    "regex_replace": {("verified", "requires"): 2, ("verified", "ensures"): 2,
                      ("verified", "int_overflow"): 2, ("tier3", "call_pre"): 4,
                      ("tier3", "decreases"): 1, ("tier3", "index_bounds"): 1,
                      ("tier3", "int_overflow"): 3},
    "vera_regex_class": {("verified", "requires"): 9, ("verified", "ensures"): 5,
                         ("tier3", "ensures"): 4, ("tier3", "call_pre"): 3,
                         ("tier3", "decreases"): 1, ("tier3", "int_overflow"): 17,
                         ("tier3", "nat_sub"): 1},
    "vera_regex_count": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                         ("verified", "div_zero"): 1, ("verified", "int_overflow"): 3,
                         ("verified", "nat_sub"): 1, ("tier3", "call_pre"): 1,
                         ("tier3", "decreases"): 1},
    "vera_regex_counts": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                          ("verified", "int_overflow"): 3, ("tier3", "call_pre"): 2,
                          ("tier3", "int_overflow"): 3, ("tier3", "nat_bind"): 1,
                          ("tier3", "refine_bind"): 1},
    "vera_regex_empty_alternative": {("verified", "requires"): 1,
                                     ("verified", "ensures"): 1},
    "vera_regex_ended": {("verified", "requires"): 1, ("verified", "ensures"): 1},
    "vera_regex_escape": {("verified", "requires"): 2, ("verified", "ensures"): 2,
                          ("tier3", "call_pre"): 1, ("tier3", "int_overflow"): 3},
    "vera_regex_group": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                         ("tier3", "int_overflow"): 1},
    "vera_regex_in": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                      ("verified", "index_bounds"): 2,
                      ("verified", "int_overflow"): 3, ("tier3", "decreases"): 1,
                      ("tier3", "int_overflow"): 1},
    "vera_regex_is_nothing": {("verified", "requires"): 1,
                              ("verified", "ensures"): 1},
    "vera_regex_join": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                        ("verified", "nat_bind"): 1, ("tier3", "int_overflow"): 3},
    "vera_regex_most": {("verified", "requires"): 1, ("verified", "ensures"): 1},
    "vera_regex_nothing": {("verified", "requires"): 1, ("verified", "ensures"): 1},
    "vera_regex_one": {("verified", "requires"): 1, ("verified", "ensures"): 1},
    "vera_regex_parts": {("verified", "requires"): 2, ("verified", "ensures"): 2,
                         ("verified", "int_overflow"): 5, ("verified", "nat_bind"): 1,
                         ("tier3", "call_pre"): 3, ("tier3", "decreases"): 1,
                         ("tier3", "int_overflow"): 5, ("tier3", "nat_bind"): 1,
                         ("tier3", "nat_sub"): 1},
    "vera_regex_piece": {("verified", "requires"): 1, ("tier3", "ensures"): 1,
                         ("tier3", "call_pre"): 1, ("tier3", "int_overflow"): 5},
    "vera_regex_program": {("verified", "requires"): 4, ("verified", "ensures"): 4,
                           ("verified", "int_overflow"): 2,
                           ("verified", "nat_bind"): 2, ("tier3", "assert"): 1,
                           ("tier3", "decreases"): 1, ("tier3", "int_overflow"): 21,
                           ("tier3", "nat_bind"): 6},
    "vera_regex_quantifier": {("verified", "requires"): 4, ("verified", "ensures"): 4,
                              ("verified", "int_overflow"): 1,
                              ("tier3", "call_pre"): 1, ("tier3", "int_overflow"): 2,
                              ("tier3", "nat_bind"): 1},
    "vera_regex_quantifier_end": {("verified", "requires"): 1,
                                  ("tier3", "ensures"): 1,
                                  ("tier3", "int_overflow"): 5},
    "vera_regex_reach": {("verified", "requires"): 2, ("verified", "ensures"): 2,
                         ("verified", "int_overflow"): 1, ("tier3", "decreases"): 2,
                         ("tier3", "index_bounds"): 1, ("tier3", "int_overflow"): 15,
                         ("tier3", "nat_bind"): 1},
    "vera_regex_read": {("verified", "requires"): 3, ("verified", "ensures"): 3,
                        ("tier3", "decreases"): 1, ("tier3", "int_overflow"): 7,
                        ("tier3", "nat_sub"): 1},
    "vera_regex_saved": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                         ("verified", "index_bounds"): 1},
    "vera_regex_says": {("verified", "requires"): 1, ("verified", "ensures"): 1},
    "vera_regex_search": {("verified", "requires"): 5, ("verified", "ensures"): 5,
                          ("verified", "int_overflow"): 6,
                          ("verified", "nat_bind"): 1, ("verified", "refine_bind"): 2,
                          ("tier3", "decreases"): 2, ("tier3", "index_bounds"): 1,
                          ("tier3", "int_overflow"): 3, ("tier3", "nat_sub"): 1},
    "vera_regex_shorthand": {("verified", "requires"): 2, ("verified", "ensures"): 2,
                             ("verified", "index_bounds"): 3,
                             ("verified", "int_overflow"): 4,
                             ("verified", "nat_bind"): 1, ("tier3", "decreases"): 1,
                             ("tier3", "int_overflow"): 2, ("tier3", "nat_bind"): 1},
    "vera_regex_size": {("verified", "requires"): 1, ("verified", "ensures"): 1},
    "vera_regex_takes": {("verified", "requires"): 1, ("verified", "ensures"): 1},
    "vera_regex_times": {("verified", "requires"): 1, ("verified", "ensures"): 1,
                         ("verified", "div_zero"): 1, ("tier3", "int_overflow"): 15,
                         ("tier3", "nat_sub"): 1},
    "vera_regex_unclosed": {("verified", "requires"): 1, ("verified", "ensures"): 1},
}


def _probe() -> str:
    """A program that reaches every library function, each from its own
    public function."""
    return "\n".join([_HELPERS, _OK_FOUR, *(
        f"public fn use_{name}(@Unit -> @Int)\n{_head_of(name)}"
        f"{{\n  {expr}\n}}\n"
        for name, (expr, _digest) in sorted(USES.items()))])


def _helper_owners(verified: pipeline.LibraryVerified) -> dict[str, str]:
    """The library function each of the library's `where` helpers belongs
    to, by the name its obligations carry (the helper's own)."""
    owners: dict[str, str] = {}

    def walk(decl: ast.FnDecl, top: str) -> None:
        for helper in decl.where_fns or ():
            owners[helper.name.rpartition("$where$")[2]] = top
            walk(helper, top)

    for tld in verified.typed.prelude:
        if isinstance(tld.decl, ast.FnDecl):
            walk(tld.decl, tld.decl.name)
    return owners


@functools.cache
def _library_verification() -> tuple[
        dict[str, collections.Counter[tuple[str, str]]],
        pipeline.LibraryVerified]:
    """The library's records under the probe, counted by function."""
    verified = pipeline.verify_library(_probe(), file="probe.vera")
    owner = _helper_owners(verified)
    totals: dict[str, collections.Counter[tuple[str, str]]] = {}
    for record in verified.result.obligations[verified.program_records:]:
        base = owner.get(record.fn_name, record.fn_name.split("$")[0])
        totals.setdefault(base, collections.Counter())[
            (str(record.status), str(record.kind))] += 1
    return totals, verified


def test_repro_the_library_verifies_with_pinned_totals() -> None:
    totals, _verified = _library_verification()
    assert set(totals) == set(LIBRARY_VERIFIED)
    for name, expected in sorted(LIBRARY_VERIFIED.items()):
        assert dict(totals[name]) == expected, name


def test_repro_every_library_runtime_obligation_is_guarded() -> None:
    """No library obligation is refuted or disclosed unguarded, every Tier 3 one has a
    check in the module that the reconciliation pairs with it, and every
    check in a library body answers a library obligation (E541 and W004
    over the library)."""
    from vera.reconcile import join

    _totals, verified = _library_verification()
    result, compiled, typed = verified.result, verified.compiled, verified.typed
    library = typed.library
    owner = _helper_owners(verified)
    records = [r for r in result.obligations
               if owner.get(r.fn_name, r.fn_name.split("$")[0]) in library]
    assert not [r for r in records if r.status in ("tier3_unguarded", "violated")]
    joined = join(result, compiled, program=typed.program, file="probe.vera")
    assert joined.mismatches == []
    paired = {id(record) for record, _check in joined.pairs}
    runtime = [r for r in records if r.status in ("tier3", "timeout")]
    assert runtime and all(id(r) in paired for r in runtime)
    rows = {rid for r in records for rid in r.rows}
    checks = [c for c in compiled.emitted_checks if c.prelude]
    assert checks and all(c.row in rows for c in checks)


# --- a failure inside the library is told against the program's call --------

_INDEX_CALLER = f"""\
public fn second(@Json -> @Option<Json>)
{_HEAD}{{
  json_array_get(@Json.0, 1)
}}
"""


def test_repro_a_check_in_a_library_body_names_the_function_not_a_line() -> None:
    """The index check in `json_array_get` names the library function; no
    line of the library's source is in the module's messages."""
    compiled = pipeline.compile(_INDEX_CALLER, file="index.vera")
    assert compiled.ok
    assert ("Array index out of bounds (in library function json_array_get)"
            in compiled.wat)
    assert "out of bounds (line" not in compiled.wat


@pytest.fixture
def broken_library(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    """The library with `json_array_length` promising a positive length and
    `json_array_get` indexing without its guard: a library contract that
    fails, and a library check that fails, at runtime."""
    from vera import prelude

    target = tmp_path / "library"
    shutil.copytree(LIBRARY, target)
    json_file = target / "json.vera"
    text = json_file.read_text(encoding="utf-8")
    text = text.replace(
        "private fn json_array_length(@Json -> @Int)\n  requires(true)\n"
        "  ensures(@Int.result >= 0)",
        "private fn json_array_length(@Json -> @Int)\n  requires(true)\n"
        "  ensures(@Int.result > 0)")
    text = text.replace(
        "JArray(@Array<Json>) -> if @Int.0 >= 0 && @Int.0 < "
        "array_length(@Array<Json>.0) then {",
        "JArray(@Array<Json>) -> if true then {")
    json_file.write_text(text, encoding="utf-8")

    def clear() -> None:
        for name in ("library_source",
                     "library_function_names", "prelude_forall_vars_read",
                     "prelude_data_decls", "prelude_adt_names"):
            getattr(prelude, name).cache_clear()
        prelude.clear_parsed_library()

    clear()
    monkeypatch.setattr(prelude, "LIBRARY_DIR", target)
    yield tmp_path
    monkeypatch.undo()
    clear()


#: Each call is out of tail position: a call in tail position leaves no
#: frame of its caller on the stack, and the failure is placed at the
#: nearest function that still has one (spec section 11.8.5).
_LENGTH_CALLER = f"""\
private fn length_of(@Json -> @Int)
{_HEAD}{{
  json_array_length(@Json.0) + 1
}}

public fn main(@Unit -> @Int)
{_HEAD}{{
  length_of(JNull) + 1
}}
"""

_GET_CALLER = f"""\
private fn tenth(@Json -> @Int)
{_HEAD}{{
  match json_array_get(@Json.0, 10) {{
    Some(@Json) -> 1,
    None -> 0
  }}
}}

public fn main(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{{
  tenth(JArray([JNull])) + 1
}}
"""


@pytest.mark.parametrize(("source", "caller", "said"), [
    (_LENGTH_CALLER, "private fn length_of(@Json -> @Int)",
     "ensures(@Int.result > 0)"),
    (_GET_CALLER, "private fn tenth(@Json -> @Int)",
     "Array index out of bounds (in library function json_array_get)"),
], ids=["contract", "check"])
def test_repro_a_failure_in_the_library_is_placed_at_the_program_s_caller(
        broken_library: Path, source: str, caller: str, said: str) -> None:
    """The E800 is at the program's function whose call reached the
    library, quoting the program's own line, and says which library
    function failed and how."""
    entry = broken_library / "main.vera"
    entry.write_text(source, encoding="utf-8")
    envelope = pipeline.cli("run", "--json", entry).json()
    [diag] = [d for d in envelope["diagnostics"] if d["error_code"] == "E800"]
    assert Path(diag["location"]["file"]).resolve() == entry.resolve()
    assert diag["source_line"] == caller
    assert diag["location"]["line"] == source.splitlines().index(caller) + 1
    assert said in diag["description"]
    assert "json_array_" in diag["description"]
    assert "(line" not in diag["description"]
