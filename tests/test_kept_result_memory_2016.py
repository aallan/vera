"""#2016: a built-in's working memory is not kept by the value it returns.

`$alloc` (`vera/codegen/assembly.py`) reuses a free block whole, first fit,
and never splits one.  So a block a built-in allocates for its own working
memory and drops becomes, after a collection frees it, the block a smaller
value allocated later is given, and that value holds all of it for as long
as it lives.  `float_to_string`'s printer allocated 800 bytes of working
memory and a 32-byte buffer for its text: a kept "1.5" held 824 bytes under
`VERA_EAGER_GC=1` where the text needs 8.  The integer renderer
(`int_to_string`, `nat_to_string`, `show` and interpolation of
an `Int` or a `Nat`) allocated a 20-byte buffer for its digits beside the
exact-size text it returns.

The class this file holds: a built-in the compiler emits allocates working
memory on the collected heap that it does not return.  The fix takes each
fixed-size working block from a region of the data segment reserved once per
module (`StringPool.reserve_once`, as `parse_float64`'s reader has since
#1869), and the printer writes its text there and returns an exact-size copy.
A working block whose size depends on the input cannot use a fixed region:
those are stated below as `dropped` with the member they belong to, and the
allocator change that closes them is the rest of #2016.

The instrument is a matrix over every built-in whose result is a heap value
(each registry entry whose return type is not a scalar or a type variable;
`test_every_heap_built_in_has_a_cell` holds the list to the registry), plus
`show` and interpolation, by collection (every allocation collecting, and
the ordinary collector).  Each cell keeps `n` results of one call in an
array (`array_map` over `array_range(0, n)`).  With every allocation
collecting, it reads the run's heap high-water (`peak_heap_bytes`, no clock)
at `n` of 100 and 400: what survives each collection, so per item
the heap may grow by `kept`: `array_range`'s 8-byte cell, the `array_map`
cell (8 for a string or an array, 4 for a pointer), and the result's own
blocks, each `align_up(size + 4, 8)`.  A block `$extend` made (the result of
`string_concat`, `string_pad_end`, `array_append` and `array_concat`, and of a
library function that ends in one, as `string_capitalize` does) holds its
capacity, the length rounded up to a word, and its 4-byte used length
(`EXTEND_TRAILER`, spec §12.5.2), so its `size` is the two together: a
3-byte result is a 16-byte block where a slice's is 8.

Under the ordinary collector the cell reads the bytes the run allocates
(the `alloc_bytes` work counter, `VERA_WORK_COUNTERS`) at `n` of 100, 200,
400 and 600: one figure a result, the same over every window, which is
exactly `kept + dropped`, `dropped` being what the cell's own inputs drop
(a function literal's closure, an `Ordering` box) or a listed member's
working memory; a built-in this file fixed drops nothing.  The high-water
is no measure here: collections do run at these sizes, and between them it
stops near the end of memory and then moves a 64 KiB page at a time, so its
growth over a window counted the pages that fall in it, which depends on
where the module's heap starts modulo 64 KiB, not on the call
(`test_repro_url_decode_measures_the_same_wherever_the_heap_starts`).
"""

from __future__ import annotations

import functools
from fractions import Fraction
from typing import NamedTuple

import pytest

from tests import pipeline
from vera import builtins as registry
from vera.codegen.api import CompileResult
from vera.types import PrimitiveType, TypeVar

pytestmark = pytest.mark.matrix(decides=[
    "vera/wasm/float_print.py",
    "vera/wasm/calls_strings.py",
    "vera/codegen/assembly.py",
    "vera/library/decimal.vera",
    "vera/library/html.vera",
    "vera/library/markdown.vera",
    "vera/library/regex.vera",
    "vera/library/string.vera",
    "vera/library/unicode.vera",
])


class Cell(NamedTuple):
    result: str      # the result's type
    setup: str       # lets before the loop, captured by the function literal
    call: str        # the call kept, once per item
    kept: int        # bytes per item the kept result holds (see the docstring)
    dropped: int = 0  # bytes per item allocated and dropped (ordinary collector)


_S = 'let @String = "a-b";'
_A = "let @Array<Int> = [1, 2];"
_M = 'let @Map<String, Int> = map_insert(map_new(), "k", 1);'
_D = "let @Decimal = decimal_from_int(15);"
_N = "let @Json = JNull;"
_H = 'let @HtmlNode = HtmlText("a");'
_MD = 'let @MdBlock = MdCodeBlock("vera", "a");'

# Why a cell drops what it drops (the ordinary collector counts it):
_LAMBDA = 16  # the function literal the call is handed, one closure a call
_SORTED = 16  # `hamt$sorted`: two buffers of 4 bytes an entry (input-sized)
_COPY = 8     # string_lines copies its input (input-sized)
_PRELUDE = 16  # a prelude accessor's intermediate `Option<Json>`
_DIGITS = 24  # the integer renderer's 20-byte digit buffer
# `string_chars`, `string_reverse` and `base64_decode` are Vera code in the
# library (#509), and drop what they build on the way.
# `string_chars("a-b")` drops the one-element array its first `array_append`
# made (16), moved once when the array first grows; it keeps an extendable
# array block of capacity 4 (40) and three 1-byte strings (8 each), so its
# cell keeps 80, where the emitter it replaced kept a 32-byte block.
_CHARS = 16
# `string_reverse("a-b")`: `string_chars`'s array, strings and dropped
# block (80) and `array_reverse`'s array (32), all dropped once `string_join`
# has built the 8-byte result.
_REVERSE = 112
# What reads a character's class or case is Vera code in the library too
# (vera/library/unicode.vera, #509).  `string_upper` and `string_lower`
# build their result by `string_concat`, so they keep a 16-byte block where
# the emitters they replaced kept 8.  Each run of ASCII is a `string_slice`
# (8), which `vera_ascii_lower` gives back as it is when it holds no capital;
# `vera_ascii_upper` maps it (96: its bytes, their mapped copy, the function
# literals and the `Ok` of `bytes_to_string`).
_UPPER = 104
_LOWER = 8
# `string_words("a b")` drops the one-element array its first `array_append`
# made (16), and keeps the extendable block it moved to (40) and two 1-byte
# strings (8 each); `string_graphemes("a-b")` drops and keeps what
# `string_chars` does.
_WORDS = 16
# `string_capitalize("a-b")`: the first character's slice and its upper case,
# and the lower case of the rest.
_CAPITALIZE = 96
# `base64_decode("YWJj")`: `base64_decode_bytes`'s `Ok` and its byte array
# (32), dropped once `bytes_to_string` has built the kept result.
_BASE64_DECODE = 32
# `url_decode("a%20b")` (#509): the result `bytes_to_string` builds is kept,
# as `bytes_to_string`'s own cell keeps it (44, where the inline emitter
# kept a buffer the length of the input, 52).  The decoder's `Some` and
# byte array and the validator's `Ok`, which `url_decode` rebuilds as its
# own, are dropped: the call allocates 156 bytes and keeps 44.
_URL_DECODE = 112
# `json_parse` and `json_stringify` are Vera code in the library (#1731), and
# drop what their helpers build.  `json_parse("1")`: the initial stack `JNull`
# and pending `None` (16 each), the number's `string_slice` (8, input-sized),
# `parse_float64`'s `Ok` (24), `jp_float`'s `Tuple(JNumber, Nat)` (24) and its
# `Ok` (16), `jp_scalar`'s `Some` (16), `Tuple(stack, Some, Nat)` (32) and its
# `Ok` (16).
_JSON_PARSE = 168
# `json_stringify(JNumber(1.5))`: the work stack's `JNull` (16), its frame's
# `JArray` (24) and three-element array (16), the cell's `JBool` flag (16), the
# loop's `Tuple` (24), `float_to_string`'s text (8, input-sized) and the output
# `Array<String>` (16, an extendable block: 8 of capacity and its used length).
_JSON_STRINGIFY = 120
# The five Markdown built-ins are Vera code in the library too (#1731), and
# keep their pending work in frames on the heap, so a call drops more than it
# keeps.  `md_parse("# a")` allocates 420 bytes a call under the work
# counters and keeps 132: the 288 it drops are its line offsets, its frames
# and the tuples each step returns.
_MD_PARSE = 288
# `md_render(MdCodeBlock("vera", "a"))` allocates 792 bytes a call and keeps
# 40, the exact-size copy of its text; the 752 it drops are its frames, its
# state and the text it extends.
_MD_RENDER = 752
# `md_has_heading`, `md_has_code_block` and `md_extract_code_blocks` answer a
# lone leaf block without a walk, and so drop nothing of their own.
_MD_WALK = 0
# The three HTML readers are Vera code in the library (#1731) and walk the
# tree over frames on the heap (`vera_html_walk`): the step log, the frame
# array and the tuples each step pushes are dropped when the call returns.
# On `HtmlText("a")`, `html_to_string` allocates 248 bytes a call and keeps
# 24, `html_query` 188 and keeps 36, and `html_text` 96 and keeps 24; the
# host implementations dropped nothing.
_HTML_TO_STRING = 224
_HTML_QUERY = 152
_HTML_TEXT = 72
# The four regular expression functions are Vera code in the library (#1731):
# the pattern's tree, its program and the machine's threads, trails and
# visited array are dropped when the call returns.  Each is linear in the
# input (`tests/test_regex_in_module_1731.py`).
_REGEX = 1200
_REGEX_FIND_ALL = 1768
_REGEX_REPLACE = 1392
# `html_parse("<p>a</p>")` is Vera code there too: it keeps the tree, 196
# bytes with the cell's own 12 (the `Ok` 16, the document 24, its `None` 16
# and its array of one 16, the element 32, its name 8, its empty map 24 and
# its array of one 16, the text 24 and its string 8), and drops 688: its
# frames, the state each token returns and the pieces of the text it joins.
_HTML_PARSE = 688

CELLS: dict[str, Cell] = {
    "array_append": Cell("Array<Int>", _A, "array_append(@Array<Int>.0, 3)", 48),
    "array_range": Cell("Array<Int>", "", "array_range(0, 3)", 48),
    "array_concat": Cell("Array<Int>", _A, "array_concat(@Array<Int>.0, @Array<Int>.0)", 56),
    "array_slice": Cell("Array<Int>", "let @Array<Int> = [1, 2, 3];",
                        "array_slice(@Array<Int>.0, 0, 2)", 40),
    "array_map": Cell("Array<Int>", _A, "array_map(@Array<Int>.0, "
                      "fn(@Int -> @Int) effects(pure) { @Int.0 + 1 })", 40, _LAMBDA),
    "array_filter": Cell("Array<Int>", _A, "array_filter(@Array<Int>.0, "
                         "fn(@Int -> @Bool) effects(pure) { @Int.0 > 0 })", 40, _LAMBDA),
    "array_mapi": Cell("Array<Int>", _A, "array_mapi(@Array<Int>.0, "
                       "fn(@Int, @Nat -> @Int) effects(pure) { @Int.0 })", 40, _LAMBDA),
    "array_reverse": Cell("Array<Int>", _A, "array_reverse(@Array<Int>.0)", 40),
    "array_find": Cell("Option<Int>", _A, "array_find(@Array<Int>.0, "
                       "fn(@Int -> @Bool) effects(pure) { @Int.0 > 1 })", 36, _LAMBDA),
    "array_flatten": Cell("Array<Int>", "let @Array<Array<Int>> = [[1], [2]];",
                          "array_flatten(@Array<Array<Int>>.0)", 40),
    # The comparator drops its closure and the `Less` it returns.
    "array_sort_by": Cell("Array<Int>", "let @Array<Int> = [2, 1];",
                          "array_sort_by(@Array<Int>.0, "
                          "fn(@Int, @Int -> @Ordering) effects(pure) { Less })",
                          40, _LAMBDA + 16),
    "map_new": Cell("Map<String, Int>", "", "map_new()", 36),
    # The `map_new()` inside the call is dropped once the insert copies it.
    "map_insert": Cell("Map<String, Int>", "", 'map_insert(map_new(), "k", 1)', 92, 24),
    "map_get": Cell("Option<Int>", _M, 'map_get(@Map<String, Int>.0, "k")', 36),
    "map_remove": Cell("Map<String, Int>", _M, 'map_remove(@Map<String, Int>.0, "k")', 36),
    "map_keys": Cell("Array<String>", _M, "map_keys(@Map<String, Int>.0)", 32, _SORTED),
    "map_values": Cell("Array<Int>", _M, "map_values(@Map<String, Int>.0)", 32, _SORTED),
    "set_new": Cell("Set<Int>", "", "set_new()", 36),
    "set_add": Cell("Set<Int>", "let @Set<Int> = set_new();", "set_add(@Set<Int>.0, 1)", 92),
    "set_remove": Cell("Set<Int>", "let @Set<Int> = set_add(set_new(), 1);",
                       "set_remove(@Set<Int>.0, 1)", 36),
    "set_to_array": Cell("Array<Int>", "let @Set<Int> = set_add(set_new(), 1);",
                         "set_to_array(@Set<Int>.0)", 32, _SORTED),
    # #1731: a `Decimal` is the library's constructor block, 32 (its sign,
    # its digit array and its exponent), and a digit array of its own, 16 for
    # one limb; `decimal_neg` and `decimal_abs` share their operand's array,
    # and the zero `decimal_sub` gives has none.  An `Option` adds its box
    # (16), and an `Ordering` is a constructor's 16.  The host's `Decimal`
    # was a 16-byte handle, its digits outside the heap, where this file did
    # not see them.  What a cell drops is the text or the limbs its working
    # goes through, whose size follows the operands (input-sized).
    "decimal_from_int": Cell("Decimal", "", "decimal_from_int(15)", 60, 168),
    "decimal_from_float": Cell("Decimal", "", "decimal_from_float(1.5)", 60, 184),
    "decimal_from_string": Cell("Option<Decimal>", "", 'decimal_from_string("1.5")', 76, 96),
    "decimal_to_string": Cell("String", _D, "decimal_to_string(@Decimal.0)", 32, 56),
    "decimal_add": Cell("Decimal", _D, "decimal_add(@Decimal.0, @Decimal.0)", 60),
    "decimal_sub": Cell("Decimal", _D, "decimal_sub(@Decimal.0, @Decimal.0)", 44, 48),
    "decimal_mul": Cell("Decimal", _D, "decimal_mul(@Decimal.0, @Decimal.0)", 60, 32),
    "decimal_div": Cell("Option<Decimal>", _D, "decimal_div(@Decimal.0, @Decimal.0)", 76, 1008),
    "decimal_neg": Cell("Decimal", _D, "decimal_neg(@Decimal.0)", 44),
    "decimal_compare": Cell("Ordering", _D, "decimal_compare(@Decimal.0, @Decimal.0)", 28),
    "decimal_round": Cell("Decimal", "let @Decimal = decimal_from_float(1.25);",
                          "decimal_round(@Decimal.0, 1)", 60, 144),
    "decimal_abs": Cell("Decimal", _D, "decimal_abs(@Decimal.0)", 44),
    "option_map": Cell("Option<Int>", "let @Option<Int> = Some(1);",
                       "option_map(@Option<Int>.0, "
                       "fn(@Int -> @Int) effects(pure) { @Int.0 + 1 })", 36, _LAMBDA),
    "option_and_then": Cell("Option<Int>", "let @Option<Int> = Some(1);",
                            "option_and_then(@Option<Int>.0, "
                            "fn(@Int -> @Option<Int>) effects(pure) { Some(@Int.0) })",
                            36, _LAMBDA),
    "result_map": Cell("Result<Int, String>", "let @Result<Int, String> = Ok(1);",
                       "result_map(@Result<Int, String>.0, "
                       "fn(@Int -> @Int) effects(pure) { @Int.0 + 1 })", 36, _LAMBDA),
    "string_concat": Cell("String", _S, "string_concat(@String.0, @String.0)", 32),
    "string_slice": Cell("String", _S, "string_slice(@String.0, 0, 2)", 24),
    "string_from_char_code": Cell("String", "", "string_from_char_code(65)", 24),
    "string_repeat": Cell("String", _S, "string_repeat(@String.0, 2)", 32),
    "parse_nat": Cell("Result<Nat, String>", "", 'parse_nat("15")', 36),
    "parse_int": Cell("Result<Int, String>", "", 'parse_int("15")', 36),
    "parse_float64": Cell("Result<Float64, String>", "", 'parse_float64("1.5")', 36),
    "parse_bool": Cell("Result<Bool, String>", "", 'parse_bool("true")', 36),
    "base64_encode": Cell("String", _S, "base64_encode(@String.0)", 24),
    "base64_decode": Cell("Result<String, String>", "", 'base64_decode("YWJj")', 44,
                           _BASE64_DECODE),
    "base64_encode_bytes": Cell("String", 'let @Array<Byte> = string_to_bytes("abc");',
                                "base64_encode_bytes(@Array<Byte>.0)", 24),
    "base64_decode_bytes": Cell("Result<Array<Byte>, String>", "",
                                'base64_decode_bytes("YWJj")', 44),
    "string_to_bytes": Cell("Array<Byte>", _S, "string_to_bytes(@String.0)", 24),
    "bytes_to_string": Cell("Result<String, String>",
                            'let @Array<Byte> = string_to_bytes("abc");',
                            "bytes_to_string(@Array<Byte>.0)", 44),
    "url_encode": Cell("String", 'let @String = "a b";', "url_encode(@String.0)", 32),
    "url_decode": Cell("Result<String, String>", "", 'url_decode("a%20b")', 44,
                       _URL_DECODE),
    "url_parse": Cell("Result<UrlParts, String>", "", 'url_parse("https://e.com/p?q=1#f")', 92),
    "url_join": Cell("String", 'let @UrlParts = UrlParts("https", "e.com", "/p", "q=1", "f");',
                     "url_join(@UrlParts.0)", 48),
    "md_parse": Cell("Result<MdBlock, String>", "", 'md_parse("# a")', 132, _MD_PARSE),
    "md_render": Cell("String", _MD, "md_render(@MdBlock.0)", 40, _MD_RENDER),
    # The array of one text (16) beside the two cells: the text is the
    # block's own string, not a copy.
    "md_extract_code_blocks": Cell("Array<String>", _MD,
                                   'md_extract_code_blocks(@MdBlock.0, "vera")', 32, _MD_WALK),
    # A `Bool` is not a heap value: these two keep an `Int` cell (8) beside
    # `array_range`'s, and hold nothing of the call's.  `md_has_code_block`
    # also drops the array `md_extract_code_blocks` returns it (16).
    "md_has_heading": Cell("Int", _MD,
                           "if md_has_heading(@MdBlock.0, 1) then { 1 } else { 0 }", 16, _MD_WALK),
    "md_has_code_block": Cell("Int", _MD,
                              'if md_has_code_block(@MdBlock.0, "vera") then { 1 } else { 0 }',
                              16, _MD_WALK + 16),
    "json_parse": Cell("Result<Json, String>", "", 'json_parse("1")', 52, _JSON_PARSE),
    "json_stringify": Cell("String", "let @Json = JNumber(1.5);", "json_stringify(@Json.0)", 24,
                           _JSON_STRINGIFY),
    "json_get": Cell("Option<Json>", _N, 'json_get(@Json.0, "k")', 28),
    "json_array_get": Cell("Option<Json>", _N, "json_array_get(@Json.0, 0)", 28),
    "json_keys": Cell("Array<String>", _N, "json_keys(@Json.0)", 16),
    "json_type": Cell("String", _N, "json_type(@Json.0)", 16),
    "json_as_string": Cell("Option<String>", 'let @Json = JString("a");',
                           "json_as_string(@Json.0)", 36),
    "json_as_number": Cell("Option<Float64>", "let @Json = JNumber(1.5);",
                           "json_as_number(@Json.0)", 36),
    "json_as_bool": Cell("Option<Bool>", "let @Json = JBool(true);", "json_as_bool(@Json.0)", 28),
    "json_as_int": Cell("Option<Int>", "let @Json = JNumber(1.0);", "json_as_int(@Json.0)", 36),
    "json_as_array": Cell("Option<Array<Json>>", _N, "json_as_array(@Json.0)", 28),
    "json_as_object": Cell("Option<Map<String, Json>>", _N, "json_as_object(@Json.0)", 28),
    "json_get_string": Cell("Option<String>", _N, 'json_get_string(@Json.0, "k")', 28, _PRELUDE),
    "json_get_number": Cell("Option<Float64>", _N, 'json_get_number(@Json.0, "k")', 28, _PRELUDE),
    "json_get_bool": Cell("Option<Bool>", _N, 'json_get_bool(@Json.0, "k")', 28, _PRELUDE),
    "json_get_int": Cell("Option<Int>", _N, 'json_get_int(@Json.0, "k")', 28, _PRELUDE),
    "json_get_array": Cell("Option<Array<Json>>", _N, 'json_get_array(@Json.0, "k")', 28, _PRELUDE),
    "html_parse": Cell("Result<HtmlNode, String>", "", 'html_parse("<p>a</p>")', 196,
                       _HTML_PARSE),
    "html_to_string": Cell("String", _H, "html_to_string(@HtmlNode.0)", 24,
                           _HTML_TO_STRING),
    # #1731: `html_query` returns a `Result`, whose `Ok` box (16) holds the
    # empty array (8) beside the loop's 12; the host's bare array kept 16.
    "html_query": Cell("Result<Array<HtmlNode>, String>", _H,
                       'html_query(@HtmlNode.0, "p")', 36, _HTML_QUERY),
    "html_text": Cell("String", _H, "html_text(@HtmlNode.0)", 24, _HTML_TEXT),
    "html_attr": Cell("Option<String>", _H, 'html_attr(@HtmlNode.0, "k")', 28),
    # A constructor's block holding a `String` or an array is the module's 24
    # bytes, its fields rounded up to 8, where a host's was 16.
    "regex_match": Cell("Result<Bool, String>", "", 'regex_match("ab", "a")', 28, _REGEX),
    "regex_find": Cell("Result<Option<String>, String>", "", 'regex_find("ab", "a")', 60, _REGEX),
    "regex_find_all": Cell("Result<Array<String>, String>", "", 'regex_find_all("ab", "a")', 60,
                           _REGEX_FIND_ALL),
    "regex_replace": Cell("Result<String, String>", "", 'regex_replace("ab", "a", "c")', 44,
                          _REGEX_REPLACE),
    "int_to_string": Cell("String", "", "int_to_string(-12345)", 32, _DIGITS),
    "bool_to_string": Cell("String", "", "bool_to_string(true)", 16),
    "nat_to_string": Cell("String", "", "nat_to_string(7)", 24, _DIGITS),
    # `byte_to_string` prints the byte's number by the integer renderer
    # (#509), so it drops the digit buffer `nat_to_string` drops; at
    # 0282b860 it allocated its one byte alone and dropped nothing.
    "byte_to_string": Cell("String", "", "byte_to_string(65)", 24, _DIGITS),
    "float_to_string": Cell("String", "", "float_to_string(1.5)", 24),
    "string_strip": Cell("String", 'let @String = " a ";', "string_strip(@String.0)", 24),
    "string_index_of": Cell("Option<Nat>", _S, 'string_index_of(@String.0, "b")', 36),
    "string_upper": Cell("String", _S, "string_upper(@String.0)", 32, _UPPER),
    "string_lower": Cell("String", _S, "string_lower(@String.0)", 32, _LOWER),
    "string_replace": Cell("String", _S, 'string_replace(@String.0, "-", "+")', 24),
    "string_split": Cell("Array<String>", _S, 'string_split(@String.0, "-")', 56),
    "string_join": Cell("String", 'let @Array<String> = ["a", "b"];',
                        'string_join(@Array<String>.0, "-")', 24),
    "string_chars": Cell("Array<String>", _S, "string_chars(@String.0)", 80, _CHARS),
    "string_lines": Cell("Array<String>", 'let @String = "a\\nb";', "string_lines(@String.0)",
                         56, _COPY),
    "string_words": Cell("Array<String>", 'let @String = "a b";', "string_words(@String.0)",
                         72, _WORDS),
    "string_graphemes": Cell("Array<String>", _S, "string_graphemes(@String.0)", 80, _CHARS),
    "string_pad_start": Cell("String", _S, 'string_pad_start(@String.0, 5, "*")', 32),
    "string_pad_end": Cell("String", _S, 'string_pad_end(@String.0, 5, "*")', 32),
    "string_reverse": Cell("String", _S, "string_reverse(@String.0)", 24, _REVERSE),
    "string_trim_start": Cell("String", 'let @String = " a";', "string_trim_start(@String.0)", 24),
    "string_trim_end": Cell("String", 'let @String = "a ";', "string_trim_end(@String.0)", 24),
    "string_capitalize": Cell("String", _S, "string_capitalize(@String.0)", 32,
                               _CAPITALIZE),
    "int_to_nat": Cell("Option<Nat>", "", "int_to_nat(5)", 36),
    "int_to_byte": Cell("Option<Byte>", "", "int_to_byte(5)", 28),
    # The renderings that are not registry entries.
    "show_Int": Cell("String", "", "show(-12345)", 32, _DIGITS),
    "show_Float64": Cell("String", "", "show(1.5)", 24),
    "interpolation_Int": Cell("String", "", '"\\(7)"', 24, _DIGITS),
    "interpolation_Float64": Cell("String", "", '"\\(1.5)"', 24),
    "float_to_string_long": Cell("String", "", "float_to_string(0.1 + 0.2)", 40),
}

#: Heap-returning registry entries with no cell, and why.
NO_CELL = {
    "async": "needs the Async effect; its Future is the value it is handed",
}

_SCALARS = {"Int", "Nat", "Bool", "Float64", "Byte", "Unit"}


def _function(index: int, cell: Cell) -> str:
    t = cell.result
    return (
        f"public fn k{index}(@Int -> @Int)\n  requires(true)\n  ensures(true)\n"
        f"  effects(pure)\n{{\n  {cell.setup}\n"
        f"  let @Array<{t}> = array_map(array_range(0, @Int.0), "
        f"fn(@Int -> @{t}) effects(pure) {{ {cell.call} }});\n"
        f"  array_length(@Array<{t}>.0)\n}}\n"
    )


_NAMES = list(CELLS)
_SRC = "\n".join(_function(i, CELLS[name]) for i, name in enumerate(_NAMES))


def _compile(source: str, name: str, eager: bool) -> CompileResult:
    with pytest.MonkeyPatch.context() as patch:
        patch.setenv("VERA_WORK_COUNTERS", "1")
        if eager:
            patch.setenv("VERA_EAGER_GC", "1")
        else:
            patch.delenv("VERA_EAGER_GC", raising=False)
        compiled = pipeline.compile(source, file=f"{name}.vera")
    assert compiled.ok, [d.description for d in compiled.diagnostics][:5]
    result = compiled.result
    # The premise: under eager collection every allocation collects.
    assert ("call $gc_collect" in result.wat.split("(func $alloc_with", 1)[1][:600]) == eager
    return result


@functools.cache
def _module(eager: bool) -> CompileResult:
    return _compile(_SRC, "kept_eager" if eager else "kept", eager)


def _growth(module: CompileResult, fn: str) -> int:
    """The heap high-water's growth from 100 kept results to 400."""
    peaks = []
    for n in (100, 400):
        ran = pipeline.run(module, fn, [n])
        assert ran.trap is None, (fn, ran.trap)
        peaks.append(ran.execution.peak_heap_bytes)
    return peaks[1] - peaks[0]


def _allocated(module: CompileResult, fn: str) -> int:
    """The bytes a run allocates a kept result: the `alloc_bytes` counter at
    100, 200, 400 and 600 results, the same over every window."""
    ns = (100, 200, 400, 600)
    counts = []
    for n in ns:
        ran = pipeline.run(module, fn, [n])
        assert ran.trap is None, (fn, ran.trap)
        counts.append(ran.execution.work["alloc_bytes"])
    per = {(counts[i + 1] - counts[i]) / (ns[i + 1] - ns[i]) for i in range(3)}
    assert len(per) == 1, (fn, counts)
    figure = per.pop()
    assert figure == int(figure), (fn, counts)
    return int(figure)


class AllocatorHeld(Exception):
    """A run that returned and measured exactly the growth the allocator,
    not the call, is known to hold: the one outcome an expected failure in
    `_ALLOCATOR_HELD` accepts.  A trap, or any other growth over the bound,
    fails as itself."""


# The cells the allocator, not the call, holds over their bound: each is a
# strict expected failure at the bytes a kept result it measures, whose
# reason names the mechanism and the measure.
_ALLOCATOR_HELD: dict[tuple[str, str], tuple[int | Fraction, str]] = {
    ("json_parse", "eager"): (60, (
        "first fit places each call's 16-byte boxes in the 24-byte holes its "
        "dropped boxes leave, and the 8-byte rest it cuts lies between live "
        "blocks where only a 1-byte request fits, so one stays stranded per "
        "kept result: 60 bytes a result against a bound of 52 "
        "(the allocator's, reproduced on main without JSON)")),
    ("regex_replace", "eager"): (Fraction(170, 3), (
        "the last word of an `Ok(String)`'s block is padding no store "
        "writes, so a block reused for one can hold a stale address there, "
        "and the conservative scan keeps the block it names: 56.7 bytes a "
        "result against a bound of 44")),
    # The live bytes of these, by the `marked_bytes` counter, are the bound
    # exactly; the rest is the holes first fit leaves.
    **{(name, "eager"): (held, (
        f"the holes first fit leaves between live blocks, as `json_parse`'s: "
        f"{float(held)} bytes a result against a bound of {bound}, which the "
        "marked bytes meet"))
       for name, held, bound in (
           ("decimal_from_int", Fraction(68), 60),
           ("decimal_from_string", Fraction(84), 76),
           ("decimal_div", Fraction(388, 5), 76))},
}


@pytest.mark.parametrize(("name", "collection"), [
    pytest.param(name, collection, id=f"{name}-{collection}", marks=(
        [pytest.mark.xfail(strict=True, raises=AllocatorHeld,
                           reason=_ALLOCATOR_HELD[name, collection][1])]
        if (name, collection) in _ALLOCATOR_HELD else []))
    for name in _NAMES for collection in ("eager", "ordinary")])
def test_a_kept_result_holds_its_own_blocks(name: str, collection: str) -> None:
    cell = CELLS[name]
    fn = f"k{_NAMES.index(name)}"
    if collection == "ordinary":
        assert _allocated(_module(False), fn) == cell.kept + cell.dropped, name
        return
    growth = _growth(_module(True), fn)
    held = _ALLOCATOR_HELD.get((name, collection))
    if held is not None and growth == 300 * held[0]:
        raise AllocatorHeld(f"{name} under {collection} collection: {growth / 300} bytes a kept result")
    assert growth <= 300 * cell.kept, (name, collection, growth / 300, cell.kept)


#: An exported function holding a string literal of *pad* bytes, so the data
#: segment, and the heap above it, moves while the cell's own code does not.
def _padding(pad: int) -> str:
    return (f"public fn pad(-> @Nat)\n  requires(true)\n  ensures(true)\n"
            f"  effects(pure)\n{{\n  string_length(\"{'x' * pad}\")\n}}\n")


def _at_three_heap_starts(name: str) -> dict[int, int]:
    """The cell alone, its heap moved by one and two 16 KiB steps of the
    shadow stack's alignment: the ordinary column's figure at each start."""
    figures = {}
    for pad in (0, 16384, 32768):
        source = _function(0, CELLS[name]) + "\n" + _padding(pad)
        figures[pad] = _allocated(_compile(source, f"pad{pad}", False), "k0")
    return figures


def test_repro_url_decode_measures_the_same_wherever_the_heap_starts() -> None:
    """The heap high-water's growth read 55.4, 111.1 and 156.0 bytes a
    result at these three starts: it stops near the end of memory while
    collections recycle, then moves a 64 KiB page at a time, so it counted
    the pages that fall in the window, by the heap's start modulo 64 KiB."""
    cell = CELLS["url_decode"]
    assert set(_at_three_heap_starts("url_decode").values()) == {cell.kept + cell.dropped}


def test_repro_md_render_measures_the_same_wherever_the_heap_starts() -> None:
    """The heap high-water's growth read 0, 215.1 and 0 bytes a result."""
    cell = CELLS["md_render"]
    assert set(_at_three_heap_starts("md_render").values()) == {cell.kept + cell.dropped}


def _heap_returning() -> set[str]:
    names = set()
    for spec in registry.BUILTINS.values():
        ret = spec.signature.ret
        if isinstance(ret, TypeVar):
            continue
        if isinstance(ret, PrimitiveType) and ret.name in _SCALARS:
            continue
        names.add(spec.name)
    return names


def test_every_heap_built_in_has_a_cell() -> None:
    """A built-in added to the registry with a heap result joins the matrix
    or says here why it cannot."""
    heap = _heap_returning()
    assert heap - set(CELLS) - set(NO_CELL) == set()
    assert set(NO_CELL) <= heap


# ---------------------------------------------------------------------------
# The reported instance and the integer renderer, against a control: a value
# of the same size built by a built-in that drops nothing.
# ---------------------------------------------------------------------------

_REPRO_SRC = """\
public fn texts(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Array<String> = array_map(
    array_range(0, @Int.0),
    fn(@Int -> @String) effects(pure) { float_to_string(1.5) });
  array_length(@Array<String>.0)
}

public fn slices3(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @String = "x1.5";
  let @Array<String> = array_map(
    array_range(0, @Int.0),
    fn(@Int -> @String) effects(pure) { string_slice(@String.0, 1, 4) });
  array_length(@Array<String>.0)
}
"""


def test_repro_a_kept_float_text_holds_no_working_memory() -> None:
    """`n` `float_to_string(1.5)` texts kept in an array grow the heap
    high-water as `n` three-byte slices kept the same way do, with every
    allocation collecting and without.  The printer's 800-byte working
    block, once a collection freed it, was given whole to a later text:
    824 bytes an item under `VERA_EAGER_GC=1` against the slice's 24.  Under
    the ordinary collector the two allocate the same, 24 bytes an item."""
    module = _compile(_REPRO_SRC, "repro", False)
    assert _allocated(module, "texts") == _allocated(module, "slices3") == 24
    module = _compile(_REPRO_SRC, "repro_eager", True)
    texts, slices = _growth(module, "texts"), _growth(module, "slices3")
    assert texts == slices == 300 * 24, (texts, slices)


#: Texts of two lengths kept in an array, more rendered and dropped after it
#: is full, then every kept text read back: `value` is a quarter of an even
#: index (``0.0``, ``0.5``, ``1.0``: short) and a tenth of an odd one plus
#: 0.2 (``0.30000000000000004``: up to 19 bytes).
_KEPT_TEXTS_SRC = """\
private fn value(@Int -> @Float64)
  requires(true)
  ensures(true)
  effects(pure)
{
  if @Int.0 % 2 == 0 then { int_to_float(@Int.0) / 4.0 } else {
    int_to_float(@Int.0) * 0.1 + 0.2
  }
}

public fn kept_texts(@Int -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Array<String> = array_map(
    array_range(0, @Int.0),
    fn(@Int -> @String) effects(pure) { float_to_string(value(@Int.0)) });
  let @Int = array_fold(
    array_range(0, @Int.0), 0,
    fn(@Int, @Int -> @Int) effects(pure) {
      @Int.1 + string_length(float_to_string(value(@Int.0 + 7) * 3.0))
    });
  string_concat(string_join(@Array<String>.0, "|"),
    string_concat("#", int_to_string(@Int.0)))
}
"""


def _kept_texts_expected(n: int) -> str:
    from tests.test_float_print_1978 import oracle

    def value(i: int) -> float:
        return float(i) / 4.0 if i % 2 == 0 else float(i) * 0.1 + 0.2

    texts = [oracle(value(i)) for i in range(n)]
    later = sum(len(oracle(value(i + 7) * 3.0)) for i in range(n))
    return "|".join(texts) + f"#{later}"


@pytest.mark.parametrize("collection", ["eager", "ordinary"])
def test_repro_kept_float_texts_keep_their_contents(collection: str) -> None:
    """A collection that reclaimed a kept text's block, or a printer that
    returned its working text uncopied, would let a later rendering write
    over a kept text with every length and the heap's growth unchanged:
    here each kept text is read back, against the spec's rule."""
    eager = collection == "eager"
    module = _compile(_KEPT_TEXTS_SRC, f"kept_texts_{collection}", eager)
    texts = _kept_texts_expected(200)
    assert {len(t) for t in texts.split("#")[0].split("|")} >= {3, 19}
    ran = pipeline.run(module, "kept_texts", [200])
    assert ran.trap is None, ran.trap
    assert ran.value == texts


# ---------------------------------------------------------------------------
# A user program of the same shape: a function's large short-lived array,
# then a small value kept.  With every allocation collecting, the array is
# free when the small value is allocated (nothing roots it once its function
# returns), which is the moment the whole-block reuse gave the small value
# all of it.  Under the ordinary collector a collection runs only when the
# memory is full, so the high-water there is the memory's, not a sum per
# item: these cells read the per-item property where it is defined.
# ---------------------------------------------------------------------------

_USER_SHAPES = [(dropped, kept) for dropped in (10, 100, 1000) for kept in (1, 12)]


def _user_program() -> str:
    out = [
        "private fn scratch(@Int -> @Int)\n  requires(true)\n  ensures(true)\n"
        "  effects(pure)\n{\n  array_length(array_range(0, @Int.0))\n}\n"
    ]
    for dropped, kept in _USER_SHAPES:
        out.append(
            f"public fn u_{dropped}_{kept}(@Int -> @Int)\n  requires(true)\n"
            f"  ensures(true)\n  effects(pure)\n{{\n"
            f'  let @String = "abcdefghijklmnop";\n'
            f"  let @Array<String> = array_map(array_range(0, @Int.0), "
            f"fn(@Int -> @String) effects(pure) {{\n"
            f"    let @Int = scratch({dropped});\n"
            f"    if @Int.0 > 0 then {{ string_slice(@String.0, 0, {kept}) }} "
            f"else {{ @String.0 }}\n  }});\n"
            f"  array_length(@Array<String>.0)\n}}\n")
    return "\n".join(out)


@functools.cache
def _user_module() -> CompileResult:
    return _compile(_user_program(), "user_eager", True)


@pytest.mark.parametrize(("dropped", "kept"), _USER_SHAPES,
                         ids=[f"array_of_{d}-text_of_{k}" for d, k in _USER_SHAPES])
def test_a_user_value_kept_after_a_dropped_array(dropped: int, kept: int) -> None:
    """Per item: `array_range`'s cell, the `array_map` cell and the text's
    block; the dropped array's `8 * dropped` bytes are none of it.  Where
    the last free array block lies when the run ends can move the
    high-water by one such block, once, whatever `n` is."""
    bound = 8 + 8 + ((kept + 11) & -8)
    once = (8 * dropped + 11) & -8
    growth = _growth(_user_module(), f"u_{dropped}_{kept}")
    assert growth <= 300 * bound + once, (dropped, kept, growth / 300, bound)
