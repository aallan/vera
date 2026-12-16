"""#1502: a host import returns a value of its declared type for every input
its signature accepts.

The rule (spec §12.7.4): a host-backed built-in whose result type has a
failure value (`Result<T, String>`, `Option<T>`) returns that value, `Err`
with a message of Vera's own naming the built-in, or `None`, for any
exception its host raises on its input, around the whole call: the parse,
the domain walk and the marshalling into the module's memory.  The rule is
one wrapper where the import is bound (`vera.runtime.boundary`, applied by
`vera.codegen.api.bind_host_imports` and by the browser runtime's import
builder), not a catch list in each host function.  It passes on the
runtime's own trap types and the refusals the spec names (`HostRefusal`:
`Decimal`'s range and digits), so nothing that stopped the program before
now returns a value it did not.

The class is a host import that ends the program, with the library's own
message, on an input its signature accepts.  Its boundary is the set of
registered pure host imports (every built-in lowered through a `Host`
import), crossed with the causes the issue names: repetition bounds,
missing group references, nesting depth, sibling width, extreme and long
numerals, long exponents.  The instrument is the matrix below, enumerated
from the registry, so a new host built-in joins it without an edit, and one
with no adversarial input registered fails it
(`test_every_registered_host_builtin_has_cells`).  Each cell runs natively
and on the browser runtime (Node), the same module bytes; its result is a
value of the declared type, or a refusal the spec names.  The cells whose
total signature still traps (the recursive JSON, HTML and Markdown tree
walks, and `html_query`'s rooting) are strict xfails naming #1502 and the
cause: the second part of the fix makes those walks iterative.

The reported instances are unparametrised `repro` tests.
"""

from __future__ import annotations

import functools
import json
import re
import shutil
import subprocess
from dataclasses import dataclass, field
from pathlib import Path

import pytest

from tests import pipeline
from vera.builtins import BUILTINS, HOST_IMPORTS, Failure, Host, host_failure

pytestmark = [
    pytest.mark.matrix(decides=[
        "vera/runtime/boundary.py",
        "vera/runtime/regex.py",
        "vera/runtime/json.py",
        "vera/runtime/md.py",
        "vera/codegen/api.py",
        "vera/browser/runtime.mjs",
    ]),
]


@pytest.fixture(autouse=True)
def _finalizers_at_the_recursion_limit(monkeypatch: pytest.MonkeyPatch) -> None:
    """A `RecursionError` deep in a host walk runs wasmtime's own finalizers
    (`Managed.__del__`) at the recursion limit, where they fail and Python
    reports each as an ignored exception, as `main` does on the same inputs
    (`html_parse` of 1,000 nested elements).  pytest's own hook fails to
    format them there too, which no warning filter reaches, so this file's
    tests, which provoke the depth on purpose, take the reports.  Part 2 of
    #1502 makes the walks iterative, and with it the depth goes."""
    monkeypatch.setattr("sys.unraisablehook", lambda _report: None)

ROOT = Path(__file__).resolve().parent.parent
HARNESS = ROOT / "vera" / "browser" / "harness.mjs"
NODE = shutil.which("node")

#: Text a failure message must never carry: a library's own words for the
#: causes the issue names, or an instruction about Python.
_RAW = (
    "maximum recursion depth",
    "set_int_max_str_digits",
    "Exceeds the limit",
    "repetition number is too large",
    "shadow-stack overflow",
    "call stack size",
)


# ---------------------------------------------------------------------------
# The programs: one per built-in, a function per cell
# ---------------------------------------------------------------------------

_HELPERS = r"""
private fn show_rb(@Result<Bool, String> -> @String)
  requires(true) ensures(true) effects(pure)
{
  match @Result<Bool, String>.0 {
    Ok(@Bool) -> if @Bool.0 then { "Ok(true)" } else { "Ok(false)" },
    Err(@String) -> string_concat("Err: ", @String.0)
  }
}

private fn show_rs(@Result<String, String> -> @String)
  requires(true) ensures(true) effects(pure)
{
  match @Result<String, String>.0 {
    Ok(@String) -> string_concat("Ok: ", @String.0),
    Err(@String) -> string_concat("Err: ", @String.0)
  }
}

private fn show_ro(@Result<Option<String>, String> -> @String)
  requires(true) ensures(true) effects(pure)
{
  match @Result<Option<String>, String>.0 {
    Ok(@Option<String>) -> match @Option<String>.0 {
      Some(@String) -> string_concat("Ok(Some): ", @String.0),
      None -> "Ok(None)"
    },
    Err(@String) -> string_concat("Err: ", @String.0)
  }
}

private fn show_ra(@Result<Array<String>, String> -> @String)
  requires(true) ensures(true) effects(pure)
{
  match @Result<Array<String>, String>.0 {
    Ok(@Array<String>) -> string_concat("Ok: ", nat_to_string(array_length(@Array<String>.0))),
    Err(@String) -> string_concat("Err: ", @String.0)
  }
}

private fn show_rj(@Result<Json, String> -> @String)
  requires(true) ensures(true) effects(pure)
{
  match @Result<Json, String>.0 {
    Ok(@Json) -> string_concat("Ok: ", json_type(@Json.0)),
    Err(@String) -> string_concat("Err: ", @String.0)
  }
}

private fn show_rh(@Result<HtmlNode, String> -> @String)
  requires(true) ensures(true) effects(pure)
{
  match @Result<HtmlNode, String>.0 {
    Ok(@HtmlNode) -> "Ok",
    Err(@String) -> string_concat("Err: ", @String.0)
  }
}

private fn show_rm(@Result<MdBlock, String> -> @String)
  requires(true) ensures(true) effects(pure)
{
  match @Result<MdBlock, String>.0 {
    Ok(@MdBlock) -> "Ok",
    Err(@String) -> string_concat("Err: ", @String.0)
  }
}

private fn show_od(@Option<Decimal> -> @String)
  requires(true) ensures(true) effects(pure)
{
  match @Option<Decimal>.0 {
    Some(@Decimal) -> string_concat("Some: ", nat_to_string(string_length(decimal_to_string(@Decimal.0)))),
    None -> "None"
  }
}

private fn show_ord(@Ordering -> @String)
  requires(true) ensures(true) effects(pure)
{
  match @Ordering.0 {
    Less -> "Less",
    Equal -> "Equal",
    Greater -> "Greater"
  }
}

private fn show_dec(@Decimal -> @String)
  requires(true) ensures(true) effects(pure)
{
  nat_to_string(string_length(decimal_to_string(@Decimal.0)))
}

private fn yes_no(@Bool -> @String)
  requires(true) ensures(true) effects(pure)
{
  if @Bool.0 then { "true" } else { "false" }
}

private fn nest(@String, @String, @Nat -> @String)
  requires(true) ensures(true) effects(pure)
{
  string_concat(string_repeat(@String.1, @Nat.0), string_repeat(@String.0, @Nat.0))
}

private fn dec(@String -> @Decimal)
  requires(true) ensures(true) effects(pure)
{
  match decimal_from_string(@String.0) {
    Some(@Decimal) -> @Decimal.0,
    None -> decimal_from_int(0)
  }
}

private fn squared(@Decimal, @Nat -> @Decimal)
  requires(true) ensures(true) decreases(@Nat.0) effects(pure)
{
  if @Nat.0 == 0 then { @Decimal.0 } else { squared(decimal_mul(@Decimal.0, @Decimal.0), @Nat.0 - 1) }
}

private fn deep_json(@Nat -> @Json)
  requires(true) ensures(true) decreases(@Nat.0) effects(pure)
{
  if @Nat.0 == 0 then { JNull } else { JArray([deep_json(@Nat.0 - 1)]) }
}

private fn deep_html(@Nat -> @HtmlNode)
  requires(true) ensures(true) decreases(@Nat.0) effects(pure)
{
  if @Nat.0 == 0 then { HtmlText("x") } else { HtmlElement("b", map_new(), [deep_html(@Nat.0 - 1)]) }
}

private fn deep_quote(@Nat -> @MdBlock)
  requires(true) ensures(true) decreases(@Nat.0) effects(pure)
{
  if @Nat.0 == 0 then { MdParagraph([MdText("x")]) } else { MdBlockQuote([deep_quote(@Nat.0 - 1)]) }
}

private fn deep_emph(@Nat -> @MdInline)
  requires(true) ensures(true) decreases(@Nat.0) effects(pure)
{
  if @Nat.0 == 0 then { MdText("x") } else { MdEmph([deep_emph(@Nat.0 - 1)]) }
}
"""

#: How deep and how wide an adversarial input is: far past every limit this
#: host or the browser's has (Python's recursion limit is 1,000 frames).
DEEP = 5000
WIDE = 20000

#: The largest finite `Float64` and the smallest positive one, as Vera
#: literals, which take no exponent.
HUGE = f"{int(1.7976931348623157e308)}.0"
TINY = "0." + "0" * 323 + "5"


@dataclass(frozen=True)
class Cell:
    """One adversarial input to one built-in."""

    #: The cause the input exercises, as the issue names it.
    cause: str
    #: A Vera expression of type `String` that calls the built-in on the
    #: input and renders the result.
    body: str
    #: Where the spec names a refusal for this input (`Decimal`'s range):
    #: the start of its message.  The program stops with it, as
    #: `host_error`, on every host.
    refusal: str = ""
    #: The hosts (``native``, ``browser``) on which the call still traps:
    #: the second part of #1502, each a strict xfail naming the cause.
    part2: tuple[str, ...] = ()
    #: A member found by this matrix and not fixed here: the hosts it fails
    #: on, and why (a strict xfail).
    found: tuple[tuple[str, ...], str] = ((), "")


#: `html_parse` of a decimal character reference of more than 4,300 digits:
#: `HTMLParser`'s `int()` raises Python's integer-string limit, which
#: `host_html_parse` catches as a `ValueError` and returns as the `Err`
#: message, `sys.set_int_max_str_digits()` and all; HTML gives U+FFFD.
_HTML_CHARREF = (("native",), "html_parse returns Python's integer-string-limit message "
                 "for a character reference of more than 4,300 digits (found by #1502's matrix)")


def _deep_html_text() -> str:
    return f'nest("<b>", "</b>", {DEEP})'


#: Every registered pure host import's adversarial inputs, by built-in.
CELLS: dict[str, tuple[Cell, ...]] = {
    # --- Regex: a Result; every cell returns Ok or Err ---------------------
    **{name: (
        Cell("repetition bound", f'{show}({call}("aaa", "a{{4294967296}}"{extra}))'),
        Cell("long numeral", f'{show}({call}("aaa", "a{{99999999999999999999999}}"{extra}))'),
        Cell("nesting depth", f'{show}({call}("aaa", nest("(", ")", {DEEP}){extra}))'),
        Cell("sibling width", f'{show}({call}("aaa", string_concat(string_repeat("a|", {WIDE}), "b"){extra}))'),
        Cell("missing group reference", f'{show}({call}("abc", "(?P=foo)b"{extra}))'),
    ) for name, call, show, extra in (
        ("regex_match", "regex_match", "show_rb", ""),
        ("regex_find", "regex_find", "show_ro", ""),
        ("regex_find_all", "regex_find_all", "show_ra", ""),
        ("regex_replace", "regex_replace", "show_rs", ', "x"'),
    )},
    # --- JSON ----------------------------------------------------------------
    "json_parse": (
        Cell("nesting depth", f'show_rj(json_parse(nest("[", "]", {DEEP})))'),
        Cell("nesting depth (objects)", f'show_rj(json_parse(string_concat(string_repeat("{{\\"k\\": ", {DEEP}), string_concat("1", string_repeat("}}", {DEEP})))))'),
        Cell("sibling width", f'show_rj(json_parse(string_concat("[", string_concat(string_repeat("{{\\"k\\": 1}},", {WIDE}), "1]"))))'),
        Cell("long numeral", 'show_rj(json_parse(string_repeat("7", 5000)))'),
        Cell("long numeral (negative)", 'show_rj(json_parse(string_concat("-", string_repeat("7", 5000))))'),
        Cell("long exponent", 'show_rj(json_parse(string_concat("1e", string_repeat("0", 5000))))'),
        Cell("extreme numeral", 'show_rj(json_parse("[1e999, 5e-324]"))'),
    ),
    "json_stringify": (
        Cell("nesting depth", f"nat_to_string(string_length(json_stringify(deep_json({DEEP}))))",
             part2=("native", "browser")),
        Cell("extreme numeral", f"json_stringify(JArray([JNumber({TINY}), JNumber({HUGE})]))"),
    ),
    # --- HTML ----------------------------------------------------------------
    "html_parse": (
        Cell("nesting depth", f"show_rh(html_parse({_deep_html_text()}))"),
        Cell("sibling width", f'show_rh(html_parse(string_repeat("<i>x</i>", {WIDE})))'),
        Cell("long numeral", 'show_rh(html_parse(string_concat("&#", string_concat(string_repeat("9", 5000), ";"))))',
             found=_HTML_CHARREF),
    ),
    "html_to_string": (
        Cell("nesting depth", f"nat_to_string(string_length(html_to_string(deep_html({DEEP}))))",
             part2=("native", "browser")),
    ),
    "html_text": (
        Cell("nesting depth", f"nat_to_string(string_length(html_text(deep_html({DEEP}))))",
             part2=("native", "browser")),
    ),
    "html_query": (
        Cell("nesting depth", f'nat_to_string(array_length(html_query(deep_html({DEEP}), "b")))',
             part2=("native", "browser")),
    ),
    # --- Markdown ------------------------------------------------------------
    "md_parse": (
        Cell("nesting depth", f'show_rm(md_parse(string_concat(string_repeat(">", {DEEP}), " x")))'),
        Cell("nesting depth (lists)", f'show_rm(md_parse(string_concat(string_repeat("- ", {DEEP}), "x")))'),
        Cell("sibling width", f'show_rm(md_parse(string_repeat("x\\n\\n", {WIDE})))'),
        Cell("long numeral", 'show_rm(md_parse(string_concat(string_repeat("9", 5000), ". x")))'),
    ),
    "md_render": (
        Cell("nesting depth", f"nat_to_string(string_length(md_render(deep_quote({DEEP}))))",
             part2=("native", "browser")),
        Cell("nesting depth (inline)", f"nat_to_string(string_length(md_render(MdParagraph([deep_emph({DEEP})]))))",
             part2=("native", "browser")),
    ),
    "md_has_heading": (
        Cell("nesting depth", f"yes_no(md_has_heading(deep_quote({DEEP}), 1))", part2=("native", "browser")),
    ),
    "md_has_code_block": (
        Cell("nesting depth", f'yes_no(md_has_code_block(deep_quote({DEEP}), "x"))', part2=("native", "browser")),
    ),
    "md_extract_code_blocks": (
        Cell("nesting depth", f'nat_to_string(array_length(md_extract_code_blocks(deep_quote({DEEP}), "x")))',
             part2=("native", "browser")),
    ),
    # --- Decimal -------------------------------------------------------------
    "decimal_from_string": (
        Cell("long exponent", 'show_od(decimal_from_string(string_concat("1e", string_repeat("0", 5000))))'),
        Cell("long exponent (out of range)", 'show_od(decimal_from_string(string_concat("1e", string_repeat("9", 5000))))'),
        Cell("long numeral", 'show_od(decimal_from_string(string_repeat("9", 100000)))'),
        Cell("extreme numeral", 'show_od(decimal_from_string("-12345e999999"))'),
    ),
    "decimal_div": (
        Cell("extreme numeral", 'show_od(decimal_div(dec("1e999999"), dec("1e-999999")))'),
        Cell("long numeral", 'show_od(decimal_div(dec(string_repeat("9", 10000)), dec("3")))'),
        Cell("extreme exponent", 'show_od(decimal_div(squared(dec("1e999999"), 39), squared(dec("1e-999999"), 39)))',
             refusal="decimal_div: the result's exponent is outside the range"),
    ),
    "decimal_add": (
        Cell("extreme numeral", 'show_dec(decimal_add(dec("12345e999999"), dec("-1e999999")))'),
        Cell("long numeral", 'show_dec(decimal_add(dec(string_repeat("9", 10000)), dec("1")))'),
    ),
    "decimal_sub": (
        Cell("extreme numeral", 'show_dec(decimal_sub(dec("-12345e999999"), dec("1e999999")))'),
    ),
    "decimal_mul": (
        Cell("extreme numeral", 'show_dec(decimal_mul(dec("12345e999999"), dec("12345e999999")))'),
        Cell("extreme exponent", 'show_dec(squared(dec("1e999999"), 40))',
             refusal="decimal_mul: the result's exponent is outside the range"),
    ),
    "decimal_neg": (
        Cell("extreme numeral", 'show_dec(decimal_neg(dec("12345e999999")))'),
    ),
    "decimal_abs": (
        Cell("extreme numeral", 'show_dec(decimal_abs(dec("-12345e999999")))'),
    ),
    "decimal_compare": (
        Cell("extreme numeral", 'show_ord(decimal_compare(dec("12345e999999"), dec("-1e-999999")))'),
        Cell("long numeral", 'show_ord(decimal_compare(dec(string_repeat("9", 10000)), dec(string_repeat("9", 9999))))'),
    ),
    "decimal_eq": (
        Cell("extreme numeral", 'yes_no(decimal_eq(dec("1e999999"), dec("10e999998")))'),
    ),
    "decimal_round": (
        Cell("extreme numeral", 'show_dec(decimal_round(dec("12345e999999"), 0 - 9223372036854775807))'),
        Cell("extreme numeral (places)", 'show_dec(decimal_round(dec("1.5"), 9223372036854775807))'),
    ),
    "decimal_to_float": (
        Cell("extreme numeral", 'float_to_string(decimal_to_float(dec("12345e999999")))'),
        Cell("extreme numeral (small)", 'float_to_string(decimal_to_float(dec("-1e-999999")))'),
    ),
    "decimal_to_string": (
        Cell("long numeral", 'nat_to_string(string_length(decimal_to_string(dec(string_repeat("9", 100000)))))'),
    ),
    "decimal_from_int": (
        Cell("extreme numeral", "show_dec(decimal_from_int(0 - 9223372036854775807 - 1))"),
    ),
    "decimal_from_float": (
        Cell("extreme numeral", f"show_dec(decimal_from_float({HUGE}))"),
        Cell("extreme numeral (small)", f"show_dec(decimal_from_float({TINY}))"),
    ),
    # --- Math: a NaN or an infinity, never a trap ------------------------------
    **{name: (
        Cell("extreme numeral", f"float_to_string({name}(0.0 - {HUGE}))"),
        Cell("non-finite", f"float_to_string({name}(infinity()))"),
        Cell("non-finite (NaN)", f"float_to_string({name}(nan()))"),
    ) for name in ("log", "log2", "log10", "sin", "cos", "tan", "asin", "acos", "atan")},
    "atan2": (
        Cell("non-finite", "float_to_string(atan2(nan(), infinity()))"),
        Cell("extreme numeral", f"float_to_string(atan2({HUGE}, {TINY}))"),
    ),
}


def _source(builtin: str) -> str:
    fns = "".join(
        f"\npublic fn c{i}(@Unit -> @Unit)\n  requires(true) ensures(true) effects(<IO>)\n"
        f"{{\n  IO.print({cell.body})\n}}\n"
        for i, cell in enumerate(CELLS[builtin]))
    return _HELPERS + fns


@functools.lru_cache(maxsize=None)
def _compiled(builtin: str) -> pipeline.Compiled:
    compiled = pipeline.compile(_source(builtin), file=f"{builtin}.vera")
    assert compiled.ok, compiled.diagnostics
    return compiled


def _host_builtins() -> set[str]:
    """Every built-in lowered through a host import: the pure host imports."""
    return {spec.name for spec in BUILTINS.values() if isinstance(spec.lowering, Host)}


def _cells() -> list[object]:
    params: list[object] = []
    for builtin in sorted(CELLS):
        for i, cell in enumerate(CELLS[builtin]):
            for host in ("native", "browser"):
                marks = []
                if host in cell.part2:
                    marks.append(pytest.mark.xfail(
                        strict=True,
                        reason=f"#1502 part 2: {builtin} still traps on {cell.cause} "
                               f"(a recursive tree walk, or html_query's rooting)"))
                if host in cell.found[0]:
                    marks.append(pytest.mark.xfail(strict=True, reason=cell.found[1]))
                params.append(pytest.param(
                    builtin, i, host, marks=marks,
                    id=f"{builtin}-{cell.cause.replace(' ', '_')}-{host}"))
    return params


# ---------------------------------------------------------------------------
# Running a cell
# ---------------------------------------------------------------------------


@dataclass
class Outcome:
    stdout: str = ""
    trapped: bool = False
    kind: str = ""
    message: str = ""
    extra: dict[str, object] = field(default_factory=dict)


def _native(builtin: str, i: int) -> Outcome:
    ran = pipeline.run(_compiled(builtin), f"c{i}")
    if ran.trap is not None:
        return Outcome(ran.trap.stdout, True, ran.trap.kind, str(ran.trap))
    return Outcome(ran.stdout)


def _browser(builtin: str, i: int, tmp_path: Path) -> Outcome:
    if NODE is None:
        pytest.skip("Node.js is not on PATH")
    wasm = tmp_path / f"{builtin}.wasm"
    wasm.write_bytes(_compiled(builtin).result.wasm_bytes)
    proc = subprocess.run(
        [NODE, "--experimental-wasm-exnref", str(HARNESS), str(wasm), "--fn", f"c{i}"],
        capture_output=True, text=True, encoding="utf-8", timeout=120, check=False)
    assert proc.returncode == 0, proc.stderr
    out = json.loads(proc.stdout)
    if out.get("error"):
        return Outcome(out.get("stdout", ""), True, out.get("trapKind") or "", out["error"])
    return Outcome(out.get("stdout", ""))


# ---------------------------------------------------------------------------
# The matrix
# ---------------------------------------------------------------------------


@pytest.mark.parametrize(("builtin", "i", "host"), _cells())
def test_a_host_builtin_returns_its_declared_type(
        builtin: str, i: int, host: str, tmp_path: Path) -> None:
    cell = CELLS[builtin][i]
    outcome = _native(builtin, i) if host == "native" else _browser(builtin, i, tmp_path)
    if cell.refusal:
        assert outcome.trapped, f"{builtin} returned {outcome.stdout!r} where §9.7.2 refuses"
        assert outcome.kind == "host_error", outcome
        assert outcome.message.startswith(cell.refusal), outcome.message
        return
    assert not outcome.trapped, f"{builtin} on {cell.cause} trapped: {outcome.kind} {outcome.message}"
    assert outcome.stdout, f"{builtin} on {cell.cause} printed nothing"
    for raw in _RAW:
        assert raw not in outcome.stdout, f"{builtin}'s failure value carries {raw!r}: {outcome.stdout[:300]}"


def test_every_registered_host_builtin_has_cells() -> None:
    """A new host built-in cannot join without adversarial inputs."""
    assert set(CELLS) == _host_builtins()
    assert all(CELLS[name] for name in CELLS)


def test_the_failure_valued_builtins_are_the_result_and_option_ones() -> None:
    """The registry derives the wrapper's set from each built-in's signature;
    this pins it, so a signature change that moves a built-in in or out is
    seen."""
    failing = {row.serves: host_failure(row) for row in HOST_IMPORTS if host_failure(row) is not None}
    assert failing == {
        "regex_match": Failure.ERR, "regex_find": Failure.ERR,
        "regex_find_all": Failure.ERR, "regex_replace": Failure.ERR,
        "json_parse": Failure.ERR, "html_parse": Failure.ERR, "md_parse": Failure.ERR,
        "decimal_div": Failure.NONE, "decimal_from_string": Failure.NONE,
    }


def test_the_browser_runtime_wraps_the_same_builtins() -> None:
    """The browser runtime's table of failure-valued imports is the
    registry's, each with its failure value."""
    text = (ROOT / "vera" / "browser" / "runtime.mjs").read_text(encoding="utf-8")
    block = text.split("const FAILURE_VALUED = new Map([\n")[1].split("]);\n")[0]
    rows = dict(re.findall(r'^  \["(\w+)", "(\w+)"\],$', block, re.MULTILINE))
    expected = {row.name: host_failure(row) for row in HOST_IMPORTS}
    assert rows == {name: f.value for name, f in expected.items() if f is not None}


# ---------------------------------------------------------------------------
# The reported instances
# ---------------------------------------------------------------------------

_REPRO = _HELPERS + r"""
public fn big_repeat(@Unit -> @String)
  requires(true) ensures(true) effects(pure)
{ show_rb(regex_match("a", "a{4294967296}")) }

public fn big_repeat_replace(@Unit -> @String)
  requires(true) ensures(true) effects(pure)
{ show_rs(regex_replace("a", "a{4294967296}", "b")) }

public fn missing_group(@Unit -> @String)
  requires(true) ensures(true) effects(pure)
{ show_rs(regex_replace("abc", "b", "\\g<foo>")) }

public fn missing_group_no_match(@Unit -> @String)
  requires(true) ensures(true) effects(pure)
{ show_rs(regex_replace("abc", "z", "\\g<foo>")) }

public fn long_integer(@Unit -> @String)
  requires(true) ensures(true) effects(pure)
{ show_rj(json_parse(string_repeat("1", 5000))) }

public fn deep_then_go_on(@Unit -> @Unit)
  requires(true) ensures(true) effects(<IO>)
{
  IO.print(show_rj(json_parse(nest("[", "]", 5000))));
  IO.print("|");
  IO.print(show_rh(html_parse(nest("<b>", "</b>", 5000))));
  IO.print("|");
  IO.print(show_rm(md_parse(string_concat(string_repeat(">", 5000), " x"))));
  IO.print("|");
  let @Json = deep_json(200);
  let @String = json_stringify(@Json.0);
  IO.print(nat_to_string(string_length(@String.0)));
  IO.print("|");
  IO.print(show_rj(json_parse(@String.0)))
}

public fn decimal_range(@Unit -> @String)
  requires(true) ensures(true) effects(pure)
{ show_od(decimal_div(squared(dec("1e999999"), 39), squared(dec("1e-999999"), 39))) }
"""


@functools.lru_cache(maxsize=None)
def _repro() -> pipeline.Compiled:
    compiled = pipeline.compile(_REPRO, file="repro.vera")
    assert compiled.ok, compiled.diagnostics
    return compiled


def test_repro_big_repeat_is_err() -> None:
    """`regex_match("a", "a{4294967296}")` ended the program with Python's
    `the repetition number is too large`."""
    ran = pipeline.run(_repro(), "big_repeat")
    assert ran.value == ("Err: invalid regex: a repetition count in the pattern is "
                         "larger than this host's regex engine allows")


def test_repro_big_repeat_replace_is_err() -> None:
    ran = pipeline.run(_repro(), "big_repeat_replace")
    assert ran.value == ("Err: invalid regex: a repetition count in the pattern is "
                         "larger than this host's regex engine allows")


@pytest.mark.parametrize("fn", ["missing_group", "missing_group_no_match"])
def test_repro_missing_group_replacement_is_err(fn: str) -> None:
    """A replacement naming a group the pattern lacks (`\\g<foo>`) ended
    the program with `unknown group name 'foo'`, whether or not the pattern
    matched; `\\1` already returned `Err`."""
    ran = pipeline.run(_repro(), fn)
    assert ran.value == ("Err: invalid replacement: it refers to a group the "
                         "pattern does not define")


def test_repro_json_long_integer_has_the_pinned_message() -> None:
    """§9.7.1 pins one message for a number that overflows `Float64`; a
    5,000-digit integer returned Python's integer-string limit, which told
    the reader to call `sys.set_int_max_str_digits()`."""
    from vera.wasm.json_serde import non_finite_number_message

    ran = pipeline.run(_repro(), "long_integer")
    assert ran.value == "Err: " + non_finite_number_message("Infinity")


def test_repro_the_module_goes_on_after_a_caught_failure(monkeypatch: pytest.MonkeyPatch) -> None:
    """A `RecursionError` caught mid-marshalling leaves the module usable:
    the roots the host pushed are released, and a later allocation and a
    collection (one on every allocation, under eager GC) run correctly."""
    monkeypatch.setenv("VERA_EAGER_GC", "1")
    compiled = pipeline.compile(_REPRO, file="repro_eager.vera")
    assert compiled.ok
    ran = pipeline.run(compiled, "deep_then_go_on")
    parts = ran.stdout.split("|")
    assert parts[0] == ("Err: json_parse cannot process this input on this host: "
                        "it is nested more deeply than this host can follow")
    assert parts[1] == ("Err: html_parse cannot process this input on this host: "
                        "it is nested more deeply than this host can follow")
    assert parts[2] == ("Err: md_parse cannot process this input on this host: "
                        "it is nested more deeply than this host can follow")
    assert parts[3] == str(len("[" * 200 + "null" + "]" * 200))
    assert parts[4] == "Ok: array"


def test_repro_a_named_refusal_passes_the_boundary() -> None:
    """`decimal_div` returns `Option`, but its range refusal (§9.7.2) is a
    `host_error` the spec states, and the wrapper does not turn it into
    `None`."""
    ran = pipeline.run(_repro(), "decimal_range")
    assert ran.trap is not None
    assert ran.trap.kind == "host_error"
    assert str(ran.trap).startswith("decimal_div: the result's exponent is outside the range")


def test_repro_the_debug_flag_reraises(monkeypatch: pytest.MonkeyPatch) -> None:
    """`VERA_DEBUG_HOST_ERRORS=1` re-raises the host's own exception
    (ENVIRONMENT.md), past the wrapper as past `execute()`'s conversion."""
    monkeypatch.setenv("VERA_DEBUG_HOST_ERRORS", "1")
    with pytest.raises(RecursionError):
        pipeline.run(_repro(), "deep_then_go_on")


def test_repro_the_wrapper_passes_the_runtime_trap_types() -> None:
    """The runtime's own trap types, an assertion, `KeyboardInterrupt` and
    `SystemExit` leave the wrapper as they entered it."""
    import wasmtime

    from vera.runtime.boundary import HostRefusal, failure_valued

    for exc in (wasmtime.WasmtimeError("out of bounds memory access"),
                HostRefusal("decimal_div: refused"), AssertionError("invariant"),
                KeyboardInterrupt(), SystemExit(3)):
        def raising(_caller: object, *_args: object, exc: BaseException = exc) -> int:
            raise exc

        bound = failure_valued("regex_match", Failure.ERR, raising)
        with pytest.raises(type(exc)):
            bound({})


# ---------------------------------------------------------------------------
# `Random.random_int(low, high)` with `low > high` (left for a verifier change)
# ---------------------------------------------------------------------------

_RANDOM = """\
public fn main(@Unit -> @Int)
  requires(true) ensures(true) effects(<Random>)
{
  Random.random_int(5, 1)
}
"""

_RANDOM_REASON = (
    "#1502: an effect operation has no declared precondition to obligate "
    "(the verifier walks a qualified call's arguments only), so "
    "`Random.random_int`'s `requires(@Int.0 <= @Int.1)` (spec §12.4.5.1) "
    "needs a verifier change, left out of this fix")


@pytest.mark.xfail(strict=True, reason=_RANDOM_REASON)
def test_repro_random_int_reversed_bounds_is_obligated() -> None:
    verified = pipeline.verify(_RANDOM, file="random.vera")
    assert any(d.error_code == "E501" for d in verified.diagnostics)


@pytest.mark.xfail(strict=True, reason=_RANDOM_REASON)
def test_repro_random_int_reversed_bounds_native() -> None:
    ran = pipeline.run(_RANDOM, "main", file="random.vera")
    assert ran.trap is not None and ran.trap.kind == "contract_violation"


@pytest.mark.xfail(strict=True, reason=_RANDOM_REASON)
def test_repro_random_int_reversed_bounds_wasi(tmp_path: Path) -> None:
    src = tmp_path / "random.vera"
    src.write_text(_RANDOM.replace("@Unit -> @Int", "-> @Int"), encoding="utf-8")
    result = pipeline.cli("run", "--target", "wasi-p2", "--json", src)
    envelope = json.loads(result.stdout)
    assert not envelope["ok"]
    assert envelope["diagnostics"][0]["trap_kind"] == "contract_violation"


@pytest.mark.xfail(strict=True, reason=_RANDOM_REASON)
def test_repro_random_int_reversed_bounds_browser(tmp_path: Path) -> None:
    if NODE is None:
        pytest.skip("Node.js is not on PATH")
    compiled = pipeline.compile(_RANDOM, file="random.vera")
    wasm = tmp_path / "random.wasm"
    wasm.write_bytes(compiled.result.wasm_bytes)
    proc = subprocess.run(
        [NODE, "--experimental-wasm-exnref", str(HARNESS), str(wasm), "--fn", "main"],
        capture_output=True, text=True, encoding="utf-8", timeout=120, check=False)
    out = json.loads(proc.stdout)
    assert out.get("trapKind") == "contract_violation"
