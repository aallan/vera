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
value of the declared type, or a refusal the spec names.  The cells of the
total-signature tree built-ins (`json_stringify`, `html_to_string`,
`html_text`, `html_query` and the Markdown render and queries) pass since
the second part of #1502 made every JSON, HTML and Markdown tree walk
iterative, its roots in a heap block (`tests/test_tree_walks_1502.py` is
that part's own instrument, by depth and width).

The reported instances are unparametrised `repro` tests.
"""

from __future__ import annotations

import functools
import json
import re
import shutil
import subprocess
from collections.abc import Callable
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
        "vera/runtime/html.py",
        "vera/runtime/decimal.py",
        "vera/runtime/heap.py",
        "vera/codegen/api.py",
        "vera/browser/runtime.mjs",
    ]),
]


@pytest.fixture(autouse=True)
def _finalizers_at_the_recursion_limit(monkeypatch: pytest.MonkeyPatch) -> None:
    """A `RecursionError` deep in a host's parse runs wasmtime's own
    finalizers (`Managed.__del__`) at the recursion limit, where they fail
    and Python reports each as an ignored exception (`md_parse` of 5,000
    nested quotes: the Markdown parser is a recursive descent).  pytest's
    own hook fails to format them there too, which no warning filter
    reaches, so this file's tests, which provoke the depth on purpose, take
    the reports.  The tree walks themselves are iterative (#1502 part 2)."""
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

private fn wrap_json(@Json, @Nat -> @Json)
  requires(true) ensures(true) decreases(@Nat.0) effects(pure)
{
  if @Nat.0 == 0 then { @Json.0 } else { wrap_json(JArray([@Json.0]), @Nat.0 - 1) }
}

private fn deep_json(@Nat -> @Json)
  requires(true) ensures(true) effects(pure)
{ wrap_json(JNull, @Nat.0) }

private fn wrap_html(@HtmlNode, @Nat -> @HtmlNode)
  requires(true) ensures(true) decreases(@Nat.0) effects(pure)
{
  if @Nat.0 == 0 then { @HtmlNode.0 } else { wrap_html(HtmlElement("b", map_new(), [@HtmlNode.0]), @Nat.0 - 1) }
}

private fn deep_html(@Nat -> @HtmlNode)
  requires(true) ensures(true) effects(pure)
{ wrap_html(HtmlText("x"), @Nat.0) }

private fn wrap_quote(@MdBlock, @Nat -> @MdBlock)
  requires(true) ensures(true) decreases(@Nat.0) effects(pure)
{
  if @Nat.0 == 0 then { @MdBlock.0 } else { wrap_quote(MdBlockQuote([@MdBlock.0]), @Nat.0 - 1) }
}

private fn deep_quote(@Nat -> @MdBlock)
  requires(true) ensures(true) effects(pure)
{ wrap_quote(MdParagraph([MdText("x")]), @Nat.0) }

private fn wrap_emph(@MdInline, @Nat -> @MdInline)
  requires(true) ensures(true) decreases(@Nat.0) effects(pure)
{
  if @Nat.0 == 0 then { @MdInline.0 } else { wrap_emph(MdEmph([@MdInline.0]), @Nat.0 - 1) }
}

private fn deep_emph(@Nat -> @MdInline)
  requires(true) ensures(true) effects(pure)
{ wrap_emph(MdText("x"), @Nat.0) }
"""

#: How deep and how wide an adversarial input is: far past every limit this
#: host or the browser's has (Python's recursion limit is 1,000 frames).
#: The deep trees are built by tail calls, which run in constant shadow
#: space: a builder that recursed 5,000 deep would overflow the module's
#: own shadow stack (4,096 roots) before any host saw the tree.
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
    #: A member found by this matrix and not fixed here: the hosts it fails
    #: on, and why (a strict xfail).
    found: tuple[tuple[str, ...], str] = ((), "")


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
        Cell("nesting depth", f"nat_to_string(string_length(json_stringify(deep_json({DEEP}))))"),
        Cell("extreme numeral", f"json_stringify(JArray([JNumber({TINY}), JNumber({HUGE})]))"),
    ),
    # --- HTML ----------------------------------------------------------------
    "html_parse": (
        Cell("nesting depth", f"show_rh(html_parse({_deep_html_text()}))"),
        Cell("sibling width", f'show_rh(html_parse(string_repeat("<i>x</i>", {WIDE})))'),
        Cell("long numeral", 'show_rh(html_parse(string_concat("&#", string_concat(string_repeat("9", 5000), ";"))))'),
        Cell("long numeral (leading zeros)",
             'show_rh(html_parse(string_concat("&#", string_concat(string_repeat("0", 5000), "65;"))))'),
        Cell("long numeral (hex)", 'show_rh(html_parse(string_concat("&#x", string_concat(string_repeat("f", 5000), ";"))))'),
        Cell("long numeral (attribute)",
             'show_rh(html_parse(string_concat("<a title=\\"&#", string_concat(string_repeat("9", 5000), ";\\">x</a>"))))'),
    ),
    "html_to_string": (
        Cell("nesting depth", f"nat_to_string(string_length(html_to_string(deep_html({DEEP}))))"),
    ),
    "html_text": (
        Cell("nesting depth", f"nat_to_string(string_length(html_text(deep_html({DEEP}))))"),
    ),
    "html_query": (
        Cell("nesting depth", f'nat_to_string(array_length(html_query(deep_html({DEEP}), "b")))'),
    ),
    # --- Markdown ------------------------------------------------------------
    "md_parse": (
        Cell("nesting depth", f'show_rm(md_parse(string_concat(string_repeat(">", {DEEP}), " x")))'),
        Cell("nesting depth (lists)", f'show_rm(md_parse(string_concat(string_repeat("- ", {DEEP}), "x")))'),
        Cell("sibling width", f'show_rm(md_parse(string_repeat("x\\n\\n", {WIDE})))'),
        Cell("long numeral", 'show_rm(md_parse(string_concat(string_repeat("9", 5000), ". x")))'),
    ),
    "md_render": (
        Cell("nesting depth", f"nat_to_string(string_length(md_render(deep_quote({DEEP}))))"),
        Cell("nesting depth (inline)", f"nat_to_string(string_length(md_render(MdParagraph([deep_emph({DEEP})]))))"),
    ),
    "md_has_heading": (
        Cell("nesting depth", f"yes_no(md_has_heading(deep_quote({DEEP}), 1))"),
    ),
    "md_has_code_block": (
        Cell("nesting depth", f'yes_no(md_has_code_block(deep_quote({DEEP}), "x"))'),
    ),
    "md_extract_code_blocks": (
        Cell("nesting depth", f'nat_to_string(array_length(md_extract_code_blocks(deep_quote({DEEP}), "x")))'),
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
  IO.print(show_rj(json_parse(string_concat(string_repeat("[", 1000000), string_repeat("]", 1000000)))));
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
    """A `RecursionError` caught in a library's parse leaves the module
    usable, and a tree deeper than the shadow stack has slots is marshalled
    whole: a later allocation and a collection (one on every allocation,
    under eager GC) run correctly.

    Each depth is one every supported host agrees on.  `json.loads` gives
    up where the interpreter's C recursion check stops it, which differs by
    platform and Python version (CPython 3.11 counts against
    `sys.getrecursionlimit()`, 1,000; 3.12 and 3.13 against a C limit of
    10,000 on Linux and macOS and 3,000 on Windows; 3.14 against the
    thread's own stack, about 116,000 levels in an 8 MiB stack), so a
    million levels is refused on every one, and the 200 levels the last
    call parses are well under every one.  The HTML parser has no depth,
    so 5,000 levels return `Ok` everywhere; the Markdown parser
    (`vera.markdown`, a recursive descent) counts Python frames against
    the same limit of 1,000 on every platform and version, so 5,000 levels
    are refused everywhere."""
    monkeypatch.setenv("VERA_EAGER_GC", "1")
    compiled = pipeline.compile(_REPRO, file="repro_eager.vera")
    assert compiled.ok
    ran = pipeline.run(compiled, "deep_then_go_on")
    parts = ran.stdout.split("|")
    assert parts[0] == ("Err: json_parse cannot process this input on this host: "
                        "it is nested more deeply than this host can follow")
    assert parts[1] == "Ok"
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

    from vera.runtime import RuntimeInvariantError

    for exc in (wasmtime.WasmtimeError("out of bounds memory access"),
                HostRefusal("decimal_div: refused"), AssertionError("invariant"),
                RuntimeInvariantError("the module exports no vera.gc_sp"),
                KeyboardInterrupt(), SystemExit(3)):
        def raising(_caller: object, *_args: object, exc: BaseException = exc) -> int:
            raise exc

        bound = failure_valued("regex_match", Failure.ERR, raising)
        with pytest.raises(type(exc)):
            bound({})


# ---------------------------------------------------------------------------
# A runtime invariant inside a failure-valued import stops the program
# ---------------------------------------------------------------------------
#
# The boundary converts what the host raises on its INPUT; the runtime's own
# state is not the input.  Each cell breaks one invariant inside one wrapped
# import, by editing the compiled module's text (an export taken away, a
# handle the host never issued, a range past the end of memory), and runs the
# edited module on both hosts: the program stops, with the kind and the defect
# named, and never takes the failure value.  At the base of #1502's second
# round each of these returned `Err` or `None` on at least one host.

_INVARIANT_SRC = r"""
public fn jp(@Unit -> @Unit)
  requires(true) ensures(true) effects(<IO>)
{
  IO.print(match json_parse("{\"k\": [1, 2]}") { Ok(@Json) -> json_type(@Json.0), Err(@String) -> string_concat("Err: ", @String.0) })
}

public fn dfs(@Unit -> @Unit)
  requires(true) ensures(true) effects(<IO>)
{
  IO.print(match decimal_from_string("1.5") { Some(@Decimal) -> decimal_to_string(@Decimal.0), None -> "None" })
}

public fn dd(@Unit -> @Unit)
  requires(true) ensures(true) effects(<IO>)
{
  IO.print(match decimal_div(decimal_from_int(1), decimal_from_int(3)) { Some(@Decimal) -> decimal_to_string(@Decimal.0), None -> "None" })
}

public fn rm(@Unit -> @Unit)
  requires(true) ensures(true) effects(<IO>)
{
  IO.print(match regex_match("abc", "b") { Ok(@Bool) -> if @Bool.0 then { "Ok(true)" } else { "Ok(false)" }, Err(@String) -> string_concat("Err: ", @String.0) })
}
"""


def _edit(pattern: str, replacement: str) -> Callable[[str], str]:
    """The module text with the first match of *pattern* replaced; a module
    without one is the test's own error."""
    def edit(wat: str) -> str:
        edited, n = re.subn(pattern, replacement, wat, count=1)
        assert n == 1, f"the module has no {pattern!r}"
        return edited
    return edit


def _drop(line: str) -> Callable[[str], str]:
    """The module text without *line*."""
    return _edit(re.escape(line), "")


def _forged_args(call: str, *args: int) -> Callable[[str], str]:
    """The module text with the i32 arguments of the first ``call`` replaced
    by *args*."""
    pushes = "".join(f"    i32.const {a}\n" for a in args)
    return _edit(re.escape(f"    call {call}\n"),
                 "    drop\n" * len(args) + pushes + f"    call {call}\n")


@dataclass(frozen=True)
class Invariant:
    """One runtime invariant broken inside one failure-valued import."""

    #: The function of `_INVARIANT_SRC` that calls the import.
    fn: str
    #: The module text, broken.
    edit: Callable[[str], str]
    #: The trap kind the program stops with, on both hosts.
    kind: str
    #: Text the message holds on both hosts (empty: the kind's own).
    names: str


INVARIANTS: dict[str, Invariant] = {
    "missing $gc_stack_limit (json_parse)": Invariant(
        "jp", _drop('(export "vera.gc_stack_limit") '), "host_error", "gc_stack_limit"),
    "missing map export (json_parse)": Invariant(
        "jp", _drop('  (export "map_from_arrays$ks_vb" (func $map_from_arrays$ks_vb))\n'),
        "host_error", "map_from_arrays$ks_vb"),
    "missing register_wrapper (decimal_from_string)": Invariant(
        "dfs", _drop('  (export "vera.register_wrapper" (func $register_wrapper))\n'),
        "host_error", "register_wrapper"),
    "missing allocator (json_parse)": Invariant(
        "jp", _drop('  (export "vera.alloc" (func $alloc))\n'), "host_error", "vera.alloc"),
    "negative shadow-stack pointer (json_parse)": Invariant(
        "jp", _edit(r'(\(export "vera\.gc_sp"\) \(mut i32\) \(i32\.const )\d+', r"\g<1>-8"),
        "host_error", "shadow-stack pointer is negative"),
    "stale Decimal handle (decimal_div)": Invariant(
        "dd", _forged_args("$vera.decimal_div", 99999, 99998), "host_error",
        "Decimal handle 99999 names no value"),
    "string past the end of memory (json_parse)": Invariant(
        "jp", _forged_args("$vera.json_parse", 2147483000, 100), "out_of_bounds", ""),
    "pattern past the end of memory (regex_match)": Invariant(
        "rm", _forged_args("$vera.regex_match", 0, 0, 2147483000, 100), "out_of_bounds", ""),
}


@functools.lru_cache(maxsize=None)
def _invariant_module(name: str) -> tuple[object, bytes]:
    """The module with invariant *name* broken: its result for the native
    host and its bytes for the browser."""
    import dataclasses

    import wasmtime

    compiled = pipeline.compile(_INVARIANT_SRC, file="invariant.vera")
    assert compiled.ok, compiled.diagnostics
    wat = INVARIANTS[name].edit(compiled.wat)
    wasm = wasmtime.wat2wasm(wat)
    return dataclasses.replace(compiled.result, wat=wat, wasm_bytes=wasm), wasm


def _invariant_cells() -> list[object]:
    return [pytest.param(name, host, id=f"{name.split(' (')[0].replace(' ', '_')}-{host}")
            for name in INVARIANTS for host in ("native", "browser")]


@pytest.mark.parametrize(("name", "host"), _invariant_cells())
def test_a_runtime_invariant_inside_a_failure_valued_import_stops_the_program(
        name: str, host: str, tmp_path: Path) -> None:
    invariant = INVARIANTS[name]
    module, wasm = _invariant_module(name)
    if host == "native":
        ran = pipeline.run(module, invariant.fn)  # type: ignore[arg-type]
        outcome = (Outcome(ran.trap.stdout, True, ran.trap.kind, str(ran.trap))
                   if ran.trap is not None else Outcome(ran.stdout))
    else:
        if NODE is None:
            pytest.skip("Node.js is not on PATH")
        path = tmp_path / "invariant.wasm"
        path.write_bytes(wasm)
        proc = subprocess.run(
            [NODE, "--experimental-wasm-exnref", str(HARNESS), str(path), "--fn", invariant.fn],
            capture_output=True, text=True, encoding="utf-8", timeout=120, check=False)
        out = json.loads(proc.stdout)
        outcome = (Outcome(out.get("stdout", ""), True, out.get("trapKind") or "", out["error"])
                   if out.get("error") else Outcome(out.get("stdout", "")))
    assert outcome.trapped, f"{name} on {host} took a value: {outcome.stdout!r}"
    assert outcome.kind == invariant.kind, outcome
    assert invariant.names in outcome.message, outcome.message


def test_every_runtime_state_raise_in_the_heap_is_the_invariant_type() -> None:
    """A `raise` in `vera/runtime/heap.py` is the runtime's own state, and is
    a `RuntimeInvariantError` the boundary passes, bar three named here: the
    out-of-bounds containment, a `wasmtime.WasmtimeError` the boundary
    already passes; the shadow-stack window's overflow on a large valid input
    (#692), a property of the input this host's window cannot hold; and the
    serve driver's two layout checks, which run outside any host import."""
    import ast

    tree = ast.parse((ROOT / "vera" / "runtime" / "heap.py").read_text(encoding="utf-8"))
    raised: dict[str, int] = {}
    for node in ast.walk(tree):
        if isinstance(node, ast.Raise) and isinstance(node.exc, ast.Call):
            func = node.exc.func
            name = func.attr if isinstance(func, ast.Attribute) else getattr(func, "id", "?")
            raised[name] = raised.get(name, 0) + 1
    assert set(raised) == {"RuntimeInvariantError", "WasmtimeError", "ShadowStackOverflow", "ValueError"}, raised
    assert raised["ValueError"] == 2, "only build_request_adt's and decode_response_adt's layout checks"
    assert raised["ShadowStackOverflow"] == 1


def test_repro_browser_regex_memory_exhaustion_is_the_boundary_sentence(tmp_path: Path) -> None:
    """A replacement that makes a string longer than V8 will allocate threw
    `RangeError: Invalid string length` inside the browser's regex binding,
    which returned it as `invalid regex: Invalid string length`, a pattern
    refusal it is not; the native host names memory exhaustion with the
    boundary's sentence, and so does the browser now.  Browser only: the
    native host would build the 600-million-character string."""
    if NODE is None:
        pytest.skip("Node.js is not on PATH")
    source = _HELPERS + """
public fn main(@Unit -> @Unit)
  requires(true) ensures(true) effects(<IO>)
{
  IO.print(show_rs(regex_replace(string_repeat("a", 1048576), "a+", string_repeat("$&", 600))))
}
"""
    compiled = pipeline.compile(source, file="regex_memory.vera")
    assert compiled.ok, compiled.diagnostics
    wasm = tmp_path / "regex_memory.wasm"
    wasm.write_bytes(compiled.result.wasm_bytes)
    proc = subprocess.run(
        [NODE, "--experimental-wasm-exnref", str(HARNESS), str(wasm), "--fn", "main"],
        capture_output=True, text=True, encoding="utf-8", timeout=120, check=False)
    out = json.loads(proc.stdout)
    assert out.get("stdout") == ("Err: regex_replace cannot process this input on this host: "
                                 "it needs more memory than this host can allocate"), out


#: Each cause the boundary names, as the Python host raises it and as V8
#: throws it: the two runtimes must give the same sentence (spec §12.7.4).
_CAUSES = {
    "nesting": (RecursionError, "new RangeError('Maximum call stack size exceeded')"),
    "reachable values": ("ShadowStackOverflow", "new ShadowStackOverflow('full')"),
    "memory (string)": (MemoryError, "new RangeError('Invalid string length')"),
    "memory (buffer)": (MemoryError, "new RangeError('Array buffer allocation failed')"),
    "memory (array)": (MemoryError, "new RangeError('Invalid array length')"),
    "memory (BigInt)": (MemoryError, "new RangeError('Maximum BigInt size exceeded')"),
    "anything else": (ValueError, "new TypeError('x')"),
    "an argument out of range": (ValueError, "new RangeError('Invalid count value: -1')"),
}


@pytest.mark.parametrize("cause", list(_CAUSES))
def test_both_runtimes_give_the_same_sentence_for_a_cause(cause: str, tmp_path: Path) -> None:
    """The browser's `refusalMessage`, run in Node on the error V8 throws
    for the cause, against the Python host's `refusal_message` on the
    exception Python raises for it."""
    if NODE is None:
        pytest.skip("Node.js is not on PATH")
    from vera.runtime.boundary import refusal_message
    from vera.runtime.heap import ShadowStackOverflow

    py_type, js_exc = _CAUSES[cause]
    exc_type = ShadowStackOverflow if py_type == "ShadowStackOverflow" else py_type
    assert isinstance(exc_type, type)
    expected = refusal_message("json_parse", exc_type("full"))
    runtime = (ROOT / "vera" / "browser" / "runtime.mjs").read_text(encoding="utf-8")

    def lift(start: str, end: str) -> str:
        begin = runtime.index(start)
        return runtime[begin:runtime.index(end, begin) + len(end)]

    script = "\n".join((
        lift("class ShadowStackOverflow extends Error {", "\n}\n"),
        lift("const ALLOCATION_FAILED =", ";\n"),
        lift("function refusalMessage(builtin, e) {", "\n}\n"),
        f"process.stdout.write(refusalMessage('json_parse', {js_exc}));",
    ))
    probe = tmp_path / "cause.mjs"
    probe.write_text(script, encoding="utf-8")
    proc = subprocess.run([NODE, str(probe)], capture_output=True, text=True,
                          encoding="utf-8", timeout=60, check=False)
    assert proc.returncode == 0, proc.stderr
    assert proc.stdout == expected


# ---------------------------------------------------------------------------
# A host that caught an exception and returned its text
# ---------------------------------------------------------------------------
#
# The class of the `json_parse` long-integer row and the `html_parse` long
# character reference: a host binding caught a library's exception before the
# boundary saw it and returned the library's text as its `Err`.  Each cell
# makes the library raise an exception carrying a sentinel text on an ordinary
# input, and requires the `Err` to carry the boundary's message, not the
# sentinel.  A text the spec gives the built-in (an invalid pattern's, a
# malformed JSON document's) is not in the class.

_SENTINEL = "a library's own words"


def _raise_sentinel(*_args: object, **_kwargs: object) -> object:
    raise ValueError(_SENTINEL)


_CAUGHT = {
    "json_parse": ("vera.wasm.json_serde.parse_int_literal", 'show_rj(json_parse("[1]"))'),
    "md_parse": ("vera.markdown.parse_markdown", 'show_rm(md_parse("x"))'),
    "html_parse": ("html.unescape", 'show_rh(html_parse("a &amp; b"))'),
}


@pytest.mark.parametrize("builtin", list(_CAUGHT))
def test_a_library_exception_reaches_the_boundary(builtin: str, monkeypatch: pytest.MonkeyPatch) -> None:
    target, body = _CAUGHT[builtin]
    monkeypatch.setattr(target, _raise_sentinel)
    source = _HELPERS + f"""
public fn main(@Unit -> @String)
  requires(true) ensures(true) effects(pure)
{{
  {body}
}}
"""
    ran = pipeline.run(source, "main", file=f"caught_{builtin}.vera")
    assert ran.value == (f"Err: {builtin} cannot process this input on this host: "
                         "this host's implementation failed on it")


_CHARREFS = _HELPERS + r"""
private fn text_of(@Result<HtmlNode, String> -> @String)
  requires(true) ensures(true) effects(pure)
{
  match @Result<HtmlNode, String>.0 {
    Ok(@HtmlNode) -> html_text(@HtmlNode.0),
    Err(@String) -> string_concat("Err: ", @String.0)
  }
}

public fn long_decimal(@Unit -> @String)
  requires(true) ensures(true) effects(pure)
{ text_of(html_parse(string_concat("<p>&#", string_concat(string_repeat("9", 5000), ";</p>")))) }

public fn long_zeros(@Unit -> @String)
  requires(true) ensures(true) effects(pure)
{ text_of(html_parse(string_concat("<p>&#", string_concat(string_repeat("0", 5000), "65;</p>")))) }

public fn long_hex(@Unit -> @String)
  requires(true) ensures(true) effects(pure)
{ text_of(html_parse(string_concat("<p>&#x", string_concat(string_repeat("F", 5000), "</p>")))) }

public fn long_attribute(@Unit -> @String)
  requires(true) ensures(true) effects(pure)
{
  match html_parse(string_concat("<a title=\"&#", string_concat(string_repeat("9", 5000), ";\">x</a>"))) {
    Ok(@HtmlNode) -> match html_attr(@HtmlNode.0, "title") { Some(@String) -> @String.0, None -> "None" },
    Err(@String) -> string_concat("Err: ", @String.0)
  }
}
"""


@pytest.mark.parametrize(("fn", "expected"), [
    pytest.param(fn, expected, id=fn) for fn, expected in (
        ("long_decimal", "\ufffd"), ("long_zeros", "A"), ("long_hex", "\ufffd"), ("long_attribute", "\ufffd"))
])
def test_repro_html_long_character_reference_is_read(fn: str, expected: str) -> None:
    """`html_parse` of a numeric character reference of more than 4,300
    digits returned Python's integer-string limit as its `Err`, advice to
    call `sys.set_int_max_str_digits()` and all.  The HTML standard reads a
    reference past U+10FFFF as U+FFFD, as the parser does for a shorter one,
    and leading zeros leave its value."""
    compiled = pipeline.compile(_CHARREFS, file="charrefs.vera")
    assert compiled.ok, compiled.diagnostics
    assert pipeline.run(compiled, fn).value == expected


def _charref_forms() -> list[str]:
    values = (0, 9, 10, 0x41, 0x7F, 0x80, 0x9F, 0xA0, 0xD7FF, 0xD800, 0xDFFF, 0xE000, 0xFFFD,
              0x10FFFF, 0x110000, 99_999_999, 100_000_000, 0xFFFF_FFFF, 0x1_0000_0000)
    forms = []
    for v in values:
        for digits in (str(v), f"x{v:x}", f"X{v:X}"):
            for zeros in (0, 1, 7):
                head = digits[0] if digits[0] in "xX" else ""
                body = digits[len(head):]
                for tail in (";", "", " t"):
                    forms.append(f"&#{head}{'0' * zeros}{body}{tail}")
    return forms


def test_bounded_unescape_is_html_unescape_where_that_reads_the_reference() -> None:
    """Every numeric reference shape `html.unescape` reads (decimal, `x`,
    `X`, leading zeros, with and without its `;`, values across the
    replacement boundaries) unescapes as it did; the bounded reading only
    differs where `int()` would refuse the digits."""
    import html

    from vera.runtime.html import bounded_unescape

    for form in _charref_forms():
        assert bounded_unescape(form) == html.unescape(form), form
        assert bounded_unescape(f"a{form}b&amp;") == html.unescape(f"a{form}b&amp;"), form
    for long in ("&#" + "0" * 5000 + "65;", "&#x" + "0" * 5000 + "41", "&#" + "9" * 5000 + ";",
                 "&#x" + "f" * 5000):
        short = "&#" + ("x" if "x" in long else "") + long[2 + ("x" in long):].lstrip("0")
        expected = "\ufffd" if len(short.strip("&#x;")) > 8 else html.unescape(short)
        assert bounded_unescape(long) == expected, long[:20]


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
