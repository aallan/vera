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
value of the declared type, or a refusal the spec names.  The HTML
functions are the library's now and not host imports (#1731), so they are
not cells here; `tests/test_html_in_module_1731.py` and
`tests/test_html_parse_in_module_1731.py` run them on a tree 20,000 deep.

The reported instances are unparametrised `repro` tests.
"""

from __future__ import annotations

import functools
import json
import re
import subprocess
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path

import pytest

from tests import pipeline
from tests.node_helpers import (
    HAS_EXNREF, NEEDS_NODE_REASON, NODE, harness_command, node_command,
)
from vera.builtins import BUILTINS, HOST_IMPORTS, Failure, Host, host_failure

pytestmark = [
    pytest.mark.matrix(decides=[
        "vera/runtime/boundary.py",
        "vera/runtime/regex.py",
        "vera/runtime/decimal.py",
        "vera/runtime/heap.py",
        "vera/codegen/api.py",
        "vera/browser/runtime.mjs",
    ]),
]

ROOT = Path(__file__).resolve().parent.parent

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
    #: A member found by this matrix and not fixed here: the hosts it fails
    #: on, and why (a strict xfail).
    found: tuple[tuple[str, ...], str] = ((), "")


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
    # The ten maths functions are no longer host imports (#1731): the module
    # defines them, and tests/test_maths_in_module_1731.py runs their
    # non-finite and extreme arguments on every host.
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
    if not HAS_EXNREF:
        pytest.skip(NEEDS_NODE_REASON)
    wasm = tmp_path / f"{builtin}.wasm"
    wasm.write_bytes(_compiled(builtin).result.wasm_bytes)
    proc = subprocess.run(
        harness_command(wasm, "--fn", f"c{i}"),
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

public fn fail_then_go_on(@Unit -> @Unit)
  requires(true) ensures(true) effects(<IO>)
{
  IO.print(show_ra(regex_find_all("abab", "a")));
  IO.print("|");
  IO.print(show_ra(regex_find_all("abab", "b")));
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
    ran = pipeline.run(_repro(), "long_integer")
    assert ran.value == (
        "Err: json_parse: the number at byte 0 overflows to Infinity, which "
        "JSON cannot represent \u2014 RFC 8259 \u00a76 lets an implementation "
        "set limits on the range of numbers it accepts, and Vera's accepted "
        "range is the finite Float64 values.  Keep the magnitude at or below "
        "1.7976931348623157e308, or carry the value as a string.")


def test_repro_the_module_goes_on_after_a_caught_failure(monkeypatch: pytest.MonkeyPatch) -> None:
    """A failure in the middle of a binding's work leaves the module usable:
    the root the host pushed and did not pop is released before the failure
    value is built, so the next call starts at the same shadow-stack
    pointer, and a later allocation and a collection (one on every
    allocation, under eager GC) run correctly.  The binding's array builder
    is made to push a root and raise, so no Python's recursion limit, and no
    library's own exception, decides what this reads."""
    from vera.runtime import heap, regex, runtime_export

    entered: list[object] = []

    def pushes_then_raises(caller: object, strings: list[str]) -> object:
        entered.append(caller[runtime_export("gc_sp")].value(caller))  # type: ignore[index]
        pointer, _count = heap._alloc_array_of_strings(caller, strings)  # type: ignore[arg-type]
        caller[runtime_export("gc_push")](caller, pointer)  # type: ignore[index]
        raise ValueError(_SENTINEL)

    monkeypatch.setenv("VERA_EAGER_GC", "1")
    compiled = pipeline.compile(_REPRO, file="repro_eager.vera")
    assert compiled.ok
    monkeypatch.setattr(regex, "_alloc_array_of_strings", pushes_then_raises)
    ran = pipeline.run(compiled, "fail_then_go_on")
    # `execution` raises a trap that ended the run, after its last print too.
    refused = ("Err: regex_find_all cannot process this input on this host: "
               "this host's implementation failed on it")
    assert ran.execution.stdout.split("|") == [
        refused, refused, str(len("[" * 200 + "null" + "]" * 200)), "Ok: array"]
    assert len(entered) == 2 and entered[0] == entered[1], entered


@pytest.mark.skipif(NODE is None, reason="Node.js is not on PATH")
def test_repro_a_regex_that_fills_the_browsers_stack_says_memory(tmp_path: Path) -> None:
    """V8 throws "Maximum call stack size exceeded" when a repeated group
    over a long text fills the stack it backtracks on.  The program was told
    that its text, which holds no nesting, "is nested more deeply than this
    host can follow"."""
    compiled = pipeline.compile(_HELPERS + """
public fn main(@Unit -> @Unit)
  requires(true) ensures(true) effects(<IO>)
{ IO.print(show_rb(regex_match(string_repeat("ab", 8000000), "^(?:a|b)*$"))) }
""", file="backtrack.vera")
    assert compiled.ok, compiled.diagnostics
    wasm = tmp_path / "backtrack.wasm"
    wasm.write_bytes(compiled.result.wasm_bytes)
    proc = subprocess.run(harness_command(wasm, "--fn", "main"), capture_output=True,
                          text=True, encoding="utf-8", timeout=120, check=False)
    assert json.loads(proc.stdout).get("stdout") == (
        "Err: regex_match cannot process this input on this host: "
        "it needs more memory than this host can allocate"), proc.stdout[-500:]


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
    compiled = _repro()
    with monkeypatch.context() as patch, pytest.raises(ValueError) as raised:
        patch.setattr("re.search", _raise_sentinel)
        pipeline.run(compiled, "big_repeat")
    assert str(raised.value) == _SENTINEL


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

# Each function calls its one failure-valued import first and no other host
# import, so the invariant breaks inside that import's wrapper.
_INVARIANT_SRC = r"""
public fn rf(@Unit -> @Unit)
  requires(true) ensures(true) effects(<IO>)
{
  IO.print(match regex_find_all("a1b22c333", "[0-9]+") { Ok(@Array<String>) -> nat_to_string(array_length(@Array<String>.0)), Err(@String) -> string_concat("Err: ", @String.0) })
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
    # `regex_find_all` roots the array it builds through the module's
    # `$gc_push` on both hosts.
    "missing $gc_push (regex_find_all)": Invariant(
        "rf", _drop('  (export "vera.gc_push" (func $gc_push))\n'), "host_error", "gc_push"),
    "missing register_wrapper (decimal_from_string)": Invariant(
        "dfs", _drop('  (export "vera.register_wrapper" (func $register_wrapper))\n'),
        "host_error", "register_wrapper"),
    "missing allocator (regex_find_all)": Invariant(
        "rf", _drop('  (export "vera.alloc" (func $alloc))\n'), "host_error", "vera.alloc"),
    # The host pushes through the module's own `$gc_push` (#1719), which
    # stores at `$gc_sp`: a negative one is an address past the end of
    # memory, and the store traps there.
    "negative shadow-stack pointer (regex_find_all)": Invariant(
        "rf", _edit(r'(\(export "vera\.gc_sp"\) \(mut i32\) \(i32\.const )\d+', r"\g<1>-8"),
        "out_of_bounds", ""),
    "stale Decimal handle (decimal_div)": Invariant(
        "dd", _forged_args("$vera.decimal_div", 99999, 99998), "host_error",
        "Decimal handle 99999 names no value"),
    "string past the end of memory (decimal_from_string)": Invariant(
        "dfs", _forged_args("$vera.decimal_from_string", 2147483000, 100), "out_of_bounds", ""),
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
            for name, invariant in INVARIANTS.items() for host in ("native", "browser")]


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
        if not HAS_EXNREF:
            pytest.skip(NEEDS_NODE_REASON)
        path = tmp_path / "invariant.wasm"
        path.write_bytes(wasm)
        proc = subprocess.run(
            harness_command(path, "--fn", invariant.fn),
            capture_output=True, text=True, encoding="utf-8", timeout=120, check=False)
        out = json.loads(proc.stdout)
        outcome = (Outcome(out.get("stdout", ""), True, out.get("trapKind") or "", out["error"])
                   if out.get("error") else Outcome(out.get("stdout", "")))
    assert outcome.trapped, f"{name} on {host} took a value: {outcome.stdout!r}"
    assert outcome.kind == invariant.kind, outcome
    assert invariant.names in outcome.message, outcome.message


def test_every_runtime_state_raise_in_the_heap_is_the_invariant_type() -> None:
    """A `raise` in `vera/runtime/heap.py` is the runtime's own state, and is
    a `RuntimeInvariantError` the boundary passes, bar two named here: the
    out-of-bounds containment, a `wasmtime.WasmtimeError` the boundary
    already passes; and the serve driver's two layout checks, which run
    outside any host import.  The shadow-stack window's overflow (#692) went
    with the window (#1719): the host pushes through the module's push."""
    import ast

    tree = ast.parse((ROOT / "vera" / "runtime" / "heap.py").read_text(encoding="utf-8"))
    raised: dict[str, int] = {}
    for node in ast.walk(tree):
        if isinstance(node, ast.Raise) and isinstance(node.exc, ast.Call):
            func = node.exc.func
            name = func.attr if isinstance(func, ast.Attribute) else getattr(func, "id", "?")
            raised[name] = raised.get(name, 0) + 1
    assert set(raised) == {"RuntimeInvariantError", "WasmtimeError", "ValueError"}, raised
    assert raised["ValueError"] == 2, "only build_request_adt's and decode_response_adt's layout checks"


def test_repro_browser_regex_memory_exhaustion_is_the_boundary_sentence(tmp_path: Path) -> None:
    """A replacement that makes a string longer than V8 will allocate threw
    `RangeError: Invalid string length` inside the browser's regex binding,
    which returned it as `invalid regex: Invalid string length`, a pattern
    refusal it is not; the native host names memory exhaustion with the
    boundary's sentence, and so does the browser now.  Browser only: the
    native host would build the 600-million-character string."""
    if not HAS_EXNREF:
        pytest.skip(NEEDS_NODE_REASON)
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
        harness_command(wasm, "--fn", "main"),
        capture_output=True, text=True, encoding="utf-8", timeout=120, check=False)
    out = json.loads(proc.stdout)
    assert out.get("stdout") == ("Err: regex_replace cannot process this input on this host: "
                                 "it needs more memory than this host can allocate"), out


#: Each cause the boundary names, as the Python host raises it and as V8
#: throws it: the two runtimes must give the same sentence (spec §12.7.4).
_CAUSES = {
    "memory (a regular expression's stack)": (MemoryError, "new RangeError('Maximum call stack size exceeded')"),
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

    exc_type, js_exc = _CAUSES[cause]
    expected = refusal_message("regex_match", exc_type("full"))
    runtime = (ROOT / "vera" / "browser" / "runtime.mjs").read_text(encoding="utf-8")

    def lift(start: str, end: str) -> str:
        begin = runtime.index(start)
        return runtime[begin:runtime.index(end, begin) + len(end)]

    script = "\n".join((
        lift("const ALLOCATION_FAILED =", ";\n"),
        lift("function refusalMessage(builtin, e) {", "\n}\n"),
        f"process.stdout.write(refusalMessage('regex_match', {js_exc}));",
    ))
    probe = tmp_path / "cause.mjs"
    probe.write_text(script, encoding="utf-8")
    proc = subprocess.run(node_command(probe), capture_output=True, text=True,
                          encoding="utf-8", timeout=60, check=False)
    assert proc.returncode == 0, proc.stderr
    assert proc.stdout == expected


# ---------------------------------------------------------------------------
# A host that caught an exception and returned its text
# ---------------------------------------------------------------------------
#
# The class of the long-integer row of the host's `json_parse` and the long
# character reference of its `html_parse`, both the library's now (#1731): a
# host binding caught a library's exception before the boundary saw it and
# returned the library's text as its `Err`.  Each cell
# makes the library raise an exception carrying a sentinel text on an ordinary
# input, and requires the `Err` to carry the boundary's message, not the
# sentinel.  A text the spec gives the built-in (an invalid pattern's, a
# malformed JSON document's) is not in the class.

_SENTINEL = "a library's own words"


def _raise_sentinel(*_args: object, **_kwargs: object) -> object:
    raise ValueError(_SENTINEL)


_CAUGHT = {
    "regex_match": ("re.search", 'show_rb(regex_match("aaa", "a"))'),
}


@pytest.mark.parametrize("builtin", list(_CAUGHT))
def test_a_library_exception_reaches_the_boundary(builtin: str, monkeypatch: pytest.MonkeyPatch) -> None:
    target, body = _CAUGHT[builtin]
    source = _HELPERS + f"""
public fn main(@Unit -> @String)
  requires(true) ensures(true) effects(pure)
{{
  {body}
}}
"""
    compiled = pipeline.compile(source, file=f"caught_{builtin}.vera")
    assert compiled.ok, compiled.diagnostics
    monkeypatch.setattr(target, _raise_sentinel)
    ran = pipeline.run(compiled, "main")
    assert ran.value == (f"Err: {builtin} cannot process this input on this host: "
                         "this host's implementation failed on it")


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
    if not HAS_EXNREF:
        pytest.skip(NEEDS_NODE_REASON)
    compiled = pipeline.compile(_RANDOM, file="random.vera")
    wasm = tmp_path / "random.wasm"
    wasm.write_bytes(compiled.result.wasm_bytes)
    proc = subprocess.run(
        harness_command(wasm, "--fn", "main"),
        capture_output=True, text=True, encoding="utf-8", timeout=120, check=False)
    out = json.loads(proc.stdout)
    assert out.get("trapKind") == "contract_violation"
