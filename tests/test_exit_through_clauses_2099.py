"""Class instrument for #2099: how a program ends, and which endings a clause
of the module may intercept (spec §11.8.5).

The entry point's exception boundary ended in a `catch_all` clause.  The
browser host ended a program by throwing a JavaScript exception from the
`IO.exit` import, and a `catch_all` clause catches one, so the exit was
reported as an uncaught exception with no exit code.  Under wasmtime a module
cannot catch what a host raises.

The rule has two halves:

- a program is ended by a trap.  `vera.exit` records the code and returns, and
  the module's own `unreachable` after it stops the program.  No clause of
  any kind catches a trap, on any host;
- a clause keeps only an exception it names.  A `catch_all` clause is never
  emitted, and a `catch_all_ref` clause throws what it caught on.

The matrices cross where the program ends with the entry point's row, the exit
code and what ran before, and then every other ending with the same places and
rows.  The oracle is that wasmtime and the browser runtime, running the same
module, report the same output, exit code, trap kind and message.  The static
scan holds every corpus module to the rule.
"""

from __future__ import annotations

import json
import re
import subprocess
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import pytest

from tests import pipeline
from tests.broken_module import WITHOUT_ALLOCATOR, broken
from tests.corpus_helpers import parseable
from tests.node_helpers import EXNREF_FLAG, needs_node, node_command
from tests.test_browser import _run_node
from vera.codegen.api import CompileResult

pytestmark = pytest.mark.matrix(
    decides=[
        "vera/trap_registry.py",
        "vera/codegen/functions.py",
        "vera/codegen/api.py",
        "vera/browser/runtime.mjs",
    ],
)

ROOT = Path(__file__).resolve().parent.parent


# =====================================================================
# One module, two hosts
# =====================================================================

@dataclass(frozen=True)
class Ending:
    """What a host reports of a run."""

    stdout: str
    exit_code: int | None = None
    kind: str | None = None
    message: str | None = None
    state: tuple[tuple[str, Any], ...] | None = None
    """Each cell type's last value, where the run ended without a failure:
    the native host reports none for a failed one."""


def _compile(source: str) -> CompileResult:
    result = pipeline.compile(source, file="ending.vera").result
    assert result.ok, [d.description for d in result.diagnostics]
    return result


def _native(result: CompileResult) -> Ending:
    ran = pipeline.run(result, "main")
    if ran.trap is not None:
        return Ending(ran.trap.stdout, kind=ran.trap.kind,
                      message=str(ran.trap))
    return Ending(ran.stdout, ran.exit_code,
                  state=tuple(sorted(
                      (name.removeprefix("State_"), value)
                      for name, value in ran.execution.state.items())))


def _browser(result: CompileResult, tmp_path: Path) -> Ending:
    wasm = tmp_path / "ending.wasm"
    wasm.write_bytes(result.wasm_bytes)
    out = _run_node(wasm, fn="main")
    if out["error"] is not None:
        return Ending(out["stdout"], out["exitCode"], out["trapKind"],
                      out["error"])
    return Ending(out["stdout"], out["exitCode"],
                  state=tuple(sorted(out["state"].items())))


# =====================================================================
# The reported program and its controls
# =====================================================================

def _entry(row: str, body: str, before: str = "") -> str:
    return (f"{before}public fn main(@Unit -> @Unit)\n"
            f"  requires(true)\n  ensures(true)\n  effects({row})\n"
            f"{{\n  IO.print(\"in\\n\");\n  {body}\n}}\n")


_EXIT_OR_THROW = "if IO.time(()) > 5 then { IO.exit(7) } else { throw(3) }"
_HANDLED = "handle[Exn<Int>] {\n    throw(@Int) -> { () }\n  } in {\n    BODY\n  }"

REPORTED = _entry("<IO, Exn<Int>>", _EXIT_OR_THROW)
NO_EXN_ROW = _entry(
    "<IO>", "if IO.time(()) > 5 then { IO.exit(7) } else { () }")
TYPED_HANDLER = _entry("<IO>", _HANDLED.replace("BODY", _EXIT_OR_THROW))
CALLEE_EXN_ROW = _entry(
    "<IO>", _HANDLED.replace("BODY", "leave(())"),
    "private fn leave(@Unit -> @Unit)\n  requires(true)\n  ensures(true)\n"
    f"  effects(<IO, Exn<Int>>)\n{{\n  {_EXIT_OR_THROW}\n}}\n\n")
CONTRACT_IN_EXN_ROW = _entry(
    "<IO, Exn<Int>>",
    "let @Int = need_negative(IO.time(()));\n"
    "  if @Int.0 > 5 then { throw(3) } else { () }",
    "private fn need_negative(@Int -> @Int)\n  requires(@Int.0 < 0)\n"
    "  ensures(true)\n  effects(pure)\n{\n  @Int.0\n}\n\n")
#: An `Int` made from what a host binding allocates, whatever the environment
#: holds.  In a module that is :data:`WITHOUT_ALLOCATOR` the binding fails.
CALLS_THE_HOST = ('match IO.get_env("VERA_2099") '
                  "{ Some(@String) -> 1, None -> 1 }")
HOST_CALL_IN_EXN_ROW = _entry(
    "<IO, Exn<Int>>",
    f"let @Int = {CALLS_THE_HOST};\n"
    "  if @Int.0 > 5 then { throw(3) } else { () }")

EXITED = Ending("in\n", 7, state=())


def test_repro_2099_native_exits_through_the_boundary() -> None:
    assert _native(_compile(REPORTED)) == EXITED


@needs_node
def test_repro_2099_the_browser_exits_through_the_boundary(
        tmp_path: Path) -> None:
    """76a158e8 reports `uncaught_exception` and no exit code."""
    assert _browser(_compile(REPORTED), tmp_path) == EXITED


@needs_node
def test_repro_2099_a_row_without_exn_exits(tmp_path: Path) -> None:
    result = _compile(NO_EXN_ROW)
    assert _native(result) == _browser(result, tmp_path) == EXITED


@needs_node
def test_repro_2099_a_typed_handler_lets_the_exit_through(
        tmp_path: Path) -> None:
    result = _compile(TYPED_HANDLER)
    assert _native(result) == _browser(result, tmp_path) == EXITED


@needs_node
def test_repro_2099_a_callee_whose_row_has_exn_exits(tmp_path: Path) -> None:
    result = _compile(CALLEE_EXN_ROW)
    assert _native(result) == _browser(result, tmp_path) == EXITED


@needs_node
def test_repro_2099_a_contract_failure_keeps_its_kind(tmp_path: Path) -> None:
    result = _compile(CONTRACT_IN_EXN_ROW)
    native = _native(result)
    assert (native.kind, native.exit_code) == ("contract_violation", None)
    assert native == _browser(result, tmp_path)


@needs_node
def test_repro_2099_a_host_bindings_failure_keeps_its_kind(
        tmp_path: Path) -> None:
    """The same clause caught a host binding's own error: 76a158e8 reports it
    `uncaught_exception` in the browser and `host_error` under wasmtime."""
    whole = _compile(HOST_CALL_IN_EXN_ROW)
    assert _native(whole) == _browser(whole, tmp_path) == Ending(
        "in\n", state=())  # the control: the failure below is the edit's
    result = broken(whole, WITHOUT_ALLOCATOR)
    for host in (_native(result), _browser(result, tmp_path)):
        assert (host.stdout, host.exit_code, host.kind) == (
            "in\n", None, "host_error")
        assert "vera.alloc" in (host.message or "")


@pytest.mark.parametrize("source", [REPORTED, NO_EXN_ROW],
                         ids=["exn_row", "no_exn_row"])
def test_repro_2099_the_wasi_host_exits_through_the_boundary(
        source: str) -> None:
    """`wasi:cli/exit` carries success or failure alone, so 7 is 1 there."""
    from vera.runtime.wasi_host import execute_wasi_p2
    ran = execute_wasi_p2(_compile(source))
    assert (ran.stdout, ran.exit_code) == ("in\n", 1)


_TWICE = """\
import { readFileSync } from 'fs';
import { initFromBytes, call, getExitCode } from 'RUNTIME';
await initFromBytes(readFileSync(process.argv[2]));
call('leave');
const first = getExitCode();
let kind = null;
try { call('fail', 1n); } catch (e) { kind = e.kind; }
console.log(JSON.stringify([first, kind, getExitCode()]));
"""


@needs_node
def test_repro_2099_an_exit_leaves_nothing_for_the_next_call(
        tmp_path: Path) -> None:
    """The recorded code is the call's own: a trap of a later call of the same
    instance is not read as the exit of an earlier one."""
    wasm = tmp_path / "twice.wasm"
    wasm.write_bytes(_compile(
        "public fn leave(@Unit -> @Unit)\n  requires(true)\n  ensures(true)\n"
        "  effects(<IO>)\n{\n  IO.exit(7)\n}\n\n"
        "public fn fail(@Int -> @Int)\n  requires(@Int.0 < 0)\n"
        "  ensures(true)\n  effects(pure)\n{\n  @Int.0\n}\n").wasm_bytes)
    runtime = (ROOT / "vera" / "browser" / "runtime.mjs").as_uri()
    script = tmp_path / "twice.mjs"
    script.write_text(_TWICE.replace("RUNTIME", runtime), encoding="utf-8")
    done = subprocess.run(
        node_command(script, str(wasm), flags=(EXNREF_FLAG,)),
        capture_output=True, text=True, encoding="utf-8", timeout=60,
        check=False)
    assert done.returncode == 0, done.stderr
    assert json.loads(done.stdout) == [7, "contract_violation", None]


# =====================================================================
# The generated programs
# =====================================================================

def _state(body: str, put: str = "resume(())") -> str:
    return ("handle[State<Int>](@Int = 5) { get(@Unit) -> { resume(@Int.0) }, "
            f"put(@Int) -> {{ {put} }} }} in {{ {body} }}")


def _exn(body: str, clause: str = "@Int.0") -> str:
    return f"handle[Exn<Int>] {{ throw(@Int) -> {{ {clause} }} }} in {{ {body} }}"


#: Every program's row, less its `Exn` effects.
_BASE = "IO, Random, Diverge"

#: Where the program ends: the text around `STOP`, the expression that ends it.
PLACES = {
    "entry": "STOP",
    "callee": "stops(1)",
    "closure": (f"let @Step = fn(@Int -> @Int) effects(<{_BASE}>) {{ STOP }}; "
                "apply_fn(@Step.0, 1)"),
    "exn_body": _exn("STOP"),
    "exn_clause": _exn("throw(3)", "STOP"),
    "state_body": _state("put(9); STOP"),
    "state_clause": _state("put(9); get(())", "let @Int = STOP; resume(())"),
    "state_in_exn": _exn(_state("put(9); STOP")),
    "exn_in_state": _state("put(9); " + _exn("STOP")),
}

ROWS = {
    "no_exn": "",
    "one_exn": ", Exn<Int>",
    "two_exn": ", Exn<Int>, Exn<String>",
}

#: What runs first, and what it prints.
BEFORE = {
    "nothing": ("", ""),
    "printed": ('IO.print("before\\n"); ', "before\n"),
    "caught": ("let @Int = " + _exn("throw(4)")
               + '; IO.print("caught \\(@Int.0)\\n"); ', "caught 4\n"),
}

CODES = (0, 1, 7, 255)


def program(place: str, row: str, stop: str, before: str = "") -> str:
    """`main`, whose row is *row*'s, running *before* and then ending through
    *stop* at *place*."""
    head = ("requires(true)\n  ensures(true)\n"
            f"  effects(<{_BASE}{ROWS[row]}>)")
    return (
        f"type Step = fn(Int -> Int) effects(<{_BASE}>);\n\n"
        "private fn negative(@Int -> @Int)\n  requires(@Int.0 < 0)\n"
        "  ensures(true)\n  effects(pure)\n{\n  @Int.0\n}\n\n"
        "private fn deep(@Int -> @Int)\n  requires(true)\n  ensures(true)\n"
        "  effects(<Diverge>)\n{\n  1 + deep(@Int.0)\n}\n\n"
        f"private fn stops(@Int -> @Int)\n  {head}\n{{\n  {stop}\n}}\n\n"
        f"public fn main(@Unit -> @Int)\n  {head}\n"
        f"{{\n  {before}{PLACES[place].replace('STOP', stop)}\n}}\n")


#: The last cell where the program ends inside a `State` handler: that
#: handler's own, which nothing removes, for an exit is not a way out of a
#: handled body.  A `put` stores before its clause runs (spec §11.11.2).
_CELLS = {place: (("Int", 9),) for place in PLACES if "state" in place}

EXITS = [(p, r, c, b) for p in PLACES for r in ROWS for c in CODES
         for b in BEFORE]


@needs_node
@pytest.mark.parametrize("place,row,code,before", EXITS)
def test_an_exit_ends_the_program_on_both_hosts(
        place: str, row: str, code: int, before: str, tmp_path: Path) -> None:
    run_first, printed = BEFORE[before]
    result = _compile(program(place, row, f"IO.exit({code})", run_first))
    expected = Ending(printed, code, state=_CELLS.get(place, ()))
    assert _native(result) == expected
    assert _browser(result, tmp_path) == expected
    assert intercepting_clauses(result.wat) == []


#: Every other way a program stops short: the expression, and its kind.  The
#: `host_error` row's module runs :data:`WITHOUT_ALLOCATOR`.  The `domain`
#: row's failure is the module's own check of a host operation's argument,
#: made before the call (#1502).
FAILURES = {
    "host_error": (CALLS_THE_HOST, "host_error"),
    "domain": ("Random.random_int(5, 1)", "contract_violation"),
    "contract": ("negative(1)", "contract_violation"),
    "stack": ("deep(1)", "stack_exhausted"),
    "escape": ("throw(3)", "uncaught_exception"),
}

#: The places an exception leaves the entry point from.
_ESCAPES_FROM = ("entry", "callee", "state_body")

FAILS = [(p, r, f) for p in PLACES for r in ROWS for f in FAILURES
         if f != "escape" or (r != "no_exn" and p in _ESCAPES_FROM)]


@needs_node
@pytest.mark.parametrize("place,row,failure", FAILS)
def test_a_failure_keeps_its_kind_on_both_hosts(
        place: str, row: str, failure: str, tmp_path: Path) -> None:
    stop, kind = FAILURES[failure]
    result = _compile(program(place, row, stop, BEFORE["printed"][0]))
    if failure == "host_error":
        result = broken(result, WITHOUT_ALLOCATOR)
    native, browser = _native(result), _browser(result, tmp_path)
    for host in (native, browser):
        assert (host.stdout, host.exit_code, host.kind) == (
            "before\n", None, kind)
    if failure != "host_error":  # a binding's message is its own host's
        assert native.message == browser.message


# =====================================================================
# The static scan
# =====================================================================

_WORD = re.compile(r"\s*\(?([a-z_0-9.]+)")
_LABEL = re.compile(r"\bblock (\$[^\s()]+)")
_CATCH_ALL = re.compile(r"\((catch_all(?:_ref)?) ([^\s()]+)\)")
_OPENERS = ("block", "loop", "if", "try_table")

#: What may stand between a `catch_all_ref` clause's landing and its
#: `throw_ref`: straight-line clean-up, which cannot leave another way.
_CLEAN_UP = ("call", "local.get", "local.set", "local.tee", "global.get",
             "global.set", "i32.const", "i64.const")


def _word(line: str) -> str:
    found = _WORD.match(line)
    return found.group(1) if found else ""


def _landing(lines: list[str], at: int, label: str) -> int | None:
    """The line a branch to *label* from line *at* lands on: the one after
    the `end` of the innermost open `block` of that name.  None when no such
    block is open there."""
    depth = 0
    opened = None
    for up in range(at - 1, -1, -1):
        word = _word(lines[up])
        if word == "func":
            break
        if word == "end":
            depth += 1
        elif word in _OPENERS and depth:
            depth -= 1
        elif word in _OPENERS:
            named = _LABEL.search(lines[up])
            if named and named.group(1) == label:
                opened = up
                break
    if opened is None:
        return None
    nested = 0
    for down in range(opened + 1, len(lines)):
        word = _word(lines[down])
        if word in _OPENERS:
            nested += 1
        elif word == "end" and nested == 0:
            return down + 1
        elif word == "end":
            nested -= 1
    return None


def intercepting_clauses(wat: str) -> list[str]:
    """Each place *wat* breaks the rule: a clause that catches every exception
    and does not throw it on, and an exit no `unreachable` follows."""
    lines = wat.splitlines()
    found: list[str] = []
    for at, line in enumerate(lines):
        if (line.strip() == "call $vera.exit"
                and _word(lines[at + 1]) != "unreachable"):
            found.append(f"{at + 1}: the module runs on past an exit")
        if _word(line) != "try_table":
            continue
        for kind, label in _CATCH_ALL.findall(line):
            landing = (None if kind == "catch_all"
                       else _landing(lines, at, label))
            while landing is not None and _word(lines[landing]) in _CLEAN_UP:
                landing += 1
            if landing is None or _word(lines[landing]) != "throw_ref":
                found.append(f"{at + 1}: {line.strip()}")
    return found


def _module(*landing: str, clause: str = "catch_all_ref") -> str:
    """A handler's shape, whose clause lands on *landing*."""
    return "\n".join([
        "  (func $f (result i64)",
        "    block $done (result i64)",
        "      block $unwind (result exnref)",
        f"        try_table (result i64) (catch $exn_Int $x) ({clause} $unwind)",
        "          block $inner", "          end", "          i64.const 1",
        "        end",
        "        call $vera.state_pop_Int", "        br $done", "      end",
        *(f"      {line}" for line in landing),
        "    end", "  )"])


@pytest.mark.parametrize("landing", [
    ("throw_ref",),
    ("call $vera.state_pop_Int", "throw_ref"),
])
def test_the_scan_passes_a_clause_that_throws_on(
        landing: tuple[str, ...]) -> None:
    assert intercepting_clauses(_module(*landing)) == []


@pytest.mark.parametrize("landing", [
    ("drop", "i64.const 0"),
    ("call $vera.state_pop_Int", "drop", "i64.const 0"),
    ("br $done", "throw_ref"),
    ("if", "throw_ref", "end"),
    ("return",),
])
def test_the_scan_names_a_clause_that_does_not(
        landing: tuple[str, ...]) -> None:
    [hit] = intercepting_clauses(_module(*landing))
    assert "catch_all_ref $unwind" in hit


def test_the_scan_names_a_bare_catch_all() -> None:
    [hit] = intercepting_clauses(_module("throw_ref", clause="catch_all"))
    assert "catch_all $unwind" in hit


def test_the_scan_names_an_exit_the_module_runs_on_past() -> None:
    assert not intercepting_clauses("  call $vera.exit\n  unreachable\n")
    assert intercepting_clauses("  call $vera.exit\n  i64.const 1\n")


def _corpus() -> list[Path]:
    return [path for root in ("examples", "tests/conformance", "tests/probes")
            for path in parseable(sorted((ROOT / root).rglob("*.vera")))]


def test_no_module_intercepts_an_exception_it_does_not_name() -> None:
    """Every clause of every corpus module keeps to the rule, and so does
    every clause of a boundary, which no corpus program has."""
    found: dict[str, list[str]] = {}
    clauses = 0
    for path in _corpus():
        compiled = pipeline.compile(path, file=str(path))
        if not compiled.ok:
            continue
        clauses += len(re.findall(r"^\s*try_table\b", compiled.wat, re.M))
        if hits := intercepting_clauses(compiled.wat):
            found[path.relative_to(ROOT).as_posix()] = hits
    for place in PLACES:
        wat = _compile(program(place, "two_exn", "IO.exit(7)")).wat
        assert "$exn_boundary (export" in wat and "call $vera.exit" in wat
        if hits := intercepting_clauses(wat):
            found[place] = hits
    assert clauses > 20, clauses
    assert found == {}


# =====================================================================
# The mutant killers
# =====================================================================

def test_repro_2099_the_boundary_names_every_exception_it_catches() -> None:
    wat = _compile(REPORTED).wat
    boundary = wat[wat.index("$exn_boundary (export"):]
    clauses = re.findall(r"try_table (.*)", boundary[:boundary.index("\n  )")])
    assert [c.strip() for c in clauses] == ["(catch $exn_Int $xb_0)"]


def test_repro_2099_the_module_ends_itself_after_the_exit() -> None:
    """The host only records the code, so the `unreachable` after the call is
    what ends the program."""
    assert re.search(r"call \$vera\.exit\n\s*unreachable\b",
                     _compile(NO_EXN_ROW).wat)


def test_repro_2099_the_native_host_ends_no_program_itself() -> None:
    """The native host records the exit as the browser host does.  A module
    that runs on past the call therefore runs on under it."""
    import wasmtime
    wat = ('(module (import "vera" "exit" (func $vera.exit (param i64)))\n'
           '  (func (export "main") (result i64)\n'
           "    i64.const 7\n    call $vera.exit\n    i64.const 5))")
    ran = pipeline.run(CompileResult(
        wat=wat, wasm_bytes=bytes(wasmtime.wat2wasm(wat)), exports=["main"],
        diagnostics=[]), "main")
    assert ran.value == 5


#: A clause that keeps the rule: it cleans up on every exception and throws it
#: on.  The clean-up prints, so a run shows whether it ran.
_CLEANS_UP = """\
(module
  (import "vera" "exit" (func $vera.exit (param i64)))
  (import "vera" "print" (func $vera.print (param i32 i32)))
  (memory (export "vera.memory") 1)
  (data (i32.const 0) "cleaned up")
  (func (export "main")
    block $unwind (result exnref)
      try_table (catch_all_ref $unwind)
        i64.const 7
        call $vera.exit
        unreachable
      end
      return
    end
    i32.const 0
    i32.const 10
    call $vera.print
    throw_ref))
"""


@needs_node
def test_repro_2099_an_exit_runs_no_clause_that_cleans_up(
        tmp_path: Path) -> None:
    """A clause may keep the rule and still show whether a host threw the
    exit through the module: its clean-up runs on one host alone."""
    import wasmtime
    assert intercepting_clauses(_CLEANS_UP) == []
    result = CompileResult(
        wat=_CLEANS_UP, wasm_bytes=bytes(wasmtime.wat2wasm(_CLEANS_UP)),
        exports=["main"], diagnostics=[])
    exited = Ending("", 7, state=())
    assert _native(result) == _browser(result, tmp_path) == exited
