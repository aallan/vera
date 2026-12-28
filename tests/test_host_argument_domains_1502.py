"""What each host does with a number an operation hands it (#1502).

A host is written in a language whose numbers are not Vera's: an operating
system keeps the low 8 bits of an exit status, JavaScript's `Number` holds no
integer past 2^53, and Python's `time.sleep` refuses a duration its clock
cannot count.  Where a host narrows an argument before anything has said what
its domain is, `vera verify` accepts a program that one host stops and another
answers wrongly.

The matrix is every host operation with a numeric parameter by the values at
which some host's number ends, on the native runtime, in the browser runtime
and in a WASI component: the verdict of the call, and for a call that
verifies, that every host was handed the value written and did the same with
it.  The operations are read from the registry
(`test_every_numeric_host_operation_is_listed`), so a new one fails here until
it has a row.  `Random.random_int` is not a host's: its matrix is
`tests/test_random_in_module_1502.py`.

No test waits.  Each host's clock is replaced: `time.sleep` natively,
`performance.now` by a module preloaded in Node, and `wasi:clocks` by a
component linker that shadows it.
"""

from __future__ import annotations

import json
from collections import Counter
from collections.abc import Callable
from dataclasses import dataclass, replace
from fractions import Fraction
from pathlib import Path

import pytest

from tests import pipeline
from tests.node_helpers import needs_node, run_harness
from vera import ast, builtins
from vera.builtin_domains import contract_owed
from vera.builtins import BUILTINS, HOST_IMPORTS, Domain, Prelude
from vera.environment import TypeEnv
from vera.formatter import format_expr_canonical
from vera.prelude import library_declaration, library_operations
from vera.runtime.traps import WasmTrapError
from vera.types import BYTE, FLOAT64, INT, NAT, base_type

pytestmark = pytest.mark.matrix(decides=[
    "vera/builtins.py",
    "vera/environment.py",
    "vera/builtin_domains.py",
    "vera/obligations/table.py",
    "vera/codegen/api.py",
    "vera/runtime/state.py",
])

MIN, MAX = -(1 << 63), (1 << 63) - 1
VALUES = {
    "least": MIN, "-1": -1, "0": 0, "255": 255, "256": 256,
    "2^31": 1 << 31, "2^53+1": (1 << 53) + 1, "greatest": MAX,
}


def _literal(n: int) -> str:
    if n == MIN:
        return "0 - 9223372036854775807 - 1"
    return str(n) if n >= 0 else f"0 - {-n}"


def _main(body: str) -> str:
    return ("public fn main(@Unit -> @Unit)\n  requires(true)\n"
            f"  ensures(true)\n  effects(<IO>)\n{{\n{body}\n}}\n")


@dataclass(frozen=True)
class Operation:
    #: The program that hands the operation a literal.
    program: Callable[[str], str]
    #: The code a value outside the operation's domain is refused with, and
    #: the domain.
    refused: str
    admits: Callable[[int], bool]
    #: The host families a WASI component implements the operation for.
    wasi: bool = True


def _state(cell: str) -> Callable[[str], str]:
    return lambda n: _main(
        f"  let @{cell} = handle[State<{cell}>](@{cell} = 7) {{\n"
        f"    get(@Unit) -> {{ resume(@{cell}.0) }},\n"
        f"    put(@{cell}) -> {{ resume(()) }}\n"
        f"  }} in {{\n    put({n});\n    get(())\n  }};\n"
        f"  IO.print(int_to_string(@{cell}.0))")


OPERATIONS = {
    "IO.exit": Operation(
        lambda n: _main(f"  IO.exit({n})"), "E501", lambda n: 0 <= n <= 255),
    "IO.sleep": Operation(
        lambda n: _main(f'  IO.sleep({n});\n  IO.print("woke")'),
        "E503", lambda n: n >= 0),
    "State.put": Operation(
        _state("Int"), "", lambda n: True, wasi=False),
}

#: The families whose rows serve nothing a program calls: a check's two
#: signals, the handles a host issued and the module gives back, and the
#: scope of a `State` handler.
INTERNAL_FAMILIES = {"contract", "trap", "wrap", "state"}

NUMERIC = (INT, NAT, BYTE, FLOAT64)


def test_every_numeric_host_operation_is_listed() -> None:
    """Read two ways, so neither a declared type nor a WAT type alone lets a
    row by: the operations whose declared parameters hold a number, and the
    imports that take a 64-bit word or a cell's."""
    defined = set(library_operations())
    declared = {
        f"{effect.name}.{op.name}"
        for effect in TypeEnv().effects.values()
        for op in effect.operations.values()
        if (effect.name, op.name) not in defined
        and any(base_type(p) in NUMERIC for p in op.param_types)}
    words = {row.serves for row in HOST_IMPORTS
             if {"i64", "f64", "C"} & set(row.params)}
    assert declared | words == set(OPERATIONS)


def test_every_import_that_serves_nothing_is_internal() -> None:
    """A row naming no operation or built-in is of a family listed above,
    and takes no 64-bit word, so it takes no number a program wrote."""
    unserved = [row for row in HOST_IMPORTS if not row.serves]
    assert {row.family for row in unserved} == INTERNAL_FAMILIES
    assert not [row.name for row in unserved
                if {"i64", "f64", "C"} & set(row.params)]


# =====================================================================
# The three hosts
# =====================================================================

@dataclass
class Did:
    """What a host did: its output, its exit status, and how many
    milliseconds its clock was asked for (None if it was not)."""

    stdout: str
    status: int | None
    slept: float | None


class _Enough(Exception):
    """The clock's stand-in has seen what it needs."""




def _native(source: str, tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Did:
    # How often the clock was asked for each duration: a long sleep is
    # millions of steps of a few different lengths, and the sum is exact.
    asked: Counter[float] = Counter()

    def sleep(seconds: float) -> None:
        # What `time.sleep` itself refuses, asked of it without the wait.
        assert 0 < seconds * 1e9 < 2**63, "timestamp out of range"
        asked[seconds] += 1

    monkeypatch.setattr("vera.codegen.api.time.sleep", sleep)
    ran = pipeline.run(source, "main", file="domains.vera")
    assert ran.trap is None, ran.trap
    slept = sum(Fraction(seconds) * times for seconds, times in asked.items())
    return Did(ran.stdout, ran.exit_code, float(slept * 1000) if asked else None)


_CLOCK = """\
let time = 0, asked = 0;
globalThis.performance.now = () => {
  if (asked++ > 0) time = Math.max(1, time * 2);
  return time;
};
process.on('exit', () => { process.stderr.write('CLOCK ' + time + ' ' + asked); });
"""


def _browser(source: str, tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Did:
    wasm = tmp_path / "domains.wasm"
    wasm.write_bytes(pipeline.compile(source, file="domains.vera").wasm_bytes)
    preload = tmp_path / "clock.mjs"
    preload.write_text(_CLOCK, encoding="utf-8")
    proc = run_harness(wasm, "--fn", "main",
                       flags=("--import", preload.as_uri()))
    out = json.loads(proc.stdout)
    assert out["error"] is None, out
    time, asked = proc.stderr.rsplit("CLOCK ", 1)[1].split()
    return Did(out["stdout"], out["exitCode"], float(time) if int(asked) else None)


def _wasi(source: str, tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Did:
    from wasmtime import component

    from vera.runtime.wasi_host import execute_wasi_p2

    asked: list[int] = []

    def subscribe(_store: object, nanoseconds: int) -> object:
        asked.append(nanoseconds)
        raise _Enough

    class Linker(component.Linker):  # type: ignore[misc]
        def add_wasip2(self) -> None:
            super().add_wasip2()
            self.allow_shadowing = True
            with self.root() as root:
                with root.add_instance(
                        "wasi:clocks/monotonic-clock@0.2.0") as clock:
                    clock.add_func("subscribe-duration", subscribe)

    monkeypatch.setattr(component, "Linker", Linker)
    compiled = pipeline.compile(source, file="domains.vera")
    assert compiled.ok, compiled.errors
    try:
        result = execute_wasi_p2(compiled.result)
    except (_Enough, WasmTrapError):
        if not asked:
            raise
        return Did("", None, asked[0] / 1e6)
    return Did(result.stdout, result.exit_code, None)


HOSTS = [
    pytest.param("native", id="native"),
    pytest.param("browser", id="browser", marks=needs_node),
    pytest.param("wasi", id="wasi"),
]
_RUN = {"native": _native, "browser": _browser, "wasi": _wasi}


# =====================================================================
# The matrix
# =====================================================================

@pytest.mark.parametrize("value", VALUES)
@pytest.mark.parametrize("operation", OPERATIONS)
def test_the_verdict(operation: str, value: str) -> None:
    """A value outside the operation's domain is refused where it is
    written, and nothing else is."""
    op, n = OPERATIONS[operation], VALUES[value]
    verified = pipeline.verify(op.program(_literal(n)), file="domains.vera",
                               reconcile=True)
    codes = [d.error_code for d in verified.errors]
    assert codes == ([] if op.admits(n) else [op.refused])
    assert not [d for d in verified.diagnostics
                if d.error_code in ("E541", "W004")]


#: Every operation at every value it admits: the rest reach no host.  The
#: native host takes the greatest sleep in four billion steps, so that one
#: is `test_repro_a_long_sleep_is_taken_in_steps`.
ADMITTED = [
    pytest.param(name, value, host.values[0], id=f"{name}-{value}-{host.id}",
                 marks=host.marks)
    for name, op in OPERATIONS.items() for value, n in VALUES.items()
    if op.admits(n) for host in HOSTS
    if (name, value, host.id) != ("IO.sleep", "greatest", "native")]


@pytest.mark.parametrize(("operation", "value", "host"), ADMITTED)
def test_every_host_does_the_same(
        operation: str, value: str, host: str, tmp_path: Path,
        monkeypatch: pytest.MonkeyPatch) -> None:
    op, n = OPERATIONS[operation], VALUES[value]
    source = op.program(_literal(n))
    if host == "wasi" and not op.wasi:
        with pytest.raises(ValueError, match="host family: state"):
            _wasi(source, tmp_path, monkeypatch)
        return
    did = _RUN[host](source, tmp_path, monkeypatch)
    if operation == "IO.exit":
        # A WASI 0.2 host is told ok or err (spec §13.6).
        assert did.status == (min(n, 1) if host == "wasi" else n)
    elif operation == "State.put":
        assert did.stdout == str(n)
    else:
        if host == "browser":  # its clock doubles until the deadline is past
            assert (did.slept is None) if n == 0 else float(n) <= did.slept < 2 * n + 2
        elif host == "wasi" and n > (1 << 64) // 10**6:
            assert did.slept == ((1 << 64) - 1) / 1e6  # all its clock counts
        else:
            assert (did.slept or 0) == pytest.approx(n, rel=1e-9)
        assert did.stdout == ("" if host == "wasi" and did.slept is not None
                              else "woke")


# =====================================================================
# `IO.exit`: the clause on its registry row, at the call
# =====================================================================

CLAUSE = "0 <= @Int.0 && @Int.0 <= 255"

#: A place a program writes the call, over the status `{n}`, in a function
#: `f` whose parameter is `@Int.0` there.
POSITIONS = {
    "statement": "  IO.exit({n});\n  0",
    "branch": "  if @Int.0 == 7 then {{ 0 }} else {{ IO.exit({n}) }}",
    "let": "  let @Bool = IO.exit({n});\n  0",
    "operand": "  if 1 == IO.exit({n}) then {{ 0 }} else {{ 1 }}",
    "argument": "  nat_to_int(IO.exit({n}))",
    "match arm": ("  match (if @Int.0 == 7 then {{ None }} else {{ Some(true) }}) "
                  "{{ Some(@Bool) -> IO.exit({n}), None -> 0 }}"),
    "handled body": (
        "  handle[State<Bool>](@Bool = true) {{\n"
        "    get(@Unit) -> {{ resume(@Bool.0) }},\n"
        "    put(@Bool) -> {{ resume(()) }}\n  }} in {{\n    IO.exit({n})\n  }}"),
}


def _placed(position: str, status: str, premise: str = "true") -> str:
    return (f"public fn f(@Int -> @Int)\n  requires({premise})\n"
            f"  ensures(true)\n  effects(<IO>)\n{{\n"
            f"{POSITIONS[position].format(n=status)}\n}}\n")


def _owed(source: str) -> tuple[list[tuple[str, str | None]], pipeline.Verified]:
    verified = pipeline.verify(source, file="exit.vera", reconcile=True)
    assert not [d for d in verified.diagnostics
                if d.error_code in ("E541", "W004")], source
    return [(o.status, o.error_code) for o in verified.obligations
            if o.kind == "call_pre"], verified


@pytest.mark.parametrize("position", POSITIONS)
def test_an_exit_owes_its_clause_in_every_position(position: str) -> None:
    """Proved under the premise and refused without it, at each place."""
    proved, verified = _owed(_placed(position, "@Int.0", CLAUSE))
    assert proved == [("verified", "")] and verified.ok, verified.errors
    refused, verified = _owed(_placed(position, "@Int.0"))
    assert refused == [("violated", "E501")]
    assert [d.error_code for d in verified.errors] == ["E501"]


@pytest.mark.parametrize("position", POSITIONS)
def test_an_undecided_exit_is_checked_at_the_call(position: str) -> None:
    """A status the verifier cannot state is Tier 3, and the check it claims
    is the one domain emitter's, joined to it.  It stops a status outside
    the range, and lets one inside through."""
    source = _placed(position, "IO.time(()) * 0 + @Int.0")
    owed, verified = _owed(source)
    assert owed == [("tier3", "E532")] and verified.ok, verified.errors
    compiled = pipeline.compile(source, file="exit.vera")
    assert len(compiled.checks(
        emitter="wasm/calls.py:_domain_contract_trap", function="f")) == 1
    ran = pipeline.run(source, "f", args=[255], file="exit.vera")
    assert ran.trap is None and ran.exit_code == 255
    ran = pipeline.run(source, "f", args=[256], file="exit.vera")
    assert ran.trap is not None and ran.trap.kind == "contract_violation"


def test_a_closures_exit_is_checked_at_the_call() -> None:
    """A closure's body is walked without its values (spec §6.4.2), so its
    parameter's clause is Tier 3 there, with the check."""
    owed, verified = _owed(
        "type Quit = fn(Int -> Int) effects(<IO>);\n\n"
        "public fn f(@Int -> @Int)\n  requires(true)\n  ensures(true)\n"
        "  effects(<IO>)\n{\n"
        "  let @Quit = fn(@Int -> @Int) effects(<IO>) { IO.exit(@Int.0) };\n"
        "  apply_fn(@Quit.0, @Int.0)\n}\n")
    assert owed == [("tier3", "E532")] and verified.ok, verified.errors


MESSAGE = ("Precondition violation in built-in IO.exit(@Int -> @Never) (line 6)\n"
           f"  requires({CLAUSE}) failed at ")


@pytest.mark.parametrize("host", HOSTS)
def test_repro_no_host_is_handed_a_status_out_of_range(
        host: str, tmp_path: Path) -> None:
    """The same check and the same words on every host."""
    from vera.runtime.wasi_host import execute_wasi_p2

    source = _main("  IO.exit(IO.time(()) * 0 + 256)")
    compiled = pipeline.compile(source, file="exit.vera")
    if host == "browser":
        wasm = tmp_path / "exit.wasm"
        wasm.write_bytes(compiled.wasm_bytes)
        out = json.loads(run_harness(wasm, "--fn", "main").stdout)
        assert out["exitCode"] is None
        assert (out["trapKind"], out["error"][:len(MESSAGE)]) == (
            "contract_violation", MESSAGE)
        return
    if host == "wasi":
        with pytest.raises(WasmTrapError) as caught:
            execute_wasi_p2(compiled.result)
        trap = caught.value
    else:
        ran = pipeline.run(source, "main", file="exit.vera")
        assert ran.trap is not None
        trap = ran.trap
    assert trap.kind == "contract_violation"
    assert MESSAGE in str(trap)


@pytest.mark.parametrize("status", [256, -1, 1 << 31, MIN])
def test_repro_a_literal_status_out_of_range_is_refused(status: int) -> None:
    """Each verified clean, and a native run reported 0, 255, 0 and 0."""
    owed, verified = _owed(_main(f"  IO.exit({_literal(status)})"))
    assert owed == [("violated", "E501")]
    assert [d.error_code for d in verified.errors] == ["E501"]


# =====================================================================
# One carrier per name
# =====================================================================

def _registry(name: str) -> list[Domain]:
    """The domains the registry holds under *name*: a built-in's record's,
    and those of the import rows that serve an operation."""
    spec = BUILTINS.get(name)
    record = [spec.domain] if spec is not None and spec.domain else []
    return record + [row.domain for row in builtins.HOST_IMPORTS
                     if row.serves == name and row.domain is not None]


def _written(name: str) -> list[ast.Expr]:
    """The `requires` the library function behind *name* writes."""
    effect, _, op = name.rpartition(".")
    fn = library_operations().get((effect, op)) if effect else name
    if fn is None or not (
            effect or isinstance(BUILTINS[name].lowering, Prelude)):
        return []
    decl, _aliases = library_declaration(fn)
    return [c.expr for c in decl.contracts if isinstance(c, ast.Requires)
            and not (isinstance(c.expr, ast.BoolLit) and c.expr.value)]


def _names() -> dict[str, ast.Expr]:
    calls: dict[str, ast.Expr] = {n: ast.FnCall(n, ()) for n in BUILTINS}
    for effect in TypeEnv().effects.values():
        for op in effect.operations:
            calls[f"{effect.name}.{op}"] = ast.QualifiedCall(effect.name, op, ())
    return calls


def _two_carriers() -> list[str]:
    return [n for n in _names() if len(_registry(n)) + len(_written(n)) > 1]


def test_every_clause_has_one_carrier() -> None:
    """What `contract_owed` answers for a built-in or an operation is the
    one clause written for it: in the library function's `requires`, or in
    the registry's `Domain`, never both."""
    assert _two_carriers() == []
    kinds = set()
    for name, call in _names().items():
        owed = contract_owed(call)
        text = None if owed is None else format_expr_canonical(owed.requires.expr)
        if registered := _registry(name):
            assert text is not None, name
            assert "".join(text.split()) == "".join(
                registered[0].requires.split()), name
            kinds.add("registry")
        elif written := _written(name):
            assert owed is not None and owed.requires.expr == written[0], name
            kinds.add("library")
        else:
            assert owed is None, name
    assert kinds == {"registry", "library"}


def test_a_name_with_both_carriers_is_caught(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """The reading above sees a second carrier: a row given a domain for an
    operation whose library function writes a clause."""
    row = replace(builtins.host_import("random_bits"),
                  serves="Random.random_int", domain=Domain("true"))
    monkeypatch.setattr(builtins, "HOST_IMPORTS", (*HOST_IMPORTS, row))
    assert _two_carriers() == ["Random.random_int"]


# =====================================================================
# `IO.sleep`: spec §12.4.1.8 bounds no duration
# =====================================================================

def _asked(milliseconds: int, count: int,
           monkeypatch: pytest.MonkeyPatch) -> list[float]:
    """The first *count* durations the native host asks its clock for."""
    asked: list[float] = []

    def sleep(seconds: float) -> None:
        asked.append(seconds)
        if len(asked) == count:
            raise KeyboardInterrupt

    monkeypatch.setattr("vera.codegen.api.time.sleep", sleep)
    pipeline.run(_main(f"  IO.sleep({milliseconds})"), "main", file="s.vera")
    return asked


def test_repro_a_long_sleep_is_taken_in_steps(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """The greatest `Nat` asked Python for a time it cannot represent, and
    the run stopped with Python's words.  It asks for one step after another,
    each short enough for every platform's clock (32-bit milliseconds)."""
    asked = _asked(MAX, 3, monkeypatch)
    assert len(asked) == 3
    assert all(1 < s * 1000 < 1 << 32 for s in asked), asked


def test_repro_the_steps_add_up(monkeypatch: pytest.MonkeyPatch) -> None:
    """A duration of two steps and a half: whole steps, then what is left."""
    step = round(_asked(MAX, 1, monkeypatch)[0] * 1000)
    asked = _asked(step * 2 + step // 2, 9, monkeypatch)
    assert [round(s * 1000) for s in asked] == [step, step, step // 2]


def test_repro_a_short_sleep_is_one_step(monkeypatch: pytest.MonkeyPatch) -> None:
    assert _asked(250, 9, monkeypatch) == [0.25]
    assert _asked(0, 9, monkeypatch) == []
