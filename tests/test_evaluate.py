"""`vera.evaluate`: the value of a pure built-in's call, by running it (#509).

The verifier believes these values, so each way one could be wrong has a
test here: an argument the collector frees, an environment setting, a limit
that is not the call's own, text read loosely, a trap or an interrupt taken
for an answer, and an answer kept under the wrong key.  That the verifier
uses them is `tests/test_known_builtin_values_509.py`.
"""
from __future__ import annotations

import ast as python_ast
from collections.abc import Iterator
from pathlib import Path
from typing import Any

import pytest

from tests import pipeline
from vera import evaluate
from vera.codegen import api
from vera.codegen.api import ResultRefusal, RunLimits, execute
from vera.environment import TypeEnv
from vera.envflags import flag_enabled, flags_off

ROOT = Path(__file__).resolve().parent.parent


@pytest.fixture(autouse=True)
def _own_cache() -> Iterator[None]:
    """Each test starts with no answer kept, and leaves none behind."""
    evaluate._run.cache_clear()
    yield
    evaluate._run.cache_clear()


# =====================================================================
# Which built-ins have a value
# =====================================================================


def test_the_registry_decides_which_built_ins_qualify() -> None:
    """A pure, non-generic built-in over the five types qualifies by its
    record, and each one that does compiles to a module that asks the host
    for nothing but a check's signal."""
    qualify = {n for n in TypeEnv().functions if evaluate.signature(n)}
    assert {"string_slice", "string_char_code", "string_is_char_boundary",
            "string_upper", "abs", "clamp", "bool_to_string",
            "byte_to_int"} <= qualify
    # A generic one, one over `Float64`, one returning an `Option`, one
    # returning an array.
    assert not {"hash", "float_to_string", "string_index_of",
                "string_chars"} & qualify
    assert all(evaluate._module(n) is not None for n in qualify)


def test_a_name_that_is_no_built_in_has_no_value() -> None:
    assert evaluate.signature("no_such_function") is None
    assert evaluate.value("no_such_function", ()) is None


def test_a_module_that_reads_the_host_has_no_value(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The import check decides, whatever the registry's record says."""
    monkeypatch.setattr(evaluate, "_SIGNALS", frozenset())
    monkeypatch.setattr(evaluate, "_module", evaluate._module.__wrapped__)
    assert evaluate.value("string_slice", ("abc", 0, 1)) is None


# =====================================================================
# The values
# =====================================================================


@pytest.mark.parametrize(("name", "arguments", "expected"), [
    ("string_slice", ("é x", 0, 2), "é"),
    ("string_slice", ("abcd", 1, 99), "bcd"),
    ("string_length", ("é x",), 4),
    ("string_is_char_boundary", ("é x", 1), False),
    ("string_is_char_boundary", ("é x", 2), True),
    ("string_char_code", ("abc", 1), 98),
    ("string_upper", ("straße",), "STRASSE"),
    ("string_concat", ("a\0", "é"), "a\0é"),
    ("bool_to_string", (True,), "true"),
    ("bool_to_string", (False,), "false"),
    ("abs", (-5,), 5),
    ("clamp", (9, 0, 5), 5),
    ("nat_to_int", (2**63 - 1,), 2**63 - 1),
    ("sign", (-(2**63),), -1),
    ("byte_to_int", (255,), 255),
])
def test_a_call_has_the_value_the_built_in_returns(
    name: str, arguments: tuple[Any, ...], expected: object,
) -> None:
    got = evaluate.value(name, arguments)
    assert (type(got), got) == (type(expected), expected)


@pytest.mark.parametrize(("name", "arguments"), [
    ("string_slice", ("é x", 0, 1)),       # its `requires` fails: a trap
    ("string_char_code", ("", 0)),
    ("clamp", (0, 5, 1)),
    ("abs", (-(2**63),)),                  # no `Nat` holds it: a trap
])
def test_a_call_that_stops_has_no_value(
    name: str, arguments: tuple[Any, ...],
) -> None:
    assert evaluate.value(name, arguments) is None


@pytest.mark.parametrize(("name", "arguments"), [
    ("nat_to_string", (-1,)),
    ("nat_to_string", (2**63,)),
    ("byte_to_int", (256,)),
    ("abs", (True,)),
    ("bool_to_string", (1,)),
    ("string_length", (3,)),
    ("abs", ("3",)),
    ("string_length", ()),
    ("string_length", ("a", "b")),
    ("string_length", ("\ud800",)),
])
def test_an_argument_that_is_no_value_of_its_type_has_no_answer(
    name: str, arguments: tuple[Any, ...],
) -> None:
    assert evaluate.value(name, arguments) is None


def test_two_arguments_python_calls_equal_are_two_keys() -> None:
    """`True == 1` and one hash: the types are checked before the cache is
    asked, so an answer for one is never the other's."""
    assert evaluate.value("abs", (1,)) == 1
    assert evaluate.value("abs", (True,)) is None
    assert evaluate.value("bool_to_string", (True,)) == "true"
    assert evaluate.value("bool_to_string", (1,)) is None


def test_repro_a_long_argument_is_not_freed_by_the_next() -> None:
    """Allocating the second argument collects.  Unrooted, the first is
    freed there, and the built-in reads what overwrote it (#2100)."""
    first, second = "a" * 1_000, "b" * 32_000
    assert evaluate.value("string_concat", (first, second)) == first + second


# =====================================================================
# One configuration
# =====================================================================

#: Every `VERA_*` name the compiler reads, beside a value that turns it on.
SETTINGS = {
    "VERA_EAGER_GC": "1",
    "VERA_GC_CHECK_MARKS": "1",
    "VERA_WORK_COUNTERS": "1",
    "VERA_DEBUG_HOST_ERRORS": "1",
    "VERA_Z3_TIMEOUT_MS": "1",
    "VERA_DB_URL": "sqlite:///nowhere/at/all.db",
    "VERA_INFERENCE_PROVIDER": "anthropic",
    "VERA_INFERENCE_MODEL": "none",
}


def _settings_read() -> set[str]:
    """The `VERA_*` names written as strings under `vera/`."""
    found: set[str] = set()
    for path in (ROOT / "vera").rglob("*.py"):
        for node in python_ast.walk(
                python_ast.parse(path.read_text(encoding="utf-8"))):
            if (isinstance(node, python_ast.Constant)
                    and isinstance(node.value, str)
                    and node.value.startswith("VERA_")
                    and node.value.replace("_", "").isalnum()
                    and node.value.isupper()):
                found.add(node.value)
    return found


def test_the_settings_below_are_every_one_the_compiler_reads() -> None:
    read = {n for n in _settings_read() if not n.endswith("_API_KEY")}
    assert read == set(SETTINGS)


@pytest.mark.parametrize("setting", sorted(SETTINGS))
def test_no_setting_reaches_the_evaluator(
    setting: str, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The module compiled and the fuel each call has are those of a
    process with nothing set."""
    plain = evaluate._module.__wrapped__("string_reverse")
    monkeypatch.setenv(setting, SETTINGS[setting])
    inside = evaluate._module.__wrapped__("string_reverse")
    assert plain is not None and inside is not None
    assert inside.wasm_bytes == plain.wasm_bytes

    limits: list[tuple[RunLimits, bool]] = []
    real = api.execute

    def spy(*args: Any, **kwargs: Any) -> Any:
        limits.append((kwargs["limits"], any(map(flag_enabled, SETTINGS))))
        return real(*args, **kwargs)

    monkeypatch.setattr("vera.codegen.execute", spy)
    assert evaluate.value("string_reverse", ("abc",)) == "cba"
    assert limits == [(RunLimits(
        fuel=1_000_000_000, memory_bytes=67_108_864, text_bytes=65_536),
        False)]


#: Proved, refused, and left to the run because the call passes a limit.  The
#: reverse of 4,000 bytes is far inside the fuel limit, and past it where
#: every allocation collects.
_ROWS = """\
public fn proved(@Unit -> @Bool)
  requires(true)
  ensures(@Bool.result)
  effects(pure)
{
  string_reverse("%s") == "%s"
}

public fn refused(@Unit -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  string_slice("é x", 0, 1)
}

public fn past_a_limit(@Unit -> @Bool)
  requires(true)
  ensures(@Bool.result)
  effects(pure)
{
  string_length(string_repeat("a", 65537)) == 65537
}
""" % ("ab" * 2_000, "ba" * 2_000)


@pytest.mark.parametrize("setting", sorted(SETTINGS))
def test_a_program_has_the_same_rows_under_each_setting(
    setting: str, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The solver's own budget is a setting a verdict may rest on, so it is
    passed: what is left is what the evaluator lets through."""
    monkeypatch.setenv(setting, SETTINGS[setting])
    evaluate._module.cache_clear()
    rows = [(o.fn_name, o.kind, o.status)
            for o in pipeline.verify(_ROWS, timeout_ms=10_000).obligations
            if o.expr_text != "true"]
    evaluate._module.cache_clear()
    assert rows == [
        ("proved", "ensures", "verified"),
        ("refused", "call_pre", "violated"),
        ("past_a_limit", "ensures", "tier3"),
        ("past_a_limit", "call_pre", "verified"),
    ]


def test_flags_are_read_again_after_the_block(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("VERA_EAGER_GC", "1")
    assert flag_enabled("VERA_EAGER_GC")
    with pytest.raises(ZeroDivisionError), flags_off():
        assert not flag_enabled("VERA_EAGER_GC")
        1 / 0
    assert flag_enabled("VERA_EAGER_GC")


# =====================================================================
# The limits, each at its edge
# =====================================================================


def test_argument_text_is_limited_in_bytes_over_all_arguments() -> None:
    limit = evaluate.MAX_ARGUMENT_BYTES
    assert limit == 65_536
    assert evaluate.value("string_length", ("a" * limit,)) == limit
    assert evaluate.value("string_length", ("a" * (limit + 1),)) is None
    # Bytes, not characters.
    assert evaluate.value("string_length", ("é" * (limit // 2),)) == limit
    assert evaluate.value("string_length", ("é" * (limit // 2) + "a",)) is None
    # All the arguments together.
    half = "a" * (limit // 2)
    assert evaluate.value("string_contains", (half, half)) is True
    assert evaluate.value("string_contains", (half + "a", half)) is None


def test_result_text_is_limited_in_bytes() -> None:
    limit = evaluate.MAX_RESULT_BYTES
    assert limit == 65_536
    assert evaluate.value("string_repeat", ("é", limit // 2)) == "é" * (limit // 2)
    assert evaluate.value("string_repeat", ("é", limit // 2 + 1)) is None


SPIN = """
public fn spin(@Nat -> @Nat)
  requires(true) ensures(true) decreases(@Nat.0) effects(pure)
{
  if @Nat.0 == 0 then { 7 } else { spin(@Nat.0 - 1) }
}

public fn held(@Nat -> @Nat)
  requires(@Nat.0 < 1000000) ensures(true) effects(pure)
{
  string_length(string_repeat("abcdefgh", @Nat.0))
}

public fn text(@Nat -> @String)
  requires(@Nat.0 < 1000) ensures(true) effects(pure)
{
  string_repeat("é", @Nat.0)
}
"""


def _smallest(low: int, high: int, fits: Any) -> int:
    """The least number in `(low, high]` that *fits*."""
    assert fits(high) and not fits(low)
    while high - low > 1:
        middle = (low + high) // 2
        low, high = (low, middle) if fits(middle) else (middle, high)
    return high


def test_a_run_is_limited_in_fuel_and_memory_exactly() -> None:
    """The edge is one number, the same every time it is asked for."""
    module = pipeline.compile(SPIN).result

    def fits(fn: str, argument: int, **limits: int) -> bool:
        try:
            execute(module, fn_name=fn, args=[argument], limits=RunLimits(
                **{"fuel": 10**9, "memory_bytes": 2**26, "text_bytes": 99,
                   **limits}))
        except (RuntimeError, api.wasmtime.Trap, api.wasmtime.WasmtimeError):
            return False
        return True

    fuel = _smallest(0, 10**7, lambda n: fits("spin", 50, fuel=n))
    assert fits("spin", 50, fuel=fuel) and not fits("spin", 50, fuel=fuel - 1)
    assert not fits("spin", 51, fuel=fuel)
    memory = _smallest(
        2**16, 2**26, lambda n: fits("held", 500_000, memory_bytes=n))
    assert memory % 2**16 == 0 and memory > 4_000_000
    assert not fits("held", 500_000, memory_bytes=memory - 1)


def test_the_limits_of_a_call_are_the_evaluator_s_constants(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Fuel and memory at the edge of one call, through the evaluator: at
    the least of each that the call needs it has its value, and at one less
    it has none."""
    call = ("string_repeat", ("abcdefgh", 8_000))

    def fits(constant: str, limit: int) -> bool:
        monkeypatch.setattr(evaluate, constant, limit)
        evaluate._run.cache_clear()
        return evaluate.value(*call) is not None

    for constant, stated in (
            ("MAX_FUEL", 1_000_000_000), ("MAX_MEMORY_BYTES", 67_108_864)):
        assert getattr(evaluate, constant) == stated
        edge = _smallest(0, stated, lambda n, c=constant: fits(c, n))
        assert fits(constant, edge) and not fits(constant, edge - 1)
        monkeypatch.setattr(evaluate, constant, stated)


def test_a_limit_is_each_call_s_own(monkeypatch: pytest.MonkeyPatch) -> None:
    """At the least fuel one call needs, ten calls that need the same each
    have their value: nothing is counted from call to call."""
    def fits(limit: int, text: str = "abcdefgh") -> bool:
        monkeypatch.setattr(evaluate, "MAX_FUEL", limit)
        return evaluate.value("string_repeat", (text, 100)) == text * 100

    def fits_afresh(limit: int) -> bool:
        evaluate._run.cache_clear()
        return fits(limit)

    edge = _smallest(0, 10**8, fits_afresh)
    assert all(fits(edge, f"abcdefg{n}") for n in range(10))
    assert not fits(edge - 1, "abcdefgx")


def test_a_returned_string_is_read_strictly(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """With limits, a result over them or one that is not UTF-8 is refused.
    A run with none keeps the lossy text it shows a person."""
    module = pipeline.compile(SPIN).result
    limits = RunLimits(fuel=10**9, memory_bytes=2**26, text_bytes=8)
    assert execute(module, fn_name="text", args=[4], limits=limits).value == "éééé"
    with pytest.raises(ResultRefusal, match="over the limit of 8"):
        execute(module, fn_name="text", args=[5], limits=limits)

    class Memory(api.wasmtime.Memory):
        def __init__(self, held: bytes) -> None:
            self.held = held

        def data_len(self, store: object) -> int:
            return len(self.held)

        def read(self, store: object, start: int = 0,
                 stop: int | None = None) -> bytearray:
            return bytearray(self.held[start:stop])

        def __del__(self) -> None:
            pass

    store: Any = None
    assert api._limited_text(Memory(b"a\xc3\xa9"), store, 0, 3, 8) == "aé"
    with pytest.raises(ResultRefusal, match="not well-formed UTF-8"):
        api._limited_text(Memory(b"a\xc3\xa9"), store, 0, 2, 8)
    for ptr, length in ((0, 4), (3, 1), (-1, 2), (0, -1)):
        with pytest.raises(ResultRefusal, match="not in the module's memory"):
            api._limited_text(Memory(b"a\xc3\xa9"), store, ptr, length, 8)
    with pytest.raises(ResultRefusal, match="not in the module's memory"):
        api._limited_text(None, store, 0, 0, 8)


# =====================================================================
# What is no answer, and what is kept
# =====================================================================


@pytest.mark.parametrize("failure", [
    RuntimeError("refused"),
    api.wasmtime.WasmtimeError("does not instantiate"),
])
def test_a_run_that_fails_is_no_value(
    failure: Exception, monkeypatch: pytest.MonkeyPatch,
) -> None:
    def fail(*args: Any, **kwargs: Any) -> Any:
        raise failure

    monkeypatch.setattr("vera.codegen.execute", fail)
    assert evaluate.value("string_upper", ("abc",)) is None


@pytest.mark.parametrize("wrong", [None, 1.5, -1, "text", 2**63])
def test_a_result_that_is_no_value_of_the_declared_type_is_no_value(
    wrong: object, monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(
        "vera.codegen.execute",
        lambda *a, **k: api.ExecuteResult(value=wrong, stdout=""))  # type: ignore[arg-type]
    assert evaluate.value("string_length", ("abc",)) is None


@pytest.mark.parametrize("stop", [KeyboardInterrupt, SystemExit])
def test_an_interrupted_run_is_raised_and_not_kept(
    stop: type[BaseException], monkeypatch: pytest.MonkeyPatch,
) -> None:
    with monkeypatch.context() as patch:
        def interrupted(*args: Any, **kwargs: Any) -> Any:
            raise stop

        patch.setattr("vera.codegen.execute", interrupted)
        with pytest.raises(stop):
            evaluate.value("string_upper", ("abc",))
    with monkeypatch.context() as patch:
        # `execute` maps an interrupt of the module's own code to a result.
        patch.setattr(
            "vera.codegen.execute", lambda *a, **k: api.ExecuteResult(
                value=None, stdout="", exit_code=130))
        with pytest.raises(KeyboardInterrupt):
            evaluate.value("string_upper", ("abc",))
    assert evaluate._run.cache_info().currsize == 0
    assert evaluate.value("string_upper", ("abc",)) == "ABC"


def test_the_answers_kept_are_bounded_and_a_dropped_one_is_the_same() -> None:
    bound = evaluate.CACHED_CALLS
    assert evaluate._run.cache_info().maxsize == bound == 1_024
    first = evaluate.value("nat_to_string", (0,))
    for n in range(1, bound + 1):
        assert evaluate.value("abs", (n,)) == n
    info = evaluate._run.cache_info()
    assert info.currsize == bound
    assert evaluate.value("nat_to_string", (0,)) == first == "0"
    assert evaluate._run.cache_info().misses == info.misses + 1
