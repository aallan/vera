"""#2009: every ``--json`` envelope writes a non-finite ``Float64`` as its
``float_to_string`` text (``"nan"``, ``"inf"``, ``"-inf"``) and refuses raw
non-finite floats at the writer (``allow_nan=False``).

Class boundary: every value carrying a ``Float64`` that the toolchain writes
into a ``--json`` envelope — ``vera run --json`` results (scalar and any
composite nested in a list, tuple or dict), ``vera test --json`` trial
arguments (which keep the sign of a zero: an argument is the input that
reproduces the failure), ``vera verify --json`` counterexample diagnostics, and
``vera ast --json`` float literals — plus every JSON writer call site in
``vera/cli.py`` and ``vera/runtime/server.py``.

Neighbouring classes outside this boundary:
- ``#1876``: how ``execute()`` renders a composite WebAssembly return value
  (``Array``, ``Tuple``, ``Option`` or user ADT) from linear memory; those
  currently return an integer pointer, and once ``#1876`` decodes them into
  Python containers the recursive normalisation tested here handles them
  without further CLI changes.
- ``json_stringify`` (spec §9.7.1, ``vera/library/json.vera``): user-level
  JSON serialisation inside Vera programs, which refuses non-finite numbers
  by its own rule.
"""

from __future__ import annotations

import ast as py_ast
import json
import math
from pathlib import Path
from typing import Any, NoReturn

import pytest

from tests import pipeline
from vera import cli
from vera.codegen.api import ExecuteResult
from vera.tester import TrialResult
from vera.wasm.float_print import float_text

pytestmark = pytest.mark.matrix(
    decides=["vera/cli.py", "vera/ast.py", "vera/wasm/float_print.py"],
)


def _forbid_constant(token: str) -> NoReturn:
    raise ValueError(f"non-RFC-8259 JSON token: {token!r}")


def _strict_loads(text: str) -> Any:
    """Parse *text* with RFC 8259's number grammar (no NaN / Infinity)."""
    return json.loads(text, parse_constant=_forbid_constant)


def _write(tmp_path: Path, name: str, source: str) -> Path:
    path = tmp_path / name
    path.write_text(source, encoding="utf-8")
    return path


# =====================================================================
# Unparametrised repros — always run on every PR
# =====================================================================

_DIV_ZERO_SRC = """\
public fn f(@Float64 -> @Float64)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Float64.0 / 0.0
}
"""


def test_repro_2009_run_json_non_finite_float64(tmp_path: Path) -> None:
    """#2009 report: ``vera run --json`` on ``@Float64.0 / 0.0`` produces
    strict JSON with ``"nan"``, ``"inf"`` and ``"-inf"``."""
    path = _write(tmp_path, "f.vera", _DIV_ZERO_SRC)
    for arg, expected in (("0", "nan"), ("1", "inf"), ("-1", "-inf")):
        ran = pipeline.cli("run", "--json", path, "--fn", "f", "--", arg)
        assert ran.returncode == 0, ran.stderr
        env = _strict_loads(ran.stdout)
        assert env["ok"] is True
        assert env["value"] == expected and isinstance(env["value"], str)


def test_repro_2009_test_json_non_finite_counterexample(tmp_path: Path) -> None:
    """#2009: ``vera test --json`` writes non-finite ``Float64`` trial
    arguments as ``"nan"``, ``"inf"`` and ``"-inf"``."""
    cases = [
        ("nan", "float_is_nan(@Float64.0)", "nan"),
        ("pinf", "float_is_infinite(@Float64.0) && @Float64.0 > 0.0", "inf"),
        ("ninf", "float_is_infinite(@Float64.0) && @Float64.0 < 0.0", "-inf"),
    ]
    for name, pin, expected in cases:
        src = f"""\
public fn f(@Float64 -> @Int)
  requires({pin})
  ensures(array_length(string_chars(int_to_string(@Int.result))) == 99)
  effects(pure)
{{
  0
}}
"""
        path = _write(tmp_path, f"t_{name}.vera", src)
        ran = pipeline.cli("test", "--json", "--trials", "3", path)
        assert ran.returncode == 1, ran.stdout
        env = _strict_loads(ran.stdout)
        failures = env["functions"][0]["failures"]
        assert failures, env
        actual = failures[0]["args"]["@Float64.0"]
        assert actual == expected and type(actual) is type(expected), env


_NEGATIVE_ZERO_ONLY_SRC = """\
public fn f(@Float64 -> @Int)
  requires(@Float64.0 == 0.0 && 1.0 / @Float64.0 < 0.0)
  ensures(array_length(string_chars(int_to_string(@Int.result))) == 99)
  effects(pure)
{
  0
}
"""


def test_repro_2009_a_failing_trials_negative_zero_keeps_its_sign(
    tmp_path: Path,
) -> None:
    """A failing trial's argument is the input that reproduces the failure,
    so ``-0.0`` stays ``-0.0``.  The precondition here admits ``-0.0`` alone
    (``1.0 / -0.0`` is negative infinity and ``1.0 / 0.0`` is positive), so
    an envelope that wrote ``0.0`` would name an argument the function does
    not accept, and would disagree with the text report."""
    path = _write(tmp_path, "t_nzero.vera", _NEGATIVE_ZERO_ONLY_SRC)
    ran = pipeline.cli("test", "--json", "--trials", "3", path)
    assert ran.returncode == 1, ran.stdout
    env = _strict_loads(ran.stdout)
    actual = env["functions"][0]["failures"][0]["args"]["@Float64.0"]
    assert type(actual) is float and actual == 0.0, env
    assert math.copysign(1.0, actual) < 0, env
    text = pipeline.cli("test", "--trials", "3", path)
    assert "@Float64.0 = -0.0" in text.stdout, text.stdout


def test_repro_2009_ast_json_keeps_a_float_as_it_is() -> None:
    """``vera ast --json`` prints the tree, so a finite float is written as
    it is held, sign of zero included."""
    from vera.ast import _serialise

    assert math.copysign(1.0, _serialise(-0.0)) < 0
    assert math.copysign(1.0, _serialise(0.0)) > 0
    assert _serialise(1.5) == 1.5


def test_repro_2009_ast_json_overflow_float_literal(tmp_path: Path) -> None:
    """#2009: ``vera ast --json`` on a decimal float literal that overflows
    IEEE 754 binary64 wrote ``"inf"``.  Since #2021 no literal is infinite:
    the program is refused (E041), the refusal a strict JSON envelope, and
    the tree's writer still writes a non-finite float it is handed as the
    text ``float_to_string`` gives, never bare ``Infinity``."""
    from vera.ast import _serialise

    big = "9" * 310 + ".0"
    src = f"""\
public fn f(@Unit -> @Float64)
  requires(true)
  ensures(true)
  effects(pure)
{{
  {big}
}}
"""
    path = _write(tmp_path, "big.vera", src)
    ran = pipeline.cli("ast", "--json", path)
    assert ran.returncode != 0
    parsed = _strict_loads(ran.stdout)
    assert [d["error_code"] for d in parsed["diagnostics"]] == ["E041"]
    assert _serialise(math.inf) == "inf"
    assert _serialise(-math.inf) == "-inf"
    assert _serialise(math.nan) == "nan"


def test_repro_2009_writer_refuses_unnormalised_non_finite() -> None:
    """#2009 writer invariant: the JSON envelope writer passes
    ``allow_nan=False`` so an unnormalised non-finite float raises
    ``ValueError`` instead of emitting invalid JSON."""
    dump = getattr(cli, "dump_envelope", None)
    assert callable(dump), "vera.cli must expose dump_envelope"
    for bad in (math.nan, math.inf, -math.inf):
        with pytest.raises(ValueError):
            dump({"ok": True, "value": bad})


def test_repro_2009_every_cli_and_server_json_dumps_disallows_nan() -> None:
    """Drift guard: every ``json.dumps`` call in ``vera/cli.py`` and
    ``vera/runtime/server.py`` passes ``allow_nan=False``."""
    root = Path(__file__).parent.parent
    offenders: list[str] = []
    for rel in ("vera/cli.py", "vera/runtime/server.py"):
        tree = py_ast.parse((root / rel).read_text(encoding="utf-8"), filename=rel)
        for node in py_ast.walk(tree):
            if not isinstance(node, py_ast.Call):
                continue
            func = node.func
            is_json_dumps = (
                isinstance(func, py_ast.Attribute)
                and func.attr == "dumps"
                and isinstance(func.value, py_ast.Name)
                and func.value.id in ("json", "_json")
            )
            if not is_json_dumps:
                continue
            has_allow_nan_false = any(
                kw.arg == "allow_nan"
                and isinstance(kw.value, py_ast.Constant)
                and kw.value.value is False
                for kw in node.keywords
            )
            if not has_allow_nan_false:
                offenders.append(f"{rel}:{node.lineno}")
    assert not offenders, (
        f"json.dumps without allow_nan=False: {', '.join(offenders)}"
    )


# =====================================================================
# Class instrument matrix A: float values × composite container shapes
# =====================================================================

_FLOAT_SAMPLES: list[tuple[str, float]] = [
    ("nan", math.nan),
    ("pos_inf", math.inf),
    ("neg_inf", -math.inf),
    ("neg_zero", -0.0),
    ("pos_zero", 0.0),
    ("finite_frac", 1.5),
    ("finite_neg_large", -1e308),
]


def _expected_result_float(v: float) -> float | str:
    """What a result is written as: a zero is ``0.0`` (#1978)."""
    if not math.isfinite(v):
        return float_text(v)
    return v + 0.0


def _expected_argument_float(v: float) -> float | str:
    """What a trial's argument is written as: the value, sign of zero
    included."""
    if not math.isfinite(v):
        return float_text(v)
    return v


def _same(got: Any, expected: Any) -> bool:
    """*got* is *expected*, leaf by leaf, with the type and the sign of
    every float compared: ``-0.0 == 0.0``, so ``==`` alone cannot tell a
    zero that kept its sign from one that lost it."""
    if isinstance(expected, list):
        return (isinstance(got, list) and len(got) == len(expected)
                and all(_same(g, e) for g, e in zip(got, expected)))
    if isinstance(expected, dict):
        return (isinstance(got, dict) and got.keys() == expected.keys()
                and all(_same(got[k], e) for k, e in expected.items()))
    if isinstance(expected, float):
        return (type(got) is float and got == expected
                and math.copysign(1.0, got) == math.copysign(1.0, expected))
    return type(got) is type(expected) and got == expected


def _wrap_shape(shape: str, val: float) -> Any:
    if shape == "scalar":
        return val
    if shape == "array":
        return [val, 1.25]
    if shape == "tuple":
        return (val, "tag")
    if shape == "record":
        return {"constructor": "Box", "fields": {"x": val, "ok": True}}
    if shape == "nested":
        return [{"pair": (val, [val, 0.0])}]
    raise AssertionError(shape)


def _expected_shape(shape: str, val: float) -> Any:
    ev = _expected_result_float(val)
    if shape == "scalar":
        return ev
    if shape == "array":
        return [ev, 1.25]
    if shape == "tuple":
        return [ev, "tag"]
    if shape == "record":
        return {"constructor": "Box", "fields": {"x": ev, "ok": True}}
    if shape == "nested":
        return [{"pair": [ev, [ev, 0.0]]}]
    raise AssertionError(shape)


@pytest.mark.parametrize("shape", ["scalar", "array", "tuple", "record", "nested"])
@pytest.mark.parametrize("label,val", _FLOAT_SAMPLES, ids=[s[0] for s in _FLOAT_SAMPLES])
def test_matrix_run_envelope_float_shapes(
    shape: str, label: str, val: float,
) -> None:
    """Every float sample in every composite container shape serialises to
    strict RFC 8259 JSON through ``run_envelope`` + ``dump_envelope``."""
    del label
    er = ExecuteResult(value=_wrap_shape(shape, val), stdout="")
    env = cli.run_envelope("m.vera", "f", ["f"], er, [])
    raw = cli.dump_envelope(env)
    parsed = _strict_loads(raw)
    assert _same(parsed["value"], _expected_shape(shape, val)), raw


@pytest.mark.parametrize("label,val", _FLOAT_SAMPLES, ids=[s[0] for s in _FLOAT_SAMPLES])
def test_matrix_trial_json_float_args(label: str, val: float) -> None:
    """Every float sample in a failing trial's ``args`` serialises to strict
    RFC 8259 JSON through ``_trial_json`` + ``dump_envelope``."""
    del label
    trial = TrialResult(
        fn_name="f",
        args={"@Float64.0": val, "@Int.0": 7, "@Bool.0": True},
        status="fail",
        message="contract violation",
        trap_kind="contract_violation",
    )
    entry = cli._trial_json(trial, distrust=False)
    raw = cli.dump_envelope(entry)
    parsed = _strict_loads(raw)
    assert _same(parsed["args"]["@Float64.0"], _expected_argument_float(val)), raw
    assert parsed["args"]["@Int.0"] == 7 and parsed["args"]["@Bool.0"] is True


# =====================================================================
# Class instrument matrix B: end-to-end vera run --json across result types
# =====================================================================

_RUN_RESULT_CASES: list[tuple[str, str, str, object]] = [
    ("float_nan_builtin", "@Float64", "nan()", "nan"),
    ("float_pos_inf_builtin", "@Float64", "infinity()", "inf"),
    ("float_neg_inf_builtin", "@Float64", "0.0 - infinity()", "-inf"),
    ("float_nan_div", "@Float64", "0.0 / 0.0", "nan"),
    ("float_pos_inf_div", "@Float64", "1.0 / 0.0", "inf"),
    ("float_neg_inf_div", "@Float64", "-1.0 / 0.0", "-inf"),
    ("float_neg_zero", "@Float64", "-0.0", 0.0),
    ("float_pos_zero", "@Float64", "0.0", 0.0),
    ("float_finite", "@Float64", "42.5", 42.5),
    ("int_result", "@Int", "-7", -7),
    ("nat_result", "@Nat", "7", 7),
    ("bool_result", "@Bool", "true", 1),
    ("string_result", "@String", '"ok"', "ok"),
    ("unit_result", "@Unit", "()", None),
    ("array_float_result", "@Array<Float64>", "[nan(), infinity(), -0.0]", None),
    ("tuple_float_result", "@Tuple<Float64, Int>", "Tuple(nan(), 1)", None),
    ("option_float_result", "@Option<Float64>", "Some(infinity())", None),
]


@pytest.mark.parametrize(
    "case_id,ret_ty,body,expected",
    _RUN_RESULT_CASES,
    ids=[c[0] for c in _RUN_RESULT_CASES],
)
def test_matrix_e2e_run_json_result_types(
    case_id: str, ret_ty: str, body: str, expected: object, tmp_path: Path,
) -> None:
    """End-to-end ``vera run --json`` over scalar and composite result types
    always yields strict RFC 8259 JSON."""
    src = f"""\
public fn f(@Unit -> {ret_ty})
  requires(true)
  ensures(true)
  effects(pure)
{{
  {body}
}}
"""
    path = _write(tmp_path, f"{case_id}.vera", src)
    ran = pipeline.cli("run", "--json", path, "--fn", "f")
    assert ran.returncode == 0, ran.stderr
    env = _strict_loads(ran.stdout)
    assert env["ok"] is True
    if case_id not in (
        "array_float_result", "tuple_float_result", "option_float_result",
    ):
        assert _same(env["value"], expected), ran.stdout


# =====================================================================
# Class instrument matrix C: end-to-end vera test --json & verify --json
# =====================================================================

_VERIFY_NON_FINITE_CASES: list[tuple[str, str, str]] = [
    ("nan", "float_is_nan(@Float64.0)", "nan()"),
    ("pos_inf", "float_is_infinite(@Float64.0) && @Float64.0 > 0.0", "infinity()"),
    ("neg_inf", "float_is_infinite(@Float64.0) && @Float64.0 < 0.0", "0.0 - infinity()"),
]


@pytest.mark.parametrize(
    "case_id,pin,expected_ce",
    _VERIFY_NON_FINITE_CASES,
    ids=[c[0] for c in _VERIFY_NON_FINITE_CASES],
)
def test_matrix_e2e_verify_json_non_finite_counterexample(
    case_id: str, pin: str, expected_ce: str, tmp_path: Path,
) -> None:
    """``vera verify --json`` with a non-finite ``Float64`` counterexample
    emits strict RFC 8259 JSON."""
    src = f"""\
public fn f(@Float64 -> @Float64)
  requires({pin})
  ensures(@Float64.result == 0.0)
  effects(pure)
{{
  @Float64.0
}}
"""
    path = _write(tmp_path, f"v_{case_id}.vera", src)
    ran = pipeline.cli("verify", "--json", path)
    assert ran.returncode == 1, ran.stdout
    env = _strict_loads(ran.stdout)
    assert env["ok"] is False
    assert expected_ce in env["diagnostics"][0]["description"]
