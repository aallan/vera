"""The per-module record of emitted runtime checks (#1479).

``CompileResult.emitted_checks`` says which runtime checks a compiled module
contains: one :class:`vera.trap_registry.EmittedCheck` per check, naming the
emitter from :data:`vera.trap_registry.TRAP_EMITTERS`, the trap kind the
check reports, the verifier obligation kinds it is the runtime half of, the
WASM function it sits in, and the source span of the node it guards.  It is
the codegen side of the obligation differential (#1480), so what matters is
that it is COMPLETE (every check the module holds is listed) and EXACT
(nothing the module lacks is listed).

The cells here hold those two properties:

* every per-site emitter the registry names has a fixture that compiles a
  program through the real pipeline and finds that emitter's check in the
  record, at the span the emitter's row says it locates;
* a check emitted into a closure body, a ``where`` helper, or a postcondition
  lands in the record under the function it actually sits in;
* a check whose function is dropped after compiling, or whose translation is
  thrown away and redone, is not listed;
* a generic body contributes one entry per monomorphised clone, and an
  imported body's entries name the imported file.
"""
from __future__ import annotations

from vera.typed import build as build_typed

import json
from collections import Counter
from pathlib import Path

import pytest

from tests.codegen_helpers import skip_map_inserts  # noqa: F401  (the fixture)
from tests.codegen_helpers import wat_fn_body
from tests.module_fixture_helpers import build_multi_module
from vera.checker import typecheck_with_artifacts
from vera.codegen import compile as codegen_compile
from vera.codegen import CodeGenerator
from vera.codegen.api import CompileResult, execute
from vera.parser import parse_to_ast
from vera.skip import CodegenInvariantError
from vera.builtins import BUILTINS
from vera.trap_registry import (
    CHECK_MARKER_RE,
    DOMAIN_CHECK_EMITTERS,
    TRAP_EMITTERS,
    TRAP_KINDS,
    EmittedCheck,
    signal_call_pattern,
)
from tests import pipeline


def _compile(source: str, file: str = "prog.vera") -> CompileResult:
    """Parse, check (collecting artifacts) and compile, as `vera compile`
    does — the overflow classifier and the narrowing guards read the
    checker's side tables, so a bare transform-and-compile would measure a
    different backend."""
    compiled = pipeline.compile(source, file=file)
    assert compiled.checked is not None
    _ = compiled.parsed.program  # raises the parse or transform error, if any
    errors = [d.description for d in compiled.checked.errors]
    assert not errors, f"fixture does not type-check: {errors}"
    result = compiled.result
    assert result.ok, [d.description for d in result.diagnostics]
    return result


def _by_emitter(result: CompileResult, emitter: str) -> list[EmittedCheck]:
    return [c for c in result.emitted_checks if c.emitter == emitter]


_HEAD = "  requires(true) ensures(true) effects(pure)\n"

#: One program per per-site emitter, and the line its check must be
#: located on.  Keyed by the TRAP_EMITTERS key, so a registry row without a
#: fixture — or a fixture for a row that no longer exists — is a failure of
#: `test_every_per_site_emitter_has_a_fixture`, not a silent gap.
FIXTURES: dict[str, tuple[str, int]] = {
    "wasm/operators.py:_emit_overflow_guard": (
        "public fn f(@Int, @Int -> @Int)\n" + _HEAD
        + "{\n  @Int.1 + @Int.0\n}\n", 4),
    "wasm/operators.py:_emit_nat_sub_guard": (
        "public fn f(@Nat, @Nat -> @Nat)\n" + _HEAD
        + "{\n  @Nat.1 - @Nat.0\n}\n", 4),
    "wasm/operators.py:_translate_binary": (
        "public fn f(@Int, @Int -> @Int)\n" + _HEAD
        + "{\n  @Int.1 / @Int.0\n}\n", 4),
    "wasm/operators.py:_note_quotient_overflow": (
        "public fn f(@Int, @Int -> @Int)\n" + _HEAD
        + "{\n  @Int.1 / @Int.0\n}\n", 4),
    "wasm/operators.py:_emit_nat_bind_guard": (
        "public fn f(@Int -> @Nat)\n" + _HEAD
        + "{\n  let @Nat = @Int.0;\n  @Nat.0\n}\n", 4),
    "wasm/coercion.py:_emit_component_coercion": (
        "public fn f(@Option<Int> -> @Nat)\n" + _HEAD
        + "{\n  let @Option<Nat> = @Option<Int>.0;\n"
        "  option_unwrap_or(@Option<Nat>.0, 0)\n}\n", 4),
    "wasm/operators.py:_translate_assert": (
        "public fn f(@Int -> @Int)\n" + _HEAD
        + "{\n  assert(@Int.0 > 0);\n  @Int.0\n}\n", 4),
    "wasm/data.py:_translate_index_expr": (
        "public fn f(@Int -> @Int)\n" + _HEAD
        + "{\n  let @Array<Int> = [1, 2, 3];\n  @Array<Int>.0[@Int.0]\n}\n",
        5),
    # A built-in's declared domain, compiled at the call (#1502): one
    # emitter for the contract channel and one for `string_char_code`'s
    # index kind, whatever the built-in.
    "wasm/calls.py:_domain_index_trap": (
        "public fn f(@Int -> @Nat)\n" + _HEAD
        + '{\n  string_char_code("abc", @Int.0)\n}\n', 4),
    "wasm/calls.py:_domain_contract_trap": (
        "public fn f(@Int, @Int, @Int -> @Int)\n" + _HEAD
        + "{\n  clamp(@Int.2, @Int.1, @Int.0)\n}\n", 4),
    "wasm/calls_math.py:_translate_float_to_int": (
        "public fn f(@Float64 -> @Int)\n" + _HEAD
        + "{\n  float_to_int(@Float64.0)\n}\n", 4),
    "wasm/calls_math.py:_translate_abs": (
        "public fn f(@Int -> @Int)\n" + _HEAD
        + "{\n  abs(@Int.0)\n}\n", 4),
    "wasm/calls_math.py:_translate_floor": (
        "public fn f(@Float64 -> @Int)\n" + _HEAD
        + "{\n  floor(@Float64.0)\n}\n", 4),
    "wasm/calls_math.py:_translate_ceil": (
        "public fn f(@Float64 -> @Int)\n" + _HEAD
        + "{\n  ceil(@Float64.0)\n}\n", 4),
    "wasm/calls_math.py:_translate_round": (
        "public fn f(@Float64 -> @Int)\n" + _HEAD
        + "{\n  round(@Float64.0)\n}\n", 4),
    "codegen/contracts.py:_compile_preconditions": (
        "public fn f(@Int -> @Int)\n"
        "  requires(@Int.0 > 0) ensures(true) effects(pure)\n"
        "{\n  @Int.0\n}\n", 2),
    "codegen/contracts.py:_compile_postconditions": (
        "public fn f(@Int -> @Int)\n"
        "  requires(true) ensures(@Int.result == @Int.0) effects(pure)\n"
        "{\n  @Int.0\n}\n", 2),
    "codegen/contracts.py:_emit_refinement_check": (
        "type Pos = { @Int | @Int.0 > 0 };\n"
        "public fn f(@Pos -> @Int)\n" + _HEAD + "{\n  @Pos.0\n}\n", 2),
    "codegen/contracts.py:_compile_decreases_entry": (
        "public fn f(@Nat -> @Nat)\n"
        "  requires(true) ensures(true) decreases(@Nat.0) effects(pure)\n"
        "{\n  if @Nat.0 == 0 then { 0 } else { f(@Nat.0 - 1) }\n}\n", 2),
    "codegen/contracts.py:_dec_self_tail_prefix": (
        "public fn f(@Nat, @Nat -> @Nat)\n"
        "  requires(true) ensures(true) decreases(@Nat.1) effects(pure)\n"
        "{\n  if @Nat.1 == 0 then { @Nat.0 } else "
        "{ f(@Nat.1 - 1, @Nat.0 + 1) }\n}\n", 2),
}


def test_every_per_site_emitter_has_a_fixture() -> None:
    """The fixture table and the registry name the same emitters."""
    per_site = {key for key, row in TRAP_EMITTERS.items() if row.per_site}
    assert set(FIXTURES) == per_site, (
        f"registry rows with no fixture: {sorted(per_site - set(FIXTURES))}; "
        f"fixtures for no registry row: {sorted(set(FIXTURES) - per_site)}"
    )


@pytest.mark.parametrize("emitter", sorted(FIXTURES))
def test_a_fixture_records_its_emitter(emitter: str) -> None:
    """Compiling the emitter's fixture lists its check, at its line, with
    the kind and obligations its registry row states."""
    source, line = FIXTURES[emitter]
    result = _compile(source)
    found = _by_emitter(result, emitter)
    assert found, (
        f"{emitter} emitted nothing the record lists; record: "
        f"{[(c.emitter, c.line) for c in result.emitted_checks]}"
    )
    row = TRAP_EMITTERS[emitter]
    for check in found:
        assert check.kind == row.kind
        assert check.obligations == row.obligations
        assert check.function == "f"
        assert check.line == line, (check.line, check.column)
        assert check.column > 0
        assert check.file == "prog.vera"
        assert check.prelude is False


#: A call of each built-in that declares a domain reporting through the
#: contract channel, over its parameters, so the verifier refutes its
#: `call_pre` obligation (E501), and the line the call is on.
_DOMAIN_CALLS: dict[str, str] = {
    "clamp": FIXTURES["wasm/calls.py:_domain_contract_trap"][0],
    "float_clamp": (
        "public fn f(@Float64, @Float64, @Float64 -> @Float64)\n" + _HEAD
        + "{\n  float_clamp(@Float64.2, @Float64.1, @Float64.0)\n}\n"),
    "decimal_from_float": (
        "public fn f(@Float64 -> @Float64)\n" + _HEAD
        + "{\n  decimal_to_float(decimal_from_float(@Float64.0))\n}\n"),
    "string_repeat": (
        "public fn f(@Nat -> @Nat)\n" + _HEAD
        + '{\n  string_length(string_repeat("ab", @Nat.0))\n}\n'),
    "string_pad_start": (
        "public fn f(@Nat -> @Nat)\n" + _HEAD
        + '{\n  string_length(string_pad_start("a", @Nat.0, "x"))\n}\n'),
    "string_pad_end": (
        "public fn f(@Nat -> @Nat)\n" + _HEAD
        + '{\n  string_length(string_pad_end("a", @Nat.0, "x"))\n}\n'),
    "array_range": (
        "public fn f(@Int, @Int -> @Int)\n" + _HEAD
        + "{\n  array_length(array_range(@Int.1, @Int.0))\n}\n"),
    # #509: a code point below 128, one byte that is a character.
    "string_from_char_code": (
        "public fn f(@Nat -> @Nat)\n" + _HEAD
        + "{\n  string_length(string_from_char_code(@Nat.0))\n}\n"),
}


def _never_refuted() -> set[str]:
    """The built-ins whose clause calls a function the library declares in
    Vera, which the verifier reads through its contract: no call of one is
    refuted, so `_DOMAIN_CALLS` has none (`string_slice`'s character
    boundaries, #509); `_UNDECIDED` holds each, and
    `tests/test_string_is_utf8_509.py` runs its refusal."""
    from vera.builtin_domains import clause_calls
    from vera.builtins import Prelude
    return {name for name, spec in BUILTINS.items() if spec.domain is not None
            and any(isinstance(BUILTINS[c].lowering, Prelude)
                    for c in clause_calls(name) if c in BUILTINS)}


def _domain_emitter(builtin: str) -> str:
    domain = BUILTINS[builtin].domain
    assert domain is not None, builtin
    return DOMAIN_CHECK_EMITTERS[domain.kind]


def test_every_contract_domain_has_a_call() -> None:
    """The table above is every built-in whose domain reports through the
    contract channel."""
    assert set(_DOMAIN_CALLS) == {
        name for name, spec in BUILTINS.items()
        if spec.domain is not None
        and spec.domain.kind == "contract_violation"} - _never_refuted()


#: A refused argument tuple for each, NaN and the infinities written as
#: Python floats, which the host passes as f64.
_NAN = float("nan")
_INF = float("inf")
_DOMAIN_REFUSALS: list[tuple[str, list[int | float]]] = [
    ("clamp", [5, 10, 0]),
    ("float_clamp", [0.5, 1.0, 0.0]),
    ("float_clamp", [0.5, _NAN, 1.0]),
    ("float_clamp", [0.5, 0.0, _NAN]),
    ("decimal_from_float", [_NAN]),
    ("decimal_from_float", [_INF]),
    ("decimal_from_float", [-_INF]),
    # #1502: a size past the 2^31 bytes no heap holds, and past 2^32, which
    # the narrowing to i32 used to reduce to a small size.
    ("string_repeat", [2000000000]),
    ("string_repeat", [2 ** 32 + 1]),
    ("string_pad_start", [2 ** 32 + 2]),
    ("string_pad_end", [2 ** 32 + 2]),
    ("array_range", [0, 2 ** 32 + 1]),
    ("array_range", [-(2 ** 63), 2 ** 63 - 1]),
    # #509: the first code past ASCII, and one whose low byte is ASCII.
    ("string_from_char_code", [128]),
    ("string_from_char_code", [2 ** 32 + 65]),
]


@pytest.mark.parametrize(
    ("builtin", "args"), _DOMAIN_REFUSALS,
    ids=["clamp-reversed", "float_clamp-reversed", "float_clamp-nan-lo",
         "float_clamp-nan-hi", "decimal_from_float-nan",
         "decimal_from_float-inf", "decimal_from_float-neg-inf",
         "string_repeat-past-2^31", "string_repeat-past-2^32",
         "string_pad_start-past-2^32", "string_pad_end-past-2^32",
         "array_range-past-2^32", "array_range-whole-int-range",
         "string_from_char_code-128", "string_from_char_code-past-2^32"])
def test_a_builtin_domain_fixture_fires_its_check(
    builtin: str, args: list[int | float],
) -> None:
    """The domain check the call records is the one that stops it: run
    outside the domain, the call traps with its row's kind, naming the
    built-in and its declared `requires`; and the one check the record lists
    sits where the verifier puts the call's `call_pre` obligation, which it
    refutes (E501) over unconstrained parameters."""
    emitter = _domain_emitter(builtin)
    source = _DOMAIN_CALLS[builtin]
    domain = BUILTINS[builtin].domain
    assert domain is not None
    result = _compile(source)
    [check] = _by_emitter(result, emitter)
    ran = pipeline.run(result, "f", args)
    assert ran.trap is not None, ran.value
    assert ran.trap.kind == TRAP_EMITTERS[emitter].kind
    message = str(ran.trap)
    assert f"Precondition violation in built-in {builtin}(" in message, message
    assert f"requires({domain.requires}) failed" in message, message
    verified = pipeline.verify(source, file="prog.vera")
    assert [(o.status, o.error_code, o.line, o.column)
            for o in verified.obligations if o.kind == "call_pre"] == [
        ("violated", "E501", check.line, check.column)]


#: The same calls over a value the verifier cannot state, so each
#: `call_pre` obligation is Tier 3 (E532) and the join must find the check.
_UNDECIDED: dict[str, str] = {
    "clamp": (
        "public fn f(@Int -> @Int)\n"
        "  requires(true) ensures(true) effects(<Random>)\n"
        "{\n  let @Int = Random.random_int(0, 10);\n"
        "  clamp(5, @Int.1, @Int.0)\n}\n"),
    "float_clamp": (
        "public fn f(@Float64 -> @Float64)\n"
        "  requires(true) ensures(true) effects(<Random>)\n"
        "{\n  let @Float64 = Random.random_float(());\n"
        "  float_clamp(0.5, @Float64.0, @Float64.1)\n}\n"),
    "decimal_from_float": (
        "public fn f(@Unit -> @Float64)\n"
        "  requires(true) ensures(true) effects(<Random>)\n"
        "{\n  decimal_to_float(decimal_from_float("
        "Random.random_float(())))\n}\n"),
    # #1502: a string whose byte length the verifier cannot state, and a
    # count from an effect operation.
    "string_repeat": (
        "public fn f(@String -> @Nat)\n" + _HEAD
        + "{\n  string_length(string_repeat(@String.0, 3))\n}\n"),
    **{
        f"string_pad_{side}": (
            "public fn f(@Unit -> @Nat)\n"
            "  requires(true) ensures(true) effects(<Random>)\n"
            "{\n  let @Nat = option_unwrap_or("
            "int_to_nat(Random.random_int(0, 10)), 0);\n"
            f'  string_length(string_pad_{side}("a", @Nat.0, "x"))\n}}\n')
        for side in ("start", "end")
    },
    "array_range": (
        "public fn f(@Unit -> @Int)\n"
        "  requires(true) ensures(true) effects(<Random>)\n"
        "{\n  let @Int = Random.random_int(0, 10);\n"
        "  array_length(array_range(0, @Int.0))\n}\n"),
    "string_char_code": (
        "public fn f(@String -> @Nat)\n" + _HEAD
        + "{\n  string_char_code(@String.0, 0)\n}\n"),
    # #509: a code from an effect operation, and a string whose bytes the
    # verifier does not state, which every call of string_slice is.
    "string_from_char_code": (
        "public fn f(@Unit -> @Nat)\n"
        "  requires(true) ensures(true) effects(<Random>)\n"
        "{\n  let @Nat = option_unwrap_or("
        "int_to_nat(Random.random_int(0, 200)), 0);\n"
        "  string_length(string_from_char_code(@Nat.0))\n}\n"),
    "string_slice": (
        "public fn f(@String -> @Nat)\n" + _HEAD
        + "{\n  string_length(string_slice(@String.0, 0, 1))\n}\n"),
}


def test_every_domain_has_an_undecided_call() -> None:
    assert set(_UNDECIDED) == {
        name for name, spec in BUILTINS.items() if spec.domain is not None}


@pytest.mark.parametrize("builtin", sorted(_UNDECIDED))
def test_an_undecided_builtin_domain_check_is_reconciled(builtin: str) -> None:
    """`vera verify` joins the domain check with the Tier 3 `call_pre`
    obligation it is the runtime half of: one match, no mismatch, neither
    E541 nor W004."""
    source = _UNDECIDED[builtin]
    assert len(_by_emitter(_compile(source), _domain_emitter(builtin))) == 1
    verified = pipeline.verify(source, file="prog.vera", reconcile=True)
    assert verified.ok, verified.errors
    assert [(o.status, o.error_code) for o in verified.obligations
            if o.kind == "call_pre"] == [("tier3", "E532")]
    assert verified.reconciled is not None
    report = verified.reconciled.report()
    assert report["matched"] == 1 and report["mismatches"] == [], report
    assert not [d for d in verified.diagnostics
                if d.error_code in ("E541", "W004")]


def test_every_kind_a_row_names_exists() -> None:
    """A registry row's kind is a kind a host can report."""
    for key, row in TRAP_EMITTERS.items():
        assert row.kind in TRAP_KINDS, key


def test_the_record_serialises_to_json() -> None:
    source, _ = FIXTURES["wasm/operators.py:_translate_assert"]
    result = _compile(source)
    payload = json.loads(json.dumps(
        [c.to_dict() for c in result.emitted_checks]))
    assert payload and payload[0]["kind"] == "assertion_failed"
    assert payload[0]["obligations"] == ["assert"]


# ---------------------------------------------------------------------------
# Where a check sits: the per-scope seams
# ---------------------------------------------------------------------------

def test_a_check_in_a_closure_body_is_recorded_under_the_closure() -> None:
    """The closure's own context merges its record at the lift seam, under
    the lifted function's name."""
    result = _compile(
        "public fn f(@Int -> @Int)\n" + _HEAD
        + "{\n  let @Array<Int> = array_map([1, 2], fn(@Int -> @Int)"
        " effects(pure) { @Int.0 / 1 });\n  @Array<Int>.0[0]\n}\n")
    div = _by_emitter(result, "wasm/operators.py:_translate_binary")
    assert [c.function for c in div] == ["anon_0"], div
    assert div[0].line == 4


def test_a_check_in_a_where_helper_is_recorded_under_the_helper() -> None:
    result = _compile(
        "public fn f(@Int -> @Int)\n" + _HEAD
        + "{\n  half(@Int.0)\n}\nwhere {\n"
        "  fn half(@Int -> @Int)\n" + _HEAD
        + "  {\n    @Int.0 / 2\n  }\n}\n")
    div = _by_emitter(result, "wasm/operators.py:_translate_binary")
    # A `where` helper is emitted under its owner-qualified symbol.
    assert [c.function for c in div] == ["f$where$half"], div
    assert div[0].line == 10


def test_a_check_in_a_postcondition_is_recorded() -> None:
    """A check lowered while compiling an `ensures(...)` sits in the
    function body like any other; the merge runs after the postcondition
    phase, so it is not lost."""
    result = _compile(
        "public fn f(@Int -> @Int)\n"
        "  requires(true) ensures(@Int.result / 1 == @Int.0) effects(pure)\n"
        "{\n  @Int.0\n}\n")
    div = _by_emitter(result, "wasm/operators.py:_translate_binary")
    assert [(c.function, c.line) for c in div] == [("f", 2)], div


def test_a_self_tail_check_is_recorded_once_per_splice() -> None:
    """The self-tail `decreases` prefix is built once and spliced at every
    self-recursive `return_call`; two tail sites are two checks."""
    result = _compile(
        "public fn f(@Nat, @Nat -> @Nat)\n"
        "  requires(true) ensures(true) decreases(@Nat.1) effects(pure)\n"
        "{\n  if @Nat.1 == 0 then { @Nat.0 } else {\n"
        "    if @Nat.0 == 7 then { f(@Nat.1 - 1, 0) } "
        "else { f(@Nat.1 - 1, 7) }\n  }\n}\n")
    tail = _by_emitter(result, "codegen/contracts.py:_dec_self_tail_prefix")
    body = wat_fn_body(result.wat, "f")
    assert len(tail) == body.count("return_call $:f") == 2, (
        len(tail), body.count("return_call $:f"))


# ---------------------------------------------------------------------------
# What is NOT listed
# ---------------------------------------------------------------------------

#: A helper code generation drops: its `map_insert` raises the injected skip
#: (`skip_map_inserts`), as an Array-valued map's did before the check
#: refused one (E135, #1680).
_SKIPPED_HELPER = (
    "private fn tally(-> @Int) requires(true) ensures(true) effects(pure) {\n"
    '  let @Map<String, Int> = map_insert(map_new(), "a", 1);\n'
    "  map_size(@Map<String, Int>.0)\n}\n"
)


@pytest.mark.usefixtures("skip_map_inserts")
def test_a_dropped_function_takes_its_checks_with_it() -> None:
    """`g` compiles — emitting its division check — and is then dropped as
    a caller of a skipped function ([E620]); its check is not the module's.
    The surviving sibling's is."""
    source = _SKIPPED_HELPER + (
        "public fn g(@Int -> @Int)\n" + _HEAD
        + "{\n  tally() / @Int.0\n}\n"
        "public fn h(@Int -> @Int)\n" + _HEAD + "{\n  10 / @Int.0\n}\n")
    program = parse_to_ast(source)
    _diags, arts = typecheck_with_artifacts(program, source, file="d.vera")
    result = codegen_compile(
        build_typed(program, [], arts), source=source, file="d.vera")
    assert "g" not in result.exports and "h" in result.exports
    div = _by_emitter(result, "wasm/operators.py:_translate_binary")
    assert [c.function for c in div] == ["h"], div


def test_a_byte_operand_is_recorded_once() -> None:
    """A Byte comparison lowers its operands twice — once generally, then
    again at i32 — and emits only the second; the index check inside the
    operand must be listed once, not once per translation."""
    result = _compile(
        "public fn f(@Array<Byte>, @Byte -> @Bool)\n"
        "  requires(array_length(@Array<Byte>.0) > 0) ensures(true) "
        "effects(pure)\n"
        "{\n  @Array<Byte>.0[0] < @Byte.0\n}\n")
    index = _by_emitter(result, "wasm/data.py:_translate_index_expr")
    assert len(index) == 1, index


# ---------------------------------------------------------------------------
# Clones and imports
# ---------------------------------------------------------------------------

def test_a_generic_contributes_one_entry_per_clone() -> None:
    result = _compile(
        "private forall<T> fn pick(@T, @Int -> @T)\n" + _HEAD
        + "{\n  let @Int = 10 / @Int.0;\n  @T.0\n}\n"
        "public fn f(@Int -> @Int)\n" + _HEAD
        + "{\n  let @Bool = pick(true, @Int.0);\n  pick(1, @Int.0)\n}\n")
    div = _by_emitter(result, "wasm/operators.py:_translate_binary")
    clones = sorted(c.function for c in div)
    assert len(clones) == 2 and all(n.startswith("pick$") for n in clones), (
        clones)
    assert {c.line for c in div} == {4}


def test_an_imported_body_names_its_own_file(tmp_path: Path) -> None:
    files = {
        "lib.vera": (
            "module lib;\n"
            "public fn quot(@Int -> @Int)\n" + _HEAD
            + "{\n  100 / @Int.0\n}\n"),
        "main.vera": (
            "import lib(quot);\n"
            "public fn main(-> @Int)\n" + _HEAD + "{\n  quot(5)\n}\n"),
    }
    _verify_errors, result, cg_errors = build_multi_module(tmp_path, files)
    assert not cg_errors, cg_errors
    div = _by_emitter(result, "wasm/operators.py:_translate_binary")
    assert div, [c.emitter for c in result.emitted_checks]
    assert all(Path(c.file or "").name == "lib.vera" for c in div), div
    assert {c.line for c in div} == {5}


def test_the_record_matches_the_signals_in_the_module() -> None:
    """Per function, the record's contract and narrowing entries number
    exactly the module's calls to those signals — one call per check, so a
    phantom entry or a missed one shows as a count mismatch.  (`let @Int =
    @Nat.1` widens, which checks nothing.)"""
    result = _compile(
        "type Pos = { @Int | @Int.0 > 0 };\n"
        "public fn f(@Pos, @Int, @Nat -> @Int)\n"
        "  requires(@Int.0 != 3) ensures(@Int.result != 4) effects(pure)\n"
        "{\n  let @Nat = @Int.0;\n  let @Int = @Nat.1;\n  @Int.0\n}\n")
    body = wat_fn_body(result.wat, "f")
    recorded = Counter(c.kind for c in result.emitted_checks
                       if c.function == "f")
    for kind in ("contract_violation", "nat_guard"):
        emitted = len(signal_call_pattern(kind).findall(body))
        assert recorded[kind] == emitted > 0, (kind, recorded[kind], emitted)


def _record_mismatches(
    result: CompileResult, function: str,
) -> dict[str, tuple[int, int]]:
    """``kind -> (recorded, emitted)`` for every signalled kind on which the
    record and *function*'s body in the module disagree.  A native check (a
    division's `overflow` condition among them) has no signal to count, so
    only signalling entries are compared."""
    body = wat_fn_body(result.wat, function)
    recorded = Counter(
        c.kind for c in result.emitted_checks
        if c.function == function
        and not TRAP_EMITTERS[c.emitter].via.startswith("native:"))
    out: dict[str, tuple[int, int]] = {}
    for kind, row in TRAP_KINDS.items():
        if not row.code and kind != "contract_violation":
            continue
        emitted = len(signal_call_pattern(kind).findall(body))
        if recorded[kind] != emitted:
            out[kind] = (recorded[kind], emitted)
    return out


#: An arithmetic measure: the self-tail prefix evaluates it, so every copy
#: of the prefix carries the measure's own overflow guard.  `down` splices
#: the prefix at two tail sites; `nontail` builds it and splices it nowhere.
_ARITHMETIC_MEASURE = """\
public fn down(@Int, @Int -> @Int)
  requires(@Int.1 >= @Int.0)
  ensures(true)
  decreases(@Int.1 - @Int.0)
  effects(pure)
{
  if @Int.1 == @Int.0 then {
    0
  } else {
    if @Int.1 - @Int.0 > 5 then {
      down(@Int.1 - 2, @Int.0)
    } else {
      down(@Int.1 - 1, @Int.0)
    }
  }
}

public fn nontail(@Int, @Int -> @Int)
  requires(@Int.1 >= @Int.0)
  ensures(true)
  decreases(@Int.1 - @Int.0)
  effects(pure)
{
  if @Int.1 == @Int.0 then {
    0
  } else {
    1 + nontail(@Int.1 - 1, @Int.0)
  }
}
"""


@pytest.mark.parametrize(("function", "splices"), [("down", 2), ("nontail", 0)])
def test_the_self_tail_prefix_records_its_measure_per_splice(
    function: str, splices: int,
) -> None:
    """Every check the prefix's lowering emits — here the measure's own
    overflow guard — is in the module once per splice, and so in the
    record: twice for two tail sites, not at all for recursion the prefix
    never reaches."""
    result = _compile(_ARITHMETIC_MEASURE)
    body = wat_fn_body(result.wat, function)
    assert body.count(f"return_call $:{function}") == splices, body
    assert not _record_mismatches(result, function)


#: `f`'s refined formal lifts a closure whose own refinement leads back to
#: itself, so its worklist fails after one lift (E602) and hands its closure
#: id back; `main`'s closure is then emitted under that same id.
_RECYCLED_CLOSURE_ID = """\
type SelfRef = { @Int | @Int.0 > 0 && apply_fn(fn(@SelfRef -> @Int)
  effects(pure) { @SelfRef.0 }, 3) > 0 };

private fn f(@SelfRef -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  @SelfRef.0
}

public fn main(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  apply_fn(fn(@Int -> @Int) effects(pure) { @Int.0 + 1 }, 41)
}
"""


def test_a_failed_closure_worklist_takes_its_records_with_it() -> None:
    """The closure the failed worklist did lift recorded its refinement
    check; its id is reused by `main`'s closure, so a record that kept the
    entry would credit `$anon_0` with a check its body does not hold."""
    result = _compile(_RECYCLED_CLOSURE_ID)
    assert "E602" in {d.error_code for d in result.diagnostics}
    assert "(func $anon_0 " in result.wat
    assert not _record_mismatches(result, "anon_0")
    assert {c.kind for c in result.emitted_checks
            if c.function == "anon_0"} == {"overflow"}


#: A measure whose first component lowers (with its own overflow guard)
#: and whose second, a parameterised ADT, cannot be ranked: the whole
#: translation is abandoned, at the function's entry and at its self-tail
#: site, and the guard lowered for the first component is in neither.
_ABANDONED_MEASURE = """\
private data Seq<T> {
  Empty,
  More(T, Seq<T>)
}

public fn walk(@Int, @Seq<Int> -> @Int)
  requires(@Int.0 >= 0)
  ensures(true)
  decreases(@Int.0 + 1, @Seq<Int>.0)
  effects(pure)
{
  match @Seq<Int>.0 {
    Empty -> @Int.0,
    More(@Int, @Seq<Int>) -> walk(@Int.1, @Seq<Int>.0)
  }
}
"""


def test_an_abandoned_measure_translation_leaves_no_record() -> None:
    result = _compile(_ABANDONED_MEASURE)
    assert not _record_mismatches(result, "walk")
    assert "overflow" not in {c.kind for c in result.emitted_checks
                              if c.function == "walk"}


def test_no_record_marker_reaches_the_module_text() -> None:
    """The record is read back from the assembled text through markers on
    the checks' instructions, and the markers are taken out after: the WAT a
    caller sees is the WAT without them."""
    result = _compile(_ARITHMETIC_MEASURE)
    assert result.emitted_checks
    assert not CHECK_MARKER_RE.search(result.wat), result.wat[:400]


#: A program whose own text spells markers: a string it prints, and one inside
#: an assertion, whose trap message quotes it — both land in data segments.
_SPELLS_MARKERS = """\
private fn half(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{
  assert(string_length(" (;vera-check:1;)") == 17);
  @Int.0 / 2
}

public fn main(-> @Int)
  requires(true) ensures(true) effects(<IO>)
{
  IO.print(" (;vera-check:2;) (;vera-check:999999999;)");
  half(8)
}
"""


def test_a_program_string_that_spells_a_marker_is_left_alone() -> None:
    """Marker text inside a string literal is the program's, not a marker: it
    compiles, prints byte for byte, and the record lists the real checks."""
    result = _compile(_SPELLS_MARKERS)
    run = execute(result, fn_name="main")
    assert run.value == 4
    assert run.stdout == " (;vera-check:2;) (;vera-check:999999999;)"
    assert not _record_mismatches(result, "half")
    assert sorted(c.kind for c in result.emitted_checks
                  if c.function == "half") == [
        "assertion_failed", "divide_by_zero"]


def _marked(body: str) -> str:
    return f"(module\n  (func $:f\n{body}\n  )\n)\n"


def test_a_marker_naming_no_entry_is_an_invariant_error() -> None:
    generator = CodeGenerator(pipeline.typed(), source="", file="x.vera")
    with pytest.raises(CodegenInvariantError, match="names no entry"):
        generator._assemble_emitted_checks(
            _marked("    i64.div_s (;vera-check:424242;)"))


def test_a_marker_outside_every_function_is_an_invariant_error() -> None:
    generator = CodeGenerator(pipeline.typed(), source="", file="x.vera")
    generator._emitted_checks[424243] = (
        "wasm/operators.py:_translate_binary", None, ())
    with pytest.raises(CodegenInvariantError, match="outside every function"):
        generator._assemble_emitted_checks(
            "(module\n  (global $g i32 (i32.const 0)) (;vera-check:424243;)\n"
            + _marked("    nop")[len("(module\n"):])


@pytest.mark.parametrize(("body", "params", "kinds"), [
    ("@Int.1 / @Int.0", "@Int, @Int", ["divide_by_zero", "overflow"]),
    ("@Int.0 / (0 - 1)", "@Int", ["divide_by_zero", "overflow"]),
    ("@Int.0 / 5", "@Int", ["divide_by_zero"]),
    ("@Int.1 % @Int.0", "@Int, @Int", ["divide_by_zero"]),
    ("@Nat.1 / @Nat.0", "@Nat, @Nat", ["divide_by_zero"]),
    ("@Nat.0 / 9223372036854775807", "@Nat", ["divide_by_zero"]),
    ("@Nat.0 / 7", "@Nat", ["divide_by_zero"]),
    ("@Int.0 / @Nat.0", "@Int, @Nat", ["divide_by_zero"]),
    ("@Nat.0 / @Int.0", "@Nat, @Int", ["divide_by_zero"]),
], ids=["int-by-int", "by-a-computed-minus-one", "by-five", "remainder",
        "nat-by-nat", "nat-by-the-top-of-the-range", "nat-by-seven",
        "int-by-nat", "nat-by-int"])
def test_a_division_lists_its_overflow_condition_where_it_can_occur(
    body: str, params: str, kinds: list[str],
) -> None:
    """`i64.div_s` traps on a zero divisor and on `INT_MIN / -1`: a division
    lowered to it whose divisor can hold -1's bits is two checks on one
    instruction.  A `@Nat` operand meets neither half of the pair, holding
    neither `INT_MIN` nor -1 (spec §2.2; on the u64 `Nat` it met it at
    2^63 / (2^64 - 1), #1504); a remainder cannot overflow, and a literal
    divisor other than -1 cannot meet it."""
    result = _compile(
        f"public fn f({params} -> @Int)\n" + _HEAD + "{\n  " + body + "\n}\n")
    division = {"wasm/operators.py:_translate_binary",
                "wasm/operators.py:_note_quotient_overflow"}
    assert sorted(c.kind for c in result.emitted_checks
                  if c.function == "f" and c.emitter in division) == kinds


@pytest.mark.usefixtures("skip_map_inserts")
def test_a_removed_closure_takes_its_checks_with_it() -> None:
    """A closure calling a skipped function drops `g`, and a dropped
    function's closures leave the module with it (#1795): no definition, no
    table entry.  The division the closure's body was compiled with is not
    in the module and must not be listed; `h`'s is."""
    source = _SKIPPED_HELPER + (
        "public fn g(@Int -> @Int)\n" + _HEAD
        + "{\n  let @Array<Int> = array_map([1, 2], fn(@Int -> @Int)"
        " effects(pure) { tally() / @Int.0 });\n  @Array<Int>.0[0]\n}\n"
        "public fn h(@Int -> @Int)\n" + _HEAD + "{\n  10 / @Int.0\n}\n")
    result = pipeline.compile(source).result
    assert result.exports == ["h"], "the fixture no longer drops `g`"
    assert "$anon_" not in result.wat, "the closure is still in the module"
    assert "(elem" not in result.wat and "(table" not in result.wat
    div = _by_emitter(result, "wasm/operators.py:_translate_binary")
    assert [c.function for c in div] == ["h"], div


@pytest.mark.usefixtures("skip_map_inserts")
def test_a_stubbed_closure_takes_its_checks_with_it() -> None:
    """When no closure survives but a surviving function, `k`, holds a
    `call_indirect`, every slot of the table is kept as a one-instruction
    `unreachable` stub.  The division the dropped `g`'s closure was compiled
    with is not in the stub, so it must not be listed; `h`'s is."""
    source = "type Mk = fn(Int -> Int) effects(pure);\n\n" + _SKIPPED_HELPER + (
        "public fn g(@Int -> @Int)\n" + _HEAD
        + "{\n  let @Mk = fn(@Int -> @Int) effects(pure)"
        " { tally() / @Int.0 };\n  apply_fn(@Mk.0, @Int.0)\n}\n"
        "public fn k(@Mk, @Int -> @Int)\n" + _HEAD
        + "{\n  apply_fn(@Mk.0, @Int.0)\n}\n"
        "public fn h(@Int -> @Int)\n" + _HEAD + "{\n  10 / @Int.0\n}\n")
    result = pipeline.compile(source).result
    assert result.exports == ["k", "h"], "the fixture no longer drops `g`"
    assert "(func $anon_0 unreachable)" in result.wat, (
        "the fixture no longer produces a stubbed closure")
    div = _by_emitter(result, "wasm/operators.py:_translate_binary")
    assert [c.function for c in div] == ["h"], div
