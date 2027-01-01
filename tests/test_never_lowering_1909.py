"""`Never` in every position code generation asks a representation for (#1909).

No value of type `Never` exists (spec §2.2), so an expression of that type
does not complete, and nothing of type `Never` is stored, passed or returned.
Code generation had one word for the type, the word it has for a type it
cannot compile, so a function declared `-> @Never`, a parameter, a `let`, a
closure and a generic's clone at `Never` each dropped the function that held
them, behind a green check and verify.

The class is every position a type can stand in where code generation asks
for its representation.  Three generated matrices span it:

- :data:`POSITIONS`, each a program in which an expression of type `Never` is
  evaluated, crossed with what makes the expression `Never`
  (:data:`SOURCES`) and with the context (a handler that answers, or the
  boundary of `main`);
- :data:`SLOTS`, each a value that exists and holds a slot of type `Never`,
  crossed with how the slot's type is spelled (:data:`SPELLINGS`);
- :data:`WIDENED`, each a function whose result is `Never` standing where one
  with a value is expected, which code generation refuses by name.

The expected output is computed here from the generator's own description,
never by the compiler: each source throws a payload of its own length, and
the answering handler gives 100 plus the length, so the printed number says
which source ran.
"""
from __future__ import annotations

import json
import re
from dataclasses import dataclass
from pathlib import Path

import pytest
import wasmtime

from tests import pipeline
from tests.node_helpers import needs_node, run_harness
from vera.codegen import execute
from vera.tester import _not_exported_reason

pytestmark = pytest.mark.matrix(decides=[
    "vera/types.py",
    "vera/codegen/api.py",
    "vera/command_errors.py",
    "vera/codegen/closures.py",
    "vera/codegen/compilability.py",
    "vera/codegen/contracts.py",
    "vera/codegen/core.py",
    "vera/codegen/functions.py",
    "vera/codegen/registration.py",
    "vera/wasm/calls_arrays.py",
    "vera/wasm/closures.py",
    "vera/wasm/context.py",
    "vera/wasm/data.py",
    "vera/wasm/helpers.py",
    "vera/wasm/inference.py",
    "vera/wasm/operators.py",
])

EXN = "<Exn<String>>"


def fn(name: str, signature: str, body: str, effects: str = "pure",
       *, forall: str = "", ensures: str = "true", vis: str = "private") -> str:
    """One function declaration."""
    return (f"{vis} {forall}fn {name}({signature})\n  requires(true)\n"
            f"  ensures({ensures})\n  effects({effects})\n{{\n  {body}\n}}\n\n")


# --- What makes an expression `Never` ---------------------------------------

@dataclass(frozen=True)
class Never:
    """An expression of type `Never`, its declarations and its payload."""

    expression: str
    payload: str
    declarations: str = ""

    @property
    def answer(self) -> int:
        """What the answering handler gives for this source's payload."""
        return 100 + len(self.payload)


SOURCES: dict[str, Never] = {
    "throw": Never('throw("abc")', "abc"),
    "call": Never("stop(())", "abcde", fn(
        "stop", "@Unit -> @Never", 'throw("abcde")', EXN)),
    "through": Never("through(2)", "abcdefg", fn(
        "inner", "@Int, @String -> @Never", "throw(@String.0)", EXN) + fn(
        "through", "@Int -> @Never", 'inner(@Int.0, "abcdefg")', EXN)),
    "generic": Never('same(throw("abcdefghijk"))', "abcdefghijk", fn(
        "same", "@T -> @T", "@T.0", forall="forall<T> ")),
}


# --- Where the expression stands --------------------------------------------

@dataclass(frozen=True)
class Position:
    """An expression of type `Int` that evaluates `{N}`, and what it needs
    declared.  *value* is the expression's value where `{N}` is not reached
    (``None`` where it is), and *sources* the sources that can be written
    there."""

    expression: str
    declarations: str = ""
    value: int | None = None
    sources: tuple[str, ...] = tuple(SOURCES)


ABSURD = fn("absurd", "@Never -> @Int", "7")
REFINED = "type N = { @Never | true };\n\n"
ALIAS = "type A = Never;\n\n"
DATA = "private data D { First(Int), Second(Int, Never, String) }\n\n"
NUMBERS = fn("numbers", "@Unit -> @Array<Int>", "[31, 32]")
NOTHING = fn("nothing", "@Unit -> @Array<Never>", "[]")

POSITIONS: dict[str, Position] = {
    # The result of the program's body, of a branch and of an arm.
    "body": Position("{N}"),
    "branch_taken": Position("if true then { {N} } else { 7 }"),
    "branch_not_taken": Position("if true then { 7 } else { {N} }", value=7),
    "every_branch": Position("if true then { {N} } else { {N} }"),
    "arm_taken": Position("match Some(3) { Some(_) -> {N}, None -> 7 }"),
    "arm_not_taken": Position(
        "match Some(3) { Some(@Int) -> @Int.0 + 8, None -> {N} }", value=11),
    "scrutinee": Position("match {N} { _ -> 7 }"),
    # An operand, a condition and an argument.
    "equality_right": Position("if 1 == {N} then { 7 } else { 8 }"),
    "and_right_reached": Position("if true && {N} then { 7 } else { 8 }"),
    "and_right_not_reached": Position(
        "if false && {N} then { 7 } else { 8 }", value=8),
    "condition": Position("if {N} then { 7 } else { 8 }"),
    "argument": Position("add(9, {N})", fn(
        "add", "@Int, @Int -> @Int", "@Int.0 + @Int.1")),
    "string_argument": Position("nat_to_int(string_length({N}))"),
    # An interpolated expression holds no string literal (spec §4).
    "interpolation": Position('nat_to_int(string_length("a\\({N})b"))',
                              sources=("call", "through")),
    "show": Position("nat_to_int(string_length(show({N})))"),
    "index": Position("numbers(())[{N}]", NUMBERS),
    # A parameter.
    "parameter": Position("absurd({N})", ABSURD),
    "parameter_read": Position("absurd({N})", fn(
        "absurd", "@Never -> @Int", "@Never.0")),
    "parameter_between": Position('between(9, {N}, "s")', fn(
        "between", "@Int, @Never, @String -> @Int",
        "@Int.0 + nat_to_int(string_length(@String.0))")),
    "parameter_refined": Position("absurd({N})", REFINED + fn(
        "absurd", "@N -> @Int", "@N.0")),
    "parameter_alias": Position("absurd({N})", ALIAS + fn(
        "absurd", "@A -> @Int", "@A.0")),
    # A `let` and a statement.
    "let": Position("let @Never = {N};\n 7"),
    "let_read": Position("let @Never = {N};\n absurd(@Never.0)", ABSURD),
    "let_result": Position("let @Never = {N};\n @Never.0"),
    "let_refined": Position("let @N = {N};\n 7", REFINED),
    "let_alias": Position("let @A = {N};\n 7", ALIAS),
    "let_wider": Position("let @Int = {N};\n @Int.0"),
    "let_wider_pair": Position(
        "let @String = {N};\n nat_to_int(string_length(@String.0))"),
    "let_captured": Position(
        "let @Never = {N};\n"
        " apply_fn(fn(@Int -> @Int) effects(pure) { absurd(@Never.0) }, 9)",
        ABSURD),
    "let_destructured": Position(
        "let Tuple<@Int, @Never, @Int> = Tuple(9, {N}, 8);\n @Int.0"),
    "statement": Position("{N};\n 7"),
    # A declared result.
    "result": Position("w(())", fn("w", "@Unit -> @Never", "{N}", EXN)),
    "result_refined": Position(
        "w(())", REFINED + fn("w", "@Unit -> @N", "{N}", EXN)),
    "result_alias": Position(
        "w(())", ALIAS + fn("w", "@Unit -> @A", "{N}", EXN)),
    "result_ensures": Position("w(())", fn(
        "w", "@Unit -> @Never", "{N}", EXN, ensures="false"),
        sources=("throw",)),
    "result_wider": Position("w(())", fn("w", "@Unit -> @Int", "{N}", EXN)),
    "result_after_allocating": Position("w([1, 2])", fn(
        "w", "@Array<Int> -> @Never",
        'let @String = string_concat("a", show(@Array<Int>.0));\n  {N}',
        EXN)),
    # A type argument of a generic function.
    "generic": Position("idg({N})", fn(
        "idg", "@T -> @T", "@T.0", forall="forall<T> ")),
    "generic_unread": Position("konst(9, {N})", fn(
        "konst", "@A, @B -> @A", "@A.0", forall="forall<A, B> ")),
    "generic_let": Position("idg({N})", fn(
        "idg", "@T -> @T", "let @T = @T.0;\n  @T.0", forall="forall<T> ")),
    "generic_closure": Position("idg({N})", fn(
        "idg", "@T -> @T",
        "apply_fn(fn(@T -> @T) effects(pure) { @T.0 }, @T.0)",
        forall="forall<T> ")),
    "generic_capture": Position("idg({N})", fn(
        "idg", "@T -> @T",
        "apply_fn(fn(@Int -> @T) effects(pure) { @T.0 }, 1)",
        forall="forall<T> ")),
    "generic_array": Position("nat_to_int(array_length(one({N})))", fn(
        "one", "@T -> @Array<T>", "[@T.0]", forall="forall<T> ")),
    "generic_field": Position(
        "match mk(mk({N})) { Some(_) -> 7, None -> 8 }", fn(
            "mk", "@T -> @Option<T>", "Some(@T.0)", forall="forall<T> ")),
    "generic_prelude": Position("option_unwrap_or(None, {N})"),
    # A field of a data type.
    "field": Position("match Some({N}) { Some(_) -> 7, None -> 8 }"),
    "field_bound": Position(
        "match Some({N}) { Some(@Never) -> @Never.0, None -> 8 }"),
    "field_declared": Position(
        'match Second(9, {N}, "s") {'
        " First(@Int) -> @Int.0, Second(@Int, @Never, @String) -> @Int.0 }",
        DATA),
    # An element of an array.
    "array_literal": Position("nat_to_int(array_length([{N}]))"),
    "array_literal_twice": Position("nat_to_int(array_length([{N}, {N}]))"),
    "array_literal_beside": Position("nat_to_int(array_length([1, {N}]))"),
    "array_append": Position(
        "nat_to_int(array_length(array_append(nothing(()), {N})))", NOTHING),
    "array_append_beside": Position(
        "nat_to_int(array_length(array_append(numbers(()), {N})))", NUMBERS),
    # A function value's parameter and result.
    "closure_result": Position(
        f"apply_fn(fn(@Int -> @Never) effects({EXN}) {{ {{N}} }}, 9)"),
    "closure_result_named": Position(
        f"let @F = fn(@Int -> @Never) effects({EXN}) {{ {{N}} }};\n"
        " apply_fn(@F.0, 9)",
        f"type F = fn(Int -> Never) effects({EXN});\n\n"),
    "closure_result_passed": Position(
        f"ap(fn(@Int -> @Never) effects({EXN}) {{ {{N}} }})",
        f"type F = fn(Int -> Never) effects({EXN});\n\n"
        + fn("ap", "@F -> @Int", "apply_fn(@F.0, 9)", EXN)),
    "closure_result_not_applied": Position(
        f"let @F = fn(@Int -> @Never) effects({EXN}) {{ {{N}} }};\n 7",
        f"type F = fn(Int -> Never) effects({EXN});\n\n", value=7),
    "closure_parameter": Position(
        "apply_fn(fn(@Never -> @Int) effects(pure) { 7 }, {N})"),
    "closure_parameter_between": Position(
        "apply_fn(fn(@Int, @Never, @String -> @Int) effects(pure)"
        ' { @Int.0 }, 9, {N}, "s")'),
    "closure_parameter_wider": Position(
        "ap(fn(@Int -> @Int) effects(pure) { @Int.0 })",
        "type G = fn(Never -> Int) effects(pure);\n\n"
        + fn("ap", "@G -> @Int", "apply_fn(@G.0, {N})", EXN)),
    # A handler's clause and its body.
    "handler_clause": Position(
        "handle[Exn<Int>] { throw(@Int) -> {N} } in { throw(3) }"),
    "handler_clause_not_run": Position(
        "handle[Exn<Int>] { throw(@Int) -> {N} } in { 13 }", value=13),
    "handled_body": Position(
        "handle[State<Int>](@Int = 5) {"
        " get(@Unit) -> { resume(@Int.0) }"
        " } in { {N} }"),
    "state_written": Position(
        "handle[State<Int>](@Int = 5) {"
        " get(@Unit) -> { resume(@Int.0) },"
        " put(@Int) -> { resume(()) } with @Int = @Int.0"
        " } in { put({N});\n get(()) }"),
}


def program(position: Position, source: Never, context: str) -> str:
    declarations = position.declarations.replace("{N}", source.expression)
    expression = position.expression.replace("{N}", source.expression)
    head = declarations + source.declarations
    if context == "handled":
        return head + fn("main", "@Unit -> @Unit", (
            "IO.print(show(handle[Exn<String>] {\n"
            "    throw(@String) -> 100 + nat_to_int(string_length(@String.0))\n"
            f"  }} in {{\n    {expression}\n  }}))"), "<IO>", vis="public")
    # The position stands in a function of its own, so that `main` prints
    # its value and nothing else decides the value's type.
    return head + fn("at", "@Unit -> @Int", expression, EXN) + fn(
        "main", "@Unit -> @Unit",
        'IO.print("before ");\n  IO.print(show(at(())))',
        "<IO, Exn<String>>", vis="public")


CELLS = [
    pytest.param(position, source, context, id=f"{position}-{source}-{context}")
    for position in POSITIONS for source in POSITIONS[position].sources
    for context in ("handled", "boundary")
]


def assert_verifies(source: str) -> None:
    """`vera check` is clean, and `vera verify`, which compiles the program
    and joins its claims with the module's checks, drops no function."""
    checked = pipeline.check(source)
    assert checked.ok, (
        [(d.error_code, d.description) for d in checked.errors], source)
    verified = pipeline.verify(source, reconcile=True)
    codes = {d.error_code for d in verified.diagnostics if d.error_code}
    assert verified.ok and not {
        c for c in codes if re.fullmatch(r"E6\d\d|E541|W004", c)}, (
        [(d.error_code, d.description) for d in verified.diagnostics], source)


def compiled(source: str) -> pipeline.Compiled:
    """*source* compiled to a module the engine accepts, nothing dropped."""
    made = pipeline.compile(source)
    dropped = [d for d in made.diagnostics
               if d.error_code in ("E600", "E601", "E602", "E620")]
    assert made.ok and not dropped, (
        [(d.error_code, d.description) for d in made.diagnostics], source)
    config = wasmtime.Config()
    config.wasm_exceptions = True
    wasmtime.Module.validate(wasmtime.Engine(config), made.result.wasm_bytes)
    return made


@pytest.mark.parametrize(("position", "source", "context"), CELLS)
def test_every_position(position: str, source: str, context: str) -> None:
    where, what = POSITIONS[position], SOURCES[source]
    text = program(where, what, context)
    if (position, source) in REFUSED_AT_CHECK:
        codes = {d.error_code for d in pipeline.check(text).errors}
        assert codes == {REFUSED_AT_CHECK[position, source]}, (codes, text)
        return
    if (position, source) not in VERIFIER_RAISES:
        assert_verifies(text)
    ran = pipeline.run(compiled(text))
    if where.value is not None:
        assert ran.ok, (ran.trap, text)
        prefix = "" if context == "handled" else "before "
        assert ran.stdout == f"{prefix}{where.value}", text
    elif context == "handled":
        assert ran.ok, (ran.trap, text)
        assert ran.stdout == str(what.answer), text
    else:
        assert ran.trap is not None, text
        assert ran.trap.kind == "uncaught_exception", (ran.trap, text)
        assert what.payload in str(ran.trap), (ran.trap, text)
        assert ran.stdout == "before ", text


#: A `throw` written in the body of an anonymous function has no lowering and
#: is refused at check (E340), so a closure's body stops by calling a function.
REFUSED_AT_CHECK: dict[tuple[str, str], str] = {
    (position, source): "E340"
    for position in POSITIONS if position.startswith("closure_result")
    for source in ("throw", "generic")
}

#: The verifier raises on a call of a `-> @Never` function where a `Bool`
#: stands (`test_verify_a_never_call_as_a_condition`), so these cells are
#: compiled and run and not verified.
VERIFIER_RAISES = frozenset(
    (position, source)
    for position in ("condition", "and_right_reached", "and_right_not_reached")
    for source in ("call", "through"))


@pytest.mark.xfail(strict=True, raises=Exception, reason=(
    "the verifier translates a call of a function declared to return Never "
    "at the sort of an Int, and Z3 refuses it as a condition"))
def test_verify_a_never_call_as_a_condition() -> None:
    assert_verifies(program(
        POSITIONS["condition"], SOURCES["call"], "handled"))


# --- A slot of type `Never` in a value that exists ---------------------------

#: How a slot's type is spelled, and what the spelling needs declared.
SPELLINGS: dict[str, tuple[str, str]] = {
    "Never": ("Never", ""),
    "refined": ("N", REFINED),
    "alias": ("A", ALIAS),
    "future": ("Future<Never>", ""),
}

#: A value holding a slot of type `{T}` that nothing is stored in, and the
#: number the program prints.
SLOTS: dict[str, tuple[str, str, int]] = {
    "result_ok": (
        fn("r", "@Unit -> @Result<Int, {T}>", "Ok(12)"),
        "match r(()) { Ok(@Int) -> @Int.0, Err(@{T}) -> 3 }", 12),
    "result_ok_wildcard": (
        fn("r", "@Unit -> @Result<Int, {T}>", "Ok(12)"),
        "match r(()) { Err(_) -> 3, Ok(@Int) -> @Int.0 }", 12),
    "result_err": (
        fn("r", "@Unit -> @Result<{T}, String>", 'Err("four")'),
        "match r(()) { Ok(@{T}) -> 3,"
        " Err(@String) -> nat_to_int(string_length(@String.0)) }", 4),
    "option_none": (
        fn("r", "@Unit -> @Option<{T}>", "None"),
        "match r(()) { Some(@{T}) -> 3, None -> 12 }", 12),
    "nested": (
        fn("r", "@Unit -> @Option<Result<Int, {T}>>", "Some(Ok(12))"),
        "match r(()) { Some(Err(@{T})) -> 3, Some(Ok(@Int)) -> @Int.0,"
        " None -> 4 }", 12),
    "declared_before": (
        "private data D { First(Int), Second(Int, {T}, String) }\n\n"
        + fn("r", "@Unit -> @D", "First(12)"),
        "match r(()) { First(@Int) -> @Int.0,"
        " Second(@Int, @{T}, @String) -> @Int.0 }", 12),
    "declared_wildcard": (
        "private data D { First(Int), Second(Int, {T}, String) }\n\n"
        + fn("r", "@Unit -> @D", "First(12)"),
        "match r(()) { First(@Int) -> @Int.0,"
        " Second(_, _, @String) -> 3 }", 12),
    "widened_option": (
        fn("r", "@Unit -> @Option<{T}>", "None") + fn(
            "w", "@Option<{W}> -> @Int",
            "match @Option<{W}>.0 { Some(_) -> 3, None -> 12 }"),
        "w(r(()))", 12),
    "generic_clone": (
        fn("r", "@Unit -> @Result<Int, {T}>", "Ok(12)"),
        "result_unwrap_or(r(()), 3)", 12),
    "generic_two": (
        fn("r", "@Unit -> @Result<Int, {T}>", "Ok(12)") + fn(
            "left", "@Result<A, B> -> @Option<A>",
            "match @Result<A, B>.0 { Ok(@A) -> Some(@A.0),"
            " Err(@B) -> None }", forall="forall<A, B> "),
        "match left(r(())) { Some(@Int) -> @Int.0, None -> 4 }", 12),
    "option_map": (
        fn("r", "@Unit -> @Option<{T}>", "None"),
        "match option_map(r(()), fn(@{T} -> @Int) effects(pure) { 3 })"
        " { Some(@Int) -> 1, None -> 12 }", 12),
    "map_value": (
        fn("r", "@Unit -> @Map<String, {T}>", "map_new()"),
        'match map_get(r(()), "a") { Some(@{T}) -> 1, None -> 12 }', 12),
    "function_parameter": (
        "type F = fn({T} -> Int) effects(pure);\n\n",
        "let @F = fn(@{T} -> @Int) effects(pure) { 3 };\n 12", 12),
}

#: Every built-in over an array that reads the element type, at an array of
#: no elements.
ARRAYS: dict[str, tuple[str, int]] = {
    "length": ("array_length({E})", 0),
    "append_nothing": ("array_length(array_concat({E}, {E}))", 0),
    "reverse": ("array_length(array_reverse({E}))", 0),
    "slice": ("array_length(array_slice({E}, 0, 0))", 0),
    "flatten": ("array_length(array_flatten([{E}, {E}]))", 0),
    "map": ("array_length(array_map({E},"
            " fn(@{T} -> @Int) effects(pure) { 3 }))", 0),
    "map_pair": ("array_length(array_map({E},"
                 ' fn(@{T} -> @String) effects(pure) { "s" }))', 0),
    "mapi": ("array_length(array_mapi({E},"
             " fn(@{T}, @Nat -> @Int) effects(pure) { 3 }))", 0),
    "filter": ("array_length(array_filter({E},"
               " fn(@{T} -> @Bool) effects(pure) { true }))", 0),
    "sort_by": ("array_length(array_sort_by({E},"
                " fn(@{T}, @{T} -> @Ordering) effects(pure) { Less }))", 0),
    "fold": ("array_fold({E}, 5,"
             " fn(@Int, @{T} -> @Int) effects(pure) { 3 })", 5),
    "any": ("if array_any({E}, fn(@{T} -> @Bool) effects(pure) { true })"
            " then { 3 } else { 6 }", 6),
    "all": ("if array_all({E}, fn(@{T} -> @Bool) effects(pure) { false })"
            " then { 6 } else { 3 }", 6),
    "find": ("match array_find({E},"
             " fn(@{T} -> @Bool) effects(pure) { true })"
             " { Some(@{T}) -> 3, None -> 6 }", 6),
}

for _name, (_expression, _value) in ARRAYS.items():
    # `+ 40` on the counts: 0 is also what a dropped store would leave.
    _whole = (f"nat_to_int({_expression}) + 40" if _value == 0
              else _expression)
    SLOTS[f"array_{_name}"] = (
        fn("nothing", "@Unit -> @Array<{T}>", "[]"),
        _whole.replace("{E}", "nothing(())"), _value or 40)


#: The slots a pattern's binder of the slot's own type reads.
BOUND_BY_A_PATTERN = frozenset({
    "result_ok", "result_err", "option_none", "nested", "declared_before",
    "map_value", "array_find"})


def slot_program(slot: str, spelling: str) -> str:
    declarations, expression, _ = SLOTS[slot]
    written, needed = SPELLINGS[spelling]
    wider = "Future<Int>" if spelling == "future" else "Int"
    text = needed + declarations + fn(
        "main", "@Unit -> @Unit", f"let @Int = {{\n    {expression}\n  }};\n"
        "  IO.print(show(@Int.0))", "<IO>", vis="public")
    return text.replace("{T}", written).replace("{W}", wider)


@pytest.mark.parametrize("slot", SLOTS)
@pytest.mark.parametrize("spelling", SPELLINGS)
def test_every_slot(slot: str, spelling: str) -> None:
    text = slot_program(slot, spelling)
    if spelling == "refined" and slot in BOUND_BY_A_PATTERN:
        # The obligation table holds the binder's refinement checked at run
        # time, and there is no value to check: refused, with no false claim.
        assert pipeline.check(text).ok, text
        verified = pipeline.verify(text, reconcile=True)
        assert "E541" not in {d.error_code for d in verified.diagnostics}
        made = pipeline.compile(text)
        (skip,) = [d for d in made.diagnostics if d.error_code == "E602"]
        assert "a refinement of Never bound by a pattern" in skip.description
        return
    assert_verifies(text)
    ran = pipeline.run(compiled(text))
    assert ran.ok, (ran.trap, text)
    assert ran.stdout == str(SLOTS[slot][2]), text


# --- The reported instance and each position the issue names ----------------

def handled(expression: str, before: str = "", clause: str = "41") -> str:
    """*expression* under a handler that answers *clause*, as an `Int`
    `main` returns."""
    return before + fn("stop", "@Unit -> @Never", 'throw("stop")', EXN) + fn(
        "main", "@Unit -> @Int",
        f"handle[Exn<String>] {{\n    throw(@String) -> {clause}\n  }}"
        f" in {{\n    {expression}\n  }}", vis="public")


IDG = fn("idg", "@T -> @T", "@T.0", forall="forall<T> ")


def test_repro_1909_a_function_declared_never_is_compiled(
    tmp_path: Path,
) -> None:
    """The issue's program, by `vera run`: the branch that does not stop."""
    source = handled("if true then { 7 } else { stop(()) }", clause="0")
    assert_verifies(source)
    path = tmp_path / "m.vera"
    path.write_text(source, encoding="utf-8")
    result = pipeline.cli("run", str(path))
    assert (result.returncode, result.stdout.strip()) == (0, "7"), result


def test_repro_1909_the_function_that_does_not_return_is_called() -> None:
    source = handled("if false then { 7 } else { stop(()) }")
    assert_verifies(source)
    assert pipeline.run(compiled(source)).value == 41


def test_repro_1909_a_generic_at_never() -> None:
    source = handled('idg(throw("x"))', IDG)
    assert_verifies(source)
    assert pipeline.run(compiled(source)).value == 41


def test_repro_1909_an_array_literal_of_throws() -> None:
    source = handled('nat_to_int(array_length([throw("x")]))')
    assert_verifies(source)
    assert pipeline.run(compiled(source)).value == 41


def test_repro_1909_a_let_at_never() -> None:
    source = handled('let @Never = throw("x");\n    7')
    assert_verifies(source)
    assert pipeline.run(compiled(source)).value == 41


def test_repro_1909_a_let_at_a_refinement_of_never() -> None:
    source = handled('let @N = throw("x");\n    7', REFINED)
    assert_verifies(source)
    assert pipeline.run(compiled(source)).value == 41


# --- A function whose result is `Never`, where one with a value is expected --

#: Each flow's program, with `{F}` an anonymous function of the type
#: `fn(Int -> Never)` and `{R}` the wider function's result.
WIDENED: dict[str, tuple[str, str]] = {
    "let": ("let @F = {F};\n  use(@F.0)", ""),
    "argument": ("use({F})", ""),
    "named_return": ("use(make(()))", fn("make", "@Unit -> @F", "{F}")),
    "field": ("match Box({F}) { Box(@F) -> use(@F.0) }",
              "private data Box { Box(F) }\n\n"),
    "generic_field": ("match make(()) { Some(@F) -> use(@F.0), None -> 6 }",
                      fn("make", "@Unit -> @Option<F>", "Some({F})")),
    "branch": ("use(if true then { {F} } else { {G} })", ""),
    "branch_joined": ("let @F = if true then { {F} } else { {G} };\n"
                      "  use(@F.0)", ""),
    "arm": ("use(match Some(1) { Some(_) -> {F}, None -> {G} })", ""),
    "element": ("use(fs(())[0])", fn("fs", "@Unit -> @Array<F>", "[{F}]")),
    "closure_result": ("use(apply_fn(maker(()), 1))",
                       "type M = fn(Int -> F) effects(pure);\n\n" + fn(
                           "maker", "@Unit -> @M",
                           "fn(@Int -> @F) effects(pure) { {F} }")),
    "generic_call": ("use(idg({F}))", "{IDG}"),
    "through_a_name": ("let @S = {F};\n  use(@S.0)", ""),
    "nested": ("match make(()) { Ok(@Option<F>) -> match @Option<F>.0 { "
               "Some(@F) -> use(@F.0), None -> 6 }, Err(@Int) -> 5 }",
               "{HELD}" + fn("make", "@Unit -> @Result<Option<F>, Int>",
                             "held(())")),
}

RESULTS = {
    "word": ("Int", "@Int.0", "@F.0", "apply_fn(@F.0, 3)"),
    "pair": ("String", '"wide"', "@F.0",
             "nat_to_int(string_length(apply_fn(@F.0, 3)))"),
}


def widened_program(flow: str, result: str) -> str:
    """The program that calls a `fn(Int -> Never)` at its wider type."""
    name, value, _, use = RESULTS[result]
    body, declarations = WIDENED[flow]
    text = (f"type F = fn(Int -> {name}) effects(pure);\n\n"
            "type S = fn(Int -> Never) effects(pure);\n\n"
            + NOTHING + declarations + fn("use", "@F -> @Int", use)
            + fn("main", "@Unit -> @Int", body, vis="public"))
    return (text.replace("{IDG}", IDG)
            .replace("{HELD}", fn(
                "held", "@Unit -> @Result<Option<S>, Int>", "Ok(Some({F}))"))
            .replace("{F}", "fn(@Int -> @Never) effects(pure) "
                            "{ nothing(())[@Int.0] }")
            .replace("{G}", f"fn(@Int -> @{name}) effects(pure) {{ {value} }}"))


@pytest.mark.parametrize("flow", WIDENED)
@pytest.mark.parametrize("result", RESULTS)
def test_a_never_result_is_refused_where_a_value_is_called_for(
    flow: str, result: str,
) -> None:
    """The closure declares no result and the wider call names one, so the
    module would trap at the call (`indirect call type mismatch`): the
    checker refuses the flow (spec §2.8 rule 5; every flow and result is
    tests/test_never_result_fit_1909.py's)."""
    text = widened_program(flow, result)
    codes = {d.error_code for d in pipeline.check(text).errors}
    assert codes == {"E193"}, (codes, text)


def test_a_function_that_takes_an_int_stands_where_never_is_taken() -> None:
    """The parameter's side is the safe one: `fn(Int -> Int)` where
    `fn(Never -> Int)` is expected is called with an argument that does not
    complete."""
    source = handled(
        "use(fn(@Int -> @Int) effects(pure) { @Int.0 })",
        "type F = fn(Never -> Int) effects(pure);\n\n" + fn(
            "use", "@F -> @Int", 'apply_fn(@F.0, throw("x"))', EXN))
    assert_verifies(source)
    assert pipeline.run(compiled(source)).value == 41


# --- Built-ins whose callback's result is `Never` ---------------------------

NEVER_CALLBACKS = {
    "array_map": ("array_map({A}, fn(@Int -> @Never) effects(pure) "
                  "{ nothing(())[@Int.0] })", "array_length(@Array<Never>.0)"),
    "array_mapi": ("array_mapi({A}, fn(@Int, @Nat -> @Never) effects(pure) "
                   "{ nothing(())[@Nat.0] })",
                   "array_length(@Array<Never>.0)"),
    "array_map_pair": (
        "array_map({S}, fn(@String -> @Never) effects(pure) "
        "{ nothing(())[string_length(@String.0)] })",
        "array_length(@Array<Never>.0)"),
}


@pytest.mark.parametrize("name", NEVER_CALLBACKS)
@pytest.mark.parametrize("filled", [False, True])
def test_a_callback_whose_result_is_never(name: str, filled: bool) -> None:
    """Over no element the callback is not called and the result is empty;
    over one, the call does not complete (here, an index past the end)."""
    call, length = NEVER_CALLBACKS[name]
    call = (call.replace("{A}", "numbers(())" if filled else "none(())")
            .replace("{S}", "words(())" if filled else "no_words(())"))
    source = (NUMBERS + NOTHING
              + fn("none", "@Unit -> @Array<Int>", "[]")
              + fn("words", "@Unit -> @Array<String>", '["ab", "c"]')
              + fn("no_words", "@Unit -> @Array<String>", "[]")
              + fn("main", "@Unit -> @Int", f"let @Array<Never> = {call};\n"
                   f"  9 + nat_to_int({length})", vis="public"))
    assert_verifies(source)
    ran = pipeline.run(compiled(source))
    if filled:
        assert ran.trap is not None, source
        assert ran.trap.kind == "index_out_of_bounds", ran.trap
    else:
        assert ran.value == 9, (ran.trap, source)


#: An element of each representation: the element as written, the callback's
#: reading of it as an `Int`, and that `Int`.
ELEMENTS = {
    "Int": ("31", "@Int.0", 31),
    "Nat": ("nat_of(32)", "@Nat.0", 32),
    "Byte": ("33", "byte_to_int(@Byte.0)", 33),
    "Bool": ("true", "if @Bool.0 then { 34 } else { 35 }", 34),
    "Float64": ("36.5", "float_to_int(@Float64.0)", 36),
    "String": ('"abcd"', "string_length(@String.0)", 4),
    "Option<Int>": ("Some(37)", "match @Option<Int>.0 { Some(@Int) -> "
                    "@Int.0, None -> 38 }", 37),
}


@pytest.mark.parametrize("element", ELEMENTS)
@pytest.mark.parametrize("builtin", ["array_map", "array_mapi"])
def test_a_never_callback_is_given_the_first_element(
    element: str, builtin: str,
) -> None:
    """The callback is called on the first element, read at its width: its
    `assert` fails where the element is the one written, and it traps on the
    index where it is another."""
    value, read, expected = ELEMENTS[element]
    index = ""
    if builtin == "array_mapi":
        index = ", @Nat"
        read = read.replace("@Nat.0", "@Nat.1")
    source = (NOTHING + fn("nat_of", "@Nat -> @Nat", "@Nat.0")
              + fn("elements", f"@Unit -> @Array<{element}>", f"[{value}]")
              + fn("main", "@Unit -> @Int",
                   f"let @Array<Never> = {builtin}(elements(()), "
                   f"fn(@{element}{index} -> @Never) effects(pure) {{\n"
                   f"    let @Int = {read};\n"
                   f"    assert(@Int.0 != {expected});\n"
                   "    nothing(())[@Int.0]\n  });\n  9", vis="public"))
    checked = pipeline.check(source)
    assert checked.ok, [(d.error_code, d.description) for d in checked.errors]
    ran = pipeline.run(compiled(source))
    assert ran.trap is not None, source
    assert ran.trap.kind == "assertion_failed", (ran.trap, source)


# --- The module says nothing of the type ------------------------------------

def function_wat(source: str, name: str) -> str:
    """The text of the function *name* in *source*'s module."""
    wat = compiled(source).result.wat
    (found,) = re.findall(
        rf"^  \(func \$:{name}[ \n].*?^  \)", wat, re.S | re.M)
    return str(found)


def test_a_never_result_is_not_declared() -> None:
    header = function_wat(handled("stop(())"), "stop").splitlines()[0]
    assert "(result" not in header, header


def test_a_never_parameter_is_not_declared() -> None:
    source = ABSURD.replace("@Never ->", "@Int, @Never, @Bool ->") + fn(
        "main", "@Unit -> @Int", "7", vis="public")
    header = function_wat(source, "absurd").splitlines()[0]
    assert re.findall(r"\(param \$p\d+ (\w+)\)", header) == [
        "i64", "i32"], header


def test_a_never_let_has_no_local() -> None:
    source = fn("f", "@Unit -> @Never",
                'let @Never = throw("x");\n  @Never.0', EXN) + fn(
        "main", "@Unit -> @Int", "7", vis="public")
    without = fn("f", "@Unit -> @Never", 'throw("x")', EXN) + fn(
        "main", "@Unit -> @Int", "7", vis="public")
    assert (function_wat(source, "f").count("(local")
            == function_wat(without, "f").count("(local"))


@pytest.mark.parametrize("built", [
    '[throw("x"), throw("y")]', 'array_append([], throw("x"))'])
def test_no_array_of_never_is_allocated(built: str) -> None:
    source = fn("f", "@Unit -> @Array<Never>", built, EXN) + fn(
        "main", "@Unit -> @Int", "7", vis="public")
    assert "call $alloc" not in function_wat(source, "f")


def test_a_never_field_takes_no_bytes() -> None:
    """`Second(Int, Never, String)` lays its `String` where
    `Second(Int, String)` does."""
    def layout(fields: str) -> tuple[int, list[tuple[int, str]]]:
        made = compiled(f"private data D {{ Only({fields}) }}\n\n" + fn(
            "main", "@Unit -> @Int", "7", vis="public"))
        assert made.generator is not None
        only = made.generator._adt_layouts["D"]["D$Only"]
        return only.total_size, list(only.field_offsets)
    size, fields = layout("Int, Never, String")
    plain_size, plain = layout("Int, String")
    assert size == plain_size
    assert [fields[0], fields[2]] == plain


def test_the_instruction_follows_a_never_call_and_no_other() -> None:
    source = handled("7", fn("plain", "@Unit -> @Int", "helper(()) + 1")
                     + fn("helper", "@Unit -> @Int", "6")
                     + fn("ends", "@Unit -> @Int", "stop(())", EXN))
    ends = [line.strip() for line in function_wat(source, "ends").splitlines()]
    at = ends.index("call $:stop")
    assert ends[at + 1] == "unreachable", ends
    plain = [line.strip() for line
             in function_wat(source, "plain").splitlines()]
    assert plain[plain.index("call $:helper") + 1] != "unreachable", plain


def test_a_self_tail_call_of_a_never_function_is_a_tail_call() -> None:
    """`return_call` ends control itself, so nothing is written after it."""
    source = handled(
        "count(300000)", fn(
            "count", "@Int -> @Never",
            'if @Int.0 == 0 then { throw("end") } else { count(@Int.0 - 1) }',
            EXN).replace("  effects", "  decreases(@Int.0)\n  effects")
        .replace("requires(true)", "requires(@Int.0 >= 0)"))
    lines = [line.strip() for line in
             function_wat(source, "count").splitlines()]
    at = lines.index("return_call $:count")
    assert lines[at + 1] != "unreachable", lines
    assert pipeline.run(compiled(source)).value == 41


# --- Where the language or the host already refuses the type ----------------

def main_of(body: str, before: str = "", effects: str = "pure") -> str:
    """*body* as `main`'s, beside a function that stops."""
    return before + fn("stop", "@Unit -> @Never", 'throw("stop")', EXN) + fn(
        "main", "@Unit -> @Int", body, effects, vis="public")


@pytest.mark.parametrize(("source", "code"), [
    pytest.param(main_of(
        "handle[State<Never>](@Never = throw(\"x\")) {\n"
        "    get(@Unit) -> { resume(@Never.0) }\n  } in { 7 }",
        effects=EXN), "E340", id="state_cell"),
    pytest.param(main_of(
        "handle[Exn<Never>] {\n    throw(@Never) -> 7\n  } in { 8 }"),
        "E340", id="exception_payload"),
    pytest.param(main_of("1 + stop(())", effects=EXN), "E140",
                 id="arithmetic"),
    pytest.param(main_of("-stop(())", effects=EXN), "E147", id="negation"),
])
def test_refused_at_check(source: str, code: str) -> None:
    """Positions a type `Never` reaches code generation from in no program."""
    checked = pipeline.check(source)
    assert code in {d.error_code for d in checked.errors}, (
        [(d.error_code, d.description) for d in checked.diagnostics], source)


NEVER_MAIN = fn("main", "@Never -> @Unit", "()", vis="public")

#: A public function that takes a `Never`, in each spelling, and the text of
#: the parameter's type.
NO_ARGUMENT = {
    "plain": ("", "Never"), "alias": (ALIAS, "A"), "refined": (REFINED, "N"),
    "future": ("", "Future<Never>"),
}


@pytest.mark.parametrize("spelling", NO_ARGUMENT)
def test_no_host_can_call_a_function_that_takes_never(
    spelling: str, tmp_path: Path,
) -> None:
    """No argument exists to give, and the signature declares no parameter
    for one, so a host's call would enter the body.  The module does not
    export the function, which is what every host reads (spec §12.3.3)."""
    declared, written = NO_ARGUMENT[spelling]
    source = declared + fn("absurd", f"@{written}, @Int -> @Int",
                           "@Int.0 + 200", vis="public")
    made = pipeline.compile(source)
    assert made.ok and made.result.exports == [], source
    said = f"[E909] Function 'absurd' takes a parameter of type `{written}`"
    with pytest.raises(RuntimeError, match=re.escape("[E909]")):
        execute(made.result, "absurd", [5])
    path = tmp_path / "m.vera"
    path.write_text(source, encoding="utf-8")
    for given in ([], ["--", "5"]):
        result = pipeline.cli("run", str(path), "--fn", "absurd", *given)
        assert result.returncode != 0, result
        assert "[E909]" in result.stderr, result
        assert said.split("] ")[1] in result.stderr, result


@pytest.mark.parametrize("flags", [
    ("--target", "wasi-p2"), ("--target", "browser")])
def test_a_target_whose_main_takes_never_is_refused(
    flags: tuple[str, str], tmp_path: Path,
) -> None:
    """The adapter read the text `(param` of main's line, which a `Never`
    leaves out, and entered the body."""
    path, out = tmp_path / "m.vera", tmp_path / "out"
    path.write_text(NEVER_MAIN, encoding="utf-8")
    built = pipeline.cli("compile", *flags, str(path), "-o", str(out))
    assert (built.returncode, out.exists()) == (1, False), built
    assert built.stderr.startswith("[E909] Error at "), built


@needs_node
def test_the_browser_runtime_cannot_call_it(tmp_path: Path) -> None:
    """It gave 205 for `absurd` called with 5."""
    source = fn("absurd", "@Never, @Int -> @Int", "@Int.0 + 200",
                vis="public")
    wasm = tmp_path / "m.wasm"
    wasm.write_bytes(pipeline.compile(source).result.wasm_bytes)
    given = tmp_path / "args.json"
    given.write_text("[5]", encoding="utf-8")
    done = run_harness(wasm, "--fn", "absurd", "--fn-args-file", str(given))
    report = json.loads(done.stdout)
    assert str(report["error"]).startswith("[E909] Function 'absurd'"), report


def _refusal(source: str, name: str) -> str | None:
    made = pipeline.compile(source).result
    assert name not in made.exports, source
    refusal = made.dropped_fns[name]
    return refusal.error_code if refusal is not None else None


def test_every_parameter_is_asked_for_a_never() -> None:
    source = fn("absurd", "@Int, @Never -> @Int", "@Int.0 + 200",
                vis="public")
    assert _refusal(source, "absurd") == "E909"


def test_a_never_is_the_reason_before_a_state_cell_is() -> None:
    """No handler makes the function one a host can call, so the reason
    given is the parameter's."""
    source = fn("absurd", "@Never -> @Int", "get(())", "<State<Int>>",
                vis="public")
    assert _refusal(source, "absurd") == "E909"
    handled_alone = source.replace("@Never", "@Unit")
    assert _refusal(handled_alone, "absurd") == "E914"


@pytest.mark.parametrize(("signature", "effects", "said"), [
    ("@Never -> @Int", "pure", "takes a parameter of type Never, which has "
     "no value — see the [E909] warning"),
    ("@Unit -> @Int", "<State<Int>>", "leaves State<T> unhandled, so no "
     "handler gives its cell a first value — see the [E914] warning")])
def test_vera_test_names_the_refusal_it_met(
    signature: str, effects: str, said: str,
) -> None:
    body = "1" if effects == "pure" else "get(())"
    made = pipeline.compile(
        fn("absurd", signature, body, effects, vis="public")).result
    assert _not_exported_reason("absurd", made, None) == said


@pytest.mark.parametrize("built_in", ["array_map", "array_mapi"])
def test_the_array_is_rooted_while_the_callback_is_built(
    built_in: str, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The closure captures, so making it allocates, and under
    ``VERA_EAGER_GC=1`` that collects whatever no root holds: the array, a
    call's result, and its element are read after it.  The callback is pure, so which trap it
    ends in says what it read: a division by zero for the element's own
    text, an index out of bounds for any other."""
    monkeypatch.setenv("VERA_EAGER_GC", "1")
    second = ", @Nat" if built_in == "array_mapi" else ""
    source = fn(
        "elements", "@Unit -> @Array<String>",
        "[string_concat(\"wx\", \"yz\")]") + fn(
        "main", "@Unit -> @Int",
        "let @String = string_concat(\"ab\", \"cd\");\n  array_length("
        f"{built_in}(elements(()), "
        f"fn(@String{second} -> @Never) effects(pure) {{\n"
        "    let @Array<Never> = [];\n"
        "    if string_concat(@String.1, @String.0) == \"abcdwxyz\" "
        "then { @Array<Never>.0[1 / string_length(\"\")] } "
        "else { @Array<Never>.0[0] }\n  }))", vis="public")
    trap = pipeline.run(source).trap
    assert trap is not None and trap.kind == "divide_by_zero", trap


def test_the_program_calls_a_public_function_that_takes_never() -> None:
    source = ABSURD.replace("private", "public") + handled("absurd(stop(()))")
    assert pipeline.run(compiled(source)).value == 41


def test_a_program_whose_main_never_returns() -> None:
    source = fn("main", "@Unit -> @Never", "IO.exit(3)", "<IO>", vis="public")
    assert_verifies(source)
    assert pipeline.run(compiled(source)).exit_code == 3
