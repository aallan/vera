"""Class instrument for #2028 and #2106: `vera run --fn f -- ARGS` reads an
argument by its parameter's declared type, with the language's own reader.

The command line chose how to read an argument by the parameter's WebAssembly
representation, so text for an `Array<Int>` was passed as a `String` and a
number for an `Option` as an address, and it read a number with Python's
`int()` and `float()`, so `1e400` was an infinity and `1_000` a number.

The class: every parameter type, crossed with every spelling (`SPELLINGS`).

- A type the command line can write (`READ_BY`): the function prints its
  argument.  The oracle is a function of no argument that holds the same text
  as a string literal, gives it to the type's `parse_` function (spec
  §9.6.15) and prints the result, so no argument is read in making it.  Where
  the oracle prints an `Err`, the call is refused.
- Every other type: the call is refused, naming the parameter and its type,
  whatever the text.

There are two front ends, `FRONTS`: `vera run`, and the browser harness, which
runs a module under Node.  The harness had a reader of its own (`parseFloat`
and `BigInt`).  It now reads no text: `tests/node_helpers.py`'s `fn_call` asks
`host_arguments`, as `execute` does, and hands it the values.  So each cell is
the same in both, and a spelling `vera run` refuses starts no Node.  A
`String` is the exception: the harness refuses every one, as the module does
not say which parameter takes it (#2136).

The types are the compiler's own: every primitive of `PRIMITIVES`, every data
type of `reserved_type_names()`, a function type and a declared `data`, each as written, behind an alias and
refined.  `test_every_type_the_compiler_has_is_placed` fails for a new one.
"""
from __future__ import annotations

import functools
import json
import math
import re
import subprocess
from pathlib import Path
from typing import Any

import pytest

from tests import pipeline
from tests.kept import kept
from tests.node_helpers import (
    EXNREF_FLAG, HARNESS, fn_call, needs_node, node_command, run_harness,
)
from vera import types
from vera.codegen import CompileResult
from vera.codegen.api import ArgumentRefusal, execute
from vera.environment import TypeEnv
from vera.prelude import reserved_type_names

pytestmark = pytest.mark.matrix(decides=[
    "vera/codegen/core.py", "vera/codegen/api.py", "vera/evaluate.py",
    "vera/browser/harness.mjs", "vera/browser/runtime.mjs"])

#: What reads each writable type's text (the spec's table), and how the
#: function under test prints a value of it.
READ_BY: dict[str, tuple[str, str]] = {
    "Int": ("parse_int", "int_to_string"),
    "Nat": ("parse_nat", "nat_to_string"),
    "Byte": ("parse_int", "byte_to_string"),
    "Bool": ("parse_bool", "bool_to_string"),
    "Float64": ("parse_float64", "float_to_string"),
}

#: The primitives the table of readers does not hold, each with its own test
#: or reason: a `String` is the text itself, a `Unit` takes no argument, and
#: no host calls a function that takes a `Never` (E909, #1909).
OTHER_PRIMITIVES = {"String", "Unit", "Never"}

#: Every spelling in the two issues, and each edge of the grammars: a sign,
#: an exponent, white space, a leading zero, a zero's sign, the ends of each
#: type's range, and nothing.
SPELLINGS = [
    "42", "7", "5", "0", "1", "-5", "+5", "- 5", "-0", "+0", "007", "-", "",
    " ", " 5 ", "\t5\n", "\u00a05", "5\u2003", "1_000", "\u0661\u0662",
    "0x10", "255", "256", "-1", "9223372036854775807", "9223372036854775808",
    "-9223372036854775808", "-9223372036854775809", "18446744073709551616",
    "1.5", "+1.5", "-0.0", ".5", "5.", "1e3", "1.5E-3", "1e400", "-1e400",
    "1e-400", "1_000.5", "Infinity", "inf", "nan", "-nan",
    "true", "false", " true ", "TRUE", "True", "yes", "no", "FALSE", "abc",
    "[1]", "Some(5)", "None", "()", "\u00e9",
]


def _named(text: str) -> str:
    """The id of a cell given *text*: quoted, and each character that is not
    printable ASCII by its code.  It holds no backslash.  pytest escapes one
    in an id, keeps the escaped id and escapes it again at the next collection
    in the process, so mutmut's second session does not find the cell."""
    return "'" + "".join(
        c if " " <= c <= "~" and c != "\\" else f"<{ord(c):x}>"
        for c in text) + "'"


_HEAD = "  requires(true)\n  ensures(true)\n"


def _fn(name: str, params: str, result: str, body: str,
        effects: str = "pure") -> str:
    return (f"public fn {name}({params} -> {result})\n{_HEAD}"
            f"  effects({effects})\n{{\n  {body}\n}}\n")


def _forms(ty: str) -> dict[str, tuple[str, str]]:
    """Each form *ty* is written in as a parameter: the declaration it needs,
    and the slot type the function binds."""
    return {
        "plain": ("", ty),
        "alias": (f"type Named = {ty};\n", "Named"),
        "refined": (f"type Named = {{ @{ty} | true }};\n", "Named"),
    }


FORMS = ("plain", "alias", "refined")


@kept
def _writable(ty: str, form: str) -> CompileResult:
    _, shown = READ_BY[ty]
    declares, slot = _forms(ty)[form]
    return pipeline.compile(declares + _fn(
        "f", f"@{slot}", "@Unit", f"IO.print({shown}(@{slot}.0))",
        "<IO>")).result


@kept
def _oracle(ty: str) -> CompileResult:
    """One function for each spelling, which gives the text to the type's
    `parse_` function as a string literal."""
    parse, shown = READ_BY[ty]
    good = f"IO.print({shown}(@{ty}.0))"
    of = ty
    if ty == "Byte":
        of = "Int"
        good = (f"match int_to_byte(@Int.0) {{ Some(@Byte) -> {good}, "
                'None -> IO.print("Err range") }')
    return pipeline.compile("".join(
        _fn(f"o{i}", "@Unit", "@Unit",
            f"match {parse}({_literal(text)}) {{ Ok(@{of}) -> {good}, "
            'Err(@String) -> IO.print(string_concat("Err ", @String.0)) }',
            "<IO>")
        for i, text in enumerate(SPELLINGS))).result


def _literal(text: str) -> str:
    return '"' + "".join(
        c if " " <= c <= "~" and c not in '"\\' else f"\\u{{{ord(c):x}}}"
        for c in text) + '"'


def _in_node(module: CompileResult, tmp_path: Path, fn: str,
             **given: list[Any]) -> dict[str, Any]:
    """What the harness reports of a call of *fn*, or the refusal
    `host_arguments` raises for it."""
    wasm = tmp_path / "f.wasm"
    wasm.write_bytes(module.wasm_bytes)
    ran = run_harness(wasm, *fn_call(wasm, module, fn, **given))
    assert ran.returncode == 0, ran.stderr
    out: dict[str, Any] = json.loads(ran.stdout)
    assert out["error"] is None, out
    return out


def _printed(front: str, module: CompileResult, text: str,
             tmp_path: Path) -> str:
    """What `f` prints, given *text* by the front end *front*."""
    if front == "run":
        return pipeline.run(module, "f", raw_args=[text]).execution.stdout
    return str(_in_node(module, tmp_path, "f", raw_args=[text])["stdout"])


FRONTS = ("run", pytest.param("harness", marks=needs_node))


@pytest.mark.parametrize("text", SPELLINGS, ids=_named)
@pytest.mark.parametrize("form", FORMS)
@pytest.mark.parametrize("ty", READ_BY)
@pytest.mark.parametrize("front", FRONTS)
def test_a_written_argument_is_what_the_language_reads(
        front: str, ty: str, form: str, text: str, tmp_path: Path) -> None:
    want = execute(_oracle(ty), fn_name=f"o{SPELLINGS.index(text)}").stdout
    assert want, "the oracle printed nothing"
    module = _writable(ty, form)
    if want.startswith("Err "):
        with pytest.raises(ArgumentRefusal, match=f"parameter type @{ty}"):
            _printed(front, module, text, tmp_path)
        return
    assert _printed(front, module, text, tmp_path) == want


# =====================================================================
# The types the command line cannot write
# =====================================================================


def _arity(name: str) -> int:
    """How many type arguments the built-in data type *name* takes."""
    if name in types.BUILTIN_TYPE_ARGUMENTS:
        arity = types.BUILTIN_TYPE_ARGUMENTS[name]
        return 2 if arity is None else arity
    return len(TypeEnv().data_types[name].type_params or ())


def _applied(name: str) -> str:
    arity = _arity(name)
    return f"{name}<{', '.join(['Int'] * arity)}>" if arity else name


#: Each type with no text form, and the declaration it needs: every data type
#: the compiler has, a declared one, a function type, and the element types
#: whose arrays a `String`'s bytes could pass for.
UNWRITABLE: dict[str, str] = {
    **{_applied(name): "" for name in sorted(reserved_type_names())},
    "Array<String>": "", "Array<Byte>": "",
    "Box": "private data Box { MkBox(Int) }\n",
    "Fun": "type Fun = fn(Int -> Int) effects(pure);\n",
}

#: What the refusal calls a type, where that is not the text it was written
#: with: an alias is resolved.
CALLED = {"Fun": "fn(Int -> Int) effects(pure)"}


@kept
def _unwritable(ty: str, form: str) -> CompileResult:
    declares, slot = _forms(ty)[form]
    return pipeline.compile(UNWRITABLE[ty] + declares + _fn(
        "f", f"@Int, @{slot}", "@Int", "@Int.0")).result


@pytest.mark.parametrize("text", SPELLINGS, ids=_named)
@pytest.mark.parametrize("form", FORMS)
@pytest.mark.parametrize("ty", UNWRITABLE)
def test_an_argument_with_no_text_form_is_refused(
        ty: str, form: str, text: str) -> None:
    with pytest.raises(ArgumentRefusal) as refused:
        execute(_unwritable(ty, form), fn_name="f", raw_args=["3", text])
    said = str(refused.value)
    assert said.startswith(f"Parameter 2 of 'f' is of type @{CALLED.get(ty, ty)}, "), said


@pytest.mark.parametrize("form", FORMS)
@pytest.mark.parametrize("ty", UNWRITABLE)
def test_the_harness_is_refused_an_argument_with_no_text_form(
        ty: str, form: str, tmp_path: Path) -> None:
    for text in SPELLINGS:
        with pytest.raises(ArgumentRefusal, match="cannot write"):
            fn_call(tmp_path / "f.wasm", _unwritable(ty, form), "f",
                    raw_args=["3", text])
    assert list(tmp_path.iterdir()) == []


def test_every_type_the_compiler_has_is_placed() -> None:
    """A primitive or a kind of type the compiler gains fails here until the
    command line says how it is read.  A data type needs no place: each one
    is refused, and `UNWRITABLE` is made from the compiler's own list."""
    assert READ_BY.keys() | OTHER_PRIMITIVES == types.PRIMITIVES.keys()
    assert {kind.__name__ for kind in types.Type.__subclasses__()} == {
        "PrimitiveType", "AdtType", "FunctionType", "RefinedType",
        # No exported function has a parameter of either: a generic function
        # is compiled only at its instances, and an unknown type is an error.
        "TypeVar", "UnknownType",
    }


# =====================================================================
# A `String`, a `Unit` and a `Never`
# =====================================================================


@pytest.mark.parametrize("form", FORMS)
def test_a_string_argument_is_the_text_itself(form: str) -> None:
    declares, slot = _forms("String")[form]
    module = pipeline.compile(declares + _fn(
        "f", f"@{slot}", "@Unit", f"IO.print(@{slot}.0)", "<IO>")).result
    for text in SPELLINGS:
        assert pipeline.run(
            module, "f", raw_args=[text]).execution.stdout == text


@needs_node
@pytest.mark.parametrize("form", FORMS)
def test_the_harness_refuses_a_string_argument(
        form: str, tmp_path: Path) -> None:
    declares, slot = _forms("String")[form]
    module = pipeline.compile(declares + _fn(
        "f", f"@{slot}", "@Unit", f"IO.print(@{slot}.0)", "<IO>")).result
    wasm = tmp_path / "f.wasm"
    wasm.write_bytes(module.wasm_bytes)
    ran = run_harness(wasm, *fn_call(wasm, module, "f", raw_args=["5"]))
    assert (ran.returncode, ran.stdout) == (2, "")
    assert '"5" is a string' in ran.stderr


def test_a_unit_parameter_takes_no_argument() -> None:
    module = pipeline.compile(_fn(
        "f", "@Int, @Unit, @Bool, @Nat", "@Int",
        "if @Bool.0 then { @Int.0 } else { 0 }")).result
    assert execute(module, fn_name="f", raw_args=["9", "true", "1"]).value == 9
    with pytest.raises(ArgumentRefusal, match="expects 3 arguments but 4"):
        execute(module, fn_name="f", raw_args=["9", "()", "true", "1"])


# =====================================================================
# The issues' own rows
# =====================================================================

_ISSUES = (
    _fn("g", "@Float64", "@Float64", "@Float64.0")
    + _fn("h", "@Int", "@Int", "@Int.0")
    + _fn("byte", "@Byte", "@Byte", "@Byte.0")
    + _fn("first", "@Array<Int>", "@Int", "@Array<Int>.0[0]").replace(
        "requires(true)", "requires(array_length(@Array<Int>.0) > 0)")
    + _fn("count", "@Array<String>", "@Nat", "array_length(@Array<String>.0)")
    + _fn("opt", "@Option<Int>", "@Int",
          "match @Option<Int>.0 { Some(@Int) -> @Int.0, None -> 0 - 1 }")
    + _fn("fut", "@Future<Int>", "@Int", "await(@Future<Int>.0)", "<Async>")
    + _fn("same", "@Bool", "@Bool", "@Bool.0 == true").replace(
        "ensures(true)", "ensures(@Bool.result == (@Bool.0 == true))")
    + _fn("pick", "@Bool", "@Int", "if @Bool.0 then { 1 } else { 0 }")
)


@functools.cache
def _issues() -> CompileResult:
    return pipeline.compile(_ISSUES).result


@pytest.mark.parametrize("fn, text", [
    ("g", "1e400"), ("g", "Infinity"), ("g", "-nan"), ("g", "1_000.5"),
    ("h", "1_000"), ("h", "\u0661\u0662"), ("byte", "1_0"),
    ("same", "yes"), ("same", "0"), ("same", "TRUE"),
    ("first", "abc"), ("first", "5"), ("count", "abc"), ("opt", "5"),
    ("fut", "5"),
    ("pick", "7"), ("same", "7"),
], ids=_named)
def test_repro_a_value_the_text_does_not_write_is_refused(
        fn: str, text: str) -> None:
    with pytest.raises(ArgumentRefusal):
        execute(_issues(), fn_name=fn, raw_args=[text])


def _run(tmp_path: Path, fn: str, text: str,
         *options: str) -> tuple[int, str, str]:
    path = tmp_path / "issues.vera"
    path.write_text(_ISSUES, encoding="utf-8")
    ran = pipeline.cli("run", *options, str(path), "--fn", fn, "--", text)
    return ran.returncode, ran.stdout, ran.stderr


def test_repro_the_command_refuses_an_argument_with_e909(
        tmp_path: Path) -> None:
    """Text for an `Array` is refused, saying what to do instead."""
    code, out, err = _run(tmp_path, "first", "abc")
    assert (code, out) == (1, "")
    assert "[E909]" in err
    assert ("Parameter 1 of 'first' is of type @Array<Int>, which the "
            "command line cannot write.") in err
    assert "main" in err and "Pass the arguments" not in err

    code, out, _ = _run(tmp_path, "g", "1e400", "--json")
    [found] = json.loads(out)["diagnostics"]
    assert (code, found["error_code"]) == (1, "E909")
    assert found["description"] == (
        "Argument '1e400' is not valid for parameter type @Float64: "
        "out of range")
    assert "Pass the arguments" in found["fix"]


def test_repro_the_command_runs_what_the_text_writes(
        tmp_path: Path) -> None:
    for fn, text, shown in (("h", "-5", "-5"), ("g", "1.5e3", "1500.0"),
                            ("same", "true", "1"), ("byte", "255", "255")):
        assert _run(tmp_path, fn, text) == (0, shown + "\n", "")


def test_repro_a_refined_argument_is_held_to_its_predicate() -> None:
    """The reader gives the base type's value; the function's entry check
    refuses one the predicate does not hold of."""
    module = pipeline.compile(
        "type Odd = { @Int | @Int.0 % 2 == 1 };\n"
        + _fn("f", "@Odd", "@Int", "@Odd.0")).result
    assert execute(module, fn_name="f", raw_args=["7"]).value == 7
    trap = pipeline.run(module, "f", raw_args=["8"]).trap
    assert trap is not None and trap.kind == "contract_violation"


def test_a_zero_s_sign_reaches_the_function() -> None:
    value = execute(_issues(), fn_name="g", raw_args=["-0.0"]).value
    assert isinstance(value, float) and math.copysign(1.0, value) == -1.0


# =====================================================================
# The harness reads no argument text
# =====================================================================


@needs_node
@pytest.mark.parametrize("given", [
    [], ["42"], ["1.5"], ["1.5abc"], ["1_0.5"], ["0x10"]])
def test_repro_the_harness_reads_no_argument_text(
        given: list[str], tmp_path: Path) -> None:
    """`1.5abc` was 1.5, `1_0.5` was 1 and `0x10` was 16."""
    wasm = tmp_path / "issues.wasm"
    wasm.write_bytes(_issues().wasm_bytes)
    fn = "g" if any("." in text for text in given) else "h"
    ran = run_harness(wasm, "--fn", fn, "--", *given)
    assert (ran.returncode, ran.stdout) == (2, "")
    assert "the harness reads no argument text" in ran.stderr


@needs_node
@pytest.mark.parametrize("digits", ["0x10", "1_0", "", " 5", "+5", "007", "abc"])
def test_the_harness_takes_an_i64_in_canonical_digits_alone(
        digits: str, tmp_path: Path) -> None:
    wasm = tmp_path / "issues.wasm"
    wasm.write_bytes(_issues().wasm_bytes)
    args = tmp_path / "args.json"
    args.write_text(json.dumps([{"i64": digits}]), encoding="utf-8")
    ran = run_harness(wasm, "--fn", "h", "--fn-args-file", str(args))
    assert (ran.returncode, ran.stdout) == (2, "")


@needs_node
@pytest.mark.parametrize("fn, value", [
    ("text", "abc"), ("text", ""), ("g", "1.5"), ("byte", "7"),
    ("first", "abc")])
def test_repro_the_harness_refuses_a_string(
        fn: str, value: str, tmp_path: Path) -> None:
    """The module does not say which parameter is a `String`, so a string
    given for any other was passed as an address (#2136)."""
    wasm = tmp_path / "strings.wasm"
    wasm.write_bytes(_strings().wasm_bytes)
    args = tmp_path / "args.json"
    args.write_text(json.dumps([value]), encoding="utf-8")
    ran = run_harness(wasm, "--fn", fn, "--fn-args-file", str(args))
    assert (ran.returncode, ran.stdout) == (2, "")
    assert f"{json.dumps(value)} is a string" in ran.stderr
    assert "main" in ran.stderr


#: Each option of the harness and an operand it takes: `{file}` is a file that
#: holds `[]`.
_HARNESS_OPTIONS = {
    "--fn": "unit", "--fn-args-file": "{file}", "--stdin": "line",
    "--stdin-file": "{file}", "--prompt-file": "{file}", "--args": "a,b",
    "--env": "KEY=val",
}


def _harness_on_unit(
        tmp_path: Path, *options: str) -> subprocess.CompletedProcess[str]:
    """The harness given *options* after a call of `unit`, which takes no
    argument, so a run that ignores one of them succeeds."""
    wasm = tmp_path / "counts.wasm"
    wasm.write_bytes(_counts().wasm_bytes)
    return run_harness(wasm, "--fn", "unit", *options)


@needs_node
@pytest.mark.parametrize("after", [[], ["--fn", "unit"], ["--"]],
                         ids=["last", "before an option", "before --"])
@pytest.mark.parametrize("option", _HARNESS_OPTIONS)
def test_repro_a_harness_option_with_no_operand_is_refused(
        option: str, after: list[str], tmp_path: Path) -> None:
    """An option that was the last token was skipped, so the entry point ran
    without what it asked for.  One before another option took that option's
    name as its operand."""
    ran = _harness_on_unit(tmp_path, option, *after)
    assert (ran.returncode, ran.stdout) == (2, "")
    assert f"{option} needs an operand" in ran.stderr


@needs_node
@pytest.mark.parametrize("option", _HARNESS_OPTIONS)
def test_repro_a_harness_option_with_its_operand_runs(
        option: str, tmp_path: Path) -> None:
    file = tmp_path / "empty.json"
    file.write_text("[]", encoding="utf-8")
    ran = _harness_on_unit(
        tmp_path, option, _HARNESS_OPTIONS[option].format(file=file))
    assert ran.returncode == 0, ran.stderr
    assert json.loads(ran.stdout)["value"] == 5


@needs_node
@pytest.mark.parametrize("token", ["--fn-arg-file", "stray", ""])
def test_repro_a_token_the_harness_does_not_know_is_refused(
        token: str, tmp_path: Path) -> None:
    """The branch that skipped an option with no operand skipped these too."""
    ran = _harness_on_unit(tmp_path, token)
    assert (ran.returncode, ran.stdout) == (2, "")
    assert f"takes no {json.dumps(token)}" in ran.stderr


@needs_node
def test_repro_the_harness_runs_no_other_function_for_an_empty_name(
        tmp_path: Path) -> None:
    """`--fn ''` ran `main`."""
    wasm = tmp_path / "main.wasm"
    wasm.write_bytes(pipeline.compile(
        _fn("main", "@Unit", "@Int", "5")).result.wasm_bytes)
    out = json.loads(run_harness(wasm, "--fn", "").stdout)
    assert (out["value"], out["error"]) == (None, "No exported function ''")


def test_every_harness_option_is_placed() -> None:
    """An option the harness gains fails here until its operand is tested."""
    table = re.findall(
        r"^  '(--[\w-]+)':", HARNESS.read_text(encoding="utf-8"), re.M)
    assert table == list(_HARNESS_OPTIONS)


@functools.cache
def _strings() -> CompileResult:
    return pipeline.compile(_ISSUES + _fn(
        "text", "@String", "@Unit", "IO.print(@String.0)", "<IO>")).result


#: Calls each function with a string, and with the number the string spells,
#: each in a module of its own, and prints both outcomes.
_CALLS = """
import { readFileSync } from 'node:fs';
const [,, runtime, wasm, cells] = process.argv;
const { initFromBytes, call } = await import(runtime);
const outcome = async (fn, arg) => {
  await initFromBytes(readFileSync(wasm));
  try { return String(call(fn, arg)); }
  catch { return null; }
};
const out = [];
for (const [fn, text] of JSON.parse(cells)) {
  out.push([await outcome(fn, text), await outcome(fn, Number(text))]);
}
process.stdout.write(JSON.stringify(out));
"""


@needs_node
def test_repro_a_string_given_to_call_is_never_an_address(
        tmp_path: Path) -> None:
    """The browser runtime's `call()` has no record of the declared types.  A
    string for a parameter that is no `String` stops the call, or is what the
    number it spells is: it is never the address of text built for it.

    Which of the two is not said here (#2136)."""
    wasm = tmp_path / "strings.wasm"
    wasm.write_bytes(_strings().wasm_bytes)
    script = tmp_path / "calls.mjs"
    script.write_text(_CALLS, encoding="utf-8")
    cells = [("g", "1.5"), ("g", "-2"), ("byte", "7"), ("byte", "255"),
             ("same", "1"), ("pick", "0"), ("first", "5"), ("first", "abc"),
             ("first", "abcdefgh"), ("count", "abc")]
    ran = subprocess.run(
        node_command(script, HARNESS.with_name("runtime.mjs").as_uri(),
                     str(wasm), json.dumps(cells), flags=(EXNREF_FLAG,)),
        capture_output=True, text=True, encoding="utf-8", timeout=60,
        check=False)
    assert ran.returncode == 0, ran.stderr
    outcomes = json.loads(ran.stdout)
    # The calls ran: a number is a `Float64` argument.
    assert outcomes[0][1] == "1.5", outcomes
    wrong = {cell: (got, want) for cell, (got, want)
             in zip(cells, outcomes, strict=True) if got not in (None, want)}
    assert wrong == {}


@needs_node
def test_repro_the_harness_is_handed_values(tmp_path: Path) -> None:
    """Each value arrives as it is: an i64 no JavaScript number holds, a
    zero's sign, and a `Bool`."""
    module = pipeline.compile(
        _fn("i", "@Int, @Nat", "@Unit", "IO.print(string_concat("
            "int_to_string(@Int.0), nat_to_string(@Nat.0)))", "<IO>")
        + _fn("f", "@Float64", "@Unit", "IO.print(float_to_string(1.0 / "
              "@Float64.0))", "<IO>")
        + _fn("b", "@Bool, @Bool", "@Unit", "IO.print(string_concat("
              "bool_to_string(@Bool.1), bool_to_string(@Bool.0)))",
              "<IO>")).result
    least, most = -(2 ** 63), 2 ** 63 - 1
    for fn, args in (("i", [least, most]), ("f", [-0.0]),
                     ("b", [True, False])):
        assert (_in_node(module, tmp_path, fn, args=args)["stdout"]
                == execute(module, fn_name=fn, args=args).stdout), (fn, args)


# =====================================================================
# How many arguments a function takes
# =====================================================================


def _refusal(module: CompileResult, fn: str, **given: list[Any]) -> str:
    with pytest.raises(ArgumentRefusal) as refused:
        pipeline.run(module, fn, **given)
    return str(refused.value)


@pytest.mark.parametrize("form", FORMS)
@pytest.mark.parametrize("ty", [*READ_BY, "String", *UNWRITABLE])
def test_a_call_with_no_argument_is_told_the_declared_count(
        ty: str, form: str) -> None:
    """Whatever the parameter's representation: a `String` and an `Array`
    are two WebAssembly values."""
    declares, slot = _forms(ty)[form]
    module = pipeline.compile(UNWRITABLE.get(ty, "") + declares + _fn(
        "f", f"@{slot}, @Unit, @Int", "@Int", "@Int.0")).result
    for given in ({}, {"args": []}, {"raw_args": []}):
        assert _refusal(module, "f", **given).startswith(
            "Function 'f' expects 2 arguments but 0 were provided.")


_COUNTS = (
    _fn("text", "@String", "@Unit", "IO.print(@String.0)", "<IO>")
    + _fn("texts", "@String, @String", "@Unit",
          "IO.print(string_concat(@String.1, @String.0))", "<IO>")
    + _fn("array", "@Array<Int>", "@Nat", "array_length(@Array<Int>.0)")
    + _fn("pair", "@Tuple<Int, Int>", "@Int",
          "match @Tuple<Int, Int>.0 { Tuple(@Int, @Int) -> @Int.0 }")
    + _fn("unit", "@Unit", "@Int", "5")
    + _fn("mixed", "@Unit, @String, @Int", "@Int", "@Int.0")
)


@functools.cache
def _counts() -> CompileResult:
    return pipeline.compile(_COUNTS).result


def test_repro_a_string_parameter_is_one_argument(tmp_path: Path) -> None:
    path = tmp_path / "counts.vera"
    path.write_text(_COUNTS, encoding="utf-8")
    ran = pipeline.cli("run", str(path), "--fn", "text")
    assert ran.returncode == 1
    assert "[E909]" in ran.stderr
    assert ("Function 'text' expects 1 argument but 0 were provided."
            in ran.stderr)


def test_repro_two_strings_are_two_arguments() -> None:
    assert _refusal(_counts(), "texts").startswith(
        "Function 'texts' expects 2 arguments but 0 were provided.")
    assert _refusal(_counts(), "texts", args=["a"]).startswith(
        "Function 'texts' expects 2 arguments but 1 was provided.")
    assert _refusal(_counts(), "texts", args=["a", "b", "c"]).startswith(
        "Function 'texts' expects 2 arguments but 3 were provided.")


def test_repro_the_refusal_says_a_unit_parameter_takes_no_argument(
        tmp_path: Path) -> None:
    """E909 told a call that gave `()` for a `Unit`, and was refused for it,
    to pass one argument per parameter."""
    path = tmp_path / "counts.vera"
    path.write_text(_COUNTS, encoding="utf-8")
    ran = pipeline.cli("run", "--json", str(path), "--fn", "mixed", "--",
                       "()", "a", "7")
    [found] = json.loads(ran.stdout)["diagnostics"]
    assert (ran.returncode, found["error_code"]) == (1, "E909")
    assert found["description"].startswith(
        "Function 'mixed' expects 2 arguments but 3 were provided.")
    for said in (found["fix"], found["rationale"]):
        assert ("one for each parameter that holds a value (a `Unit` "
                "parameter takes none)") in said
    ran = pipeline.cli("run", str(path), "--fn", "mixed", "--", "a", "7")
    assert (ran.returncode, ran.stdout) == (0, "7\n")


def test_repro_an_array_parameter_is_one_argument() -> None:
    assert _refusal(_counts(), "array").startswith(
        "Function 'array' expects 1 argument but 0 were provided.")


def test_repro_a_tuple_parameter_is_one_argument() -> None:
    assert _refusal(_counts(), "pair").startswith(
        "Function 'pair' expects 1 argument but 0 were provided.")


def test_repro_a_unit_parameter_is_no_argument() -> None:
    assert execute(_counts(), fn_name="unit").value == 5
    assert _refusal(_counts(), "unit", args=[1]).startswith(
        "Function 'unit' expects 0 arguments but 1 was provided.")
    assert execute(_counts(), fn_name="mixed", args=["a", 7]).value == 7
    assert execute(_counts(), fn_name="mixed", args=[0, 0, 7]).value == 7
    assert _refusal(_counts(), "mixed", args=["a"]).startswith(
        "Function 'mixed' expects 2 arguments but 1 was provided.")


def test_a_pointer_and_a_length_are_one_argument() -> None:
    """A caller that holds an address in the module passes a `String` or an
    `Array` as two values, which are one argument."""
    assert execute(_counts(), fn_name="array", args=[0, 0]).value == 0
    assert execute(_counts(), fn_name="text", args=[0, 0]).stdout == ""
    assert _refusal(_counts(), "array", args=[0]).startswith(
        "Parameter 1 of 'array' is of type @Array<Int>, ")
    assert _refusal(_counts(), "array", args=[0, 0, 0]).startswith(
        "Function 'array' expects 1 argument but 2 were provided.")


# =====================================================================
# A caller with a value hands over the value
# =====================================================================


def test_a_typed_text_argument_is_passed_as_a_string() -> None:
    module = pipeline.compile(_fn(
        "f", "@String, @Nat, @Bool", "@Unit",
        "IO.print(string_concat(@String.0, nat_to_string(@Nat.0)))",
        "<IO>")).result
    assert execute(module, fn_name="f", args=["é", 7, 1]).stdout == "é7"
    with pytest.raises(ArgumentRefusal, match="out of range for parameter type @Nat"):
        execute(module, fn_name="f", args=["é", -1, 1])
    with pytest.raises(ArgumentRefusal, match="lone surrogate"):
        execute(module, fn_name="f", args=["\ud800", 1, 1])


def test_typed_text_is_no_argument_for_another_type() -> None:
    for fn in ("first", "count", "h"):
        with pytest.raises(ArgumentRefusal):
            execute(_issues(), fn_name=fn, args=["abc"])


@pytest.mark.parametrize("value", [math.inf, -math.inf, 1e16, 5e-324, -0.0])
def test_a_trial_s_float_reaches_the_function_as_it_is(value: float) -> None:
    """`vera test` made text of each argument, which the reader now refuses
    for an infinity."""
    from vera import ast
    from vera.naming import EMPTY_ALIAS_ENV
    from vera.parser import parse
    from vera.tester import _run_trials
    from vera.transform import transform

    source = _fn("f", "@Float64, @String", "@Float64", "@Float64.0")
    want = ("@Float64.0 < 0.0 || 1.0 / @Float64.0 < 0.0"
            if math.copysign(1.0, value) < 0 else "@Float64.0 > 0.0")
    source = source.replace("requires(true)", f"requires({want})")
    decl = transform(parse(source)).declarations[0].decl
    assert isinstance(decl, ast.FnDecl)
    [trial] = _run_trials(
        pipeline.compile(source).result, "f", [[value, "x"]],
        [types.FLOAT64, types.STRING], decl, EMPTY_ALIAS_ENV)
    assert (trial.status, trial.message) == ("pass", "")
