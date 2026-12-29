"""One typed program: a judgment that depends on a generic's instantiation is
made at check (#1679; ROADMAP Stage 26).

A rule whose answer depends on what a generic is instantiated at was applied
only by code generation's monomorphizer, after the checker and the verifier
had accepted the program: an ability constraint the instantiation does not
satisfy, a ``State<T>`` cell at a type no cell holds, a ``Map`` or ``Set``
key, value or element that is an ``Array``.  And the checker read a generic
callee's effect row as declared, so a row the instantiation satisfies was
refused.  The typed program derives every instantiation once, after the
checker, and each judgment is made there, at the call that fixes the type
argument, with its location and a fix.

The ``repro`` cells are the issue's instances.  The class matrix crosses the
four judgments with the five positions a type argument can be fixed from and
the two verdicts: every unsatisfied pair is refused at check with its code at
the call; every satisfied pair checks, verifies and runs as at the base.
"""

from __future__ import annotations

import json
import re
from collections.abc import Callable
from dataclasses import dataclass, replace
from pathlib import Path

import pytest

from tests import pipeline
from vera import ast
from tests.corpus_helpers import parseable

pytestmark = pytest.mark.matrix(decides=[
    "vera/typed.py",
    "vera/monomorphize.py",
    "vera/codegen/monomorphize.py",
    "vera/checker/calls.py",
    "vera/checker/control.py",
    "vera/checker/core.py",
    "vera/checker/resolution.py",
    "vera/lowering.py",
    "vera/smt.py",
])


_C = "  requires(true)\n  ensures(true)\n  effects(pure)\n"


def _fn(head: str, body: str, effects: str = "pure") -> str:
    return (f"{head}\n  requires(true)\n  ensures(true)\n  effects({effects})\n"
            f"{{\n  {body}\n}}\n")


def _codes(diagnostics: object) -> list[str | None]:
    return [d.error_code for d in diagnostics]  # type: ignore[attr-defined]


def _position(text: str, needle: str, occurrence: int = -1) -> tuple[int, int]:
    """The 1-based (line, column) of *needle* in *text*: its last occurrence
    by default, which is the call written in the entry's last function."""
    starts = [i for i in range(len(text)) if text.startswith(needle, i)]
    assert starts, needle
    at = starts[occurrence]
    line = text.count("\n", 0, at) + 1
    column = at - (text.rfind("\n", 0, at) + 1) + 1
    return line, column


def _refused_at_call(code: str, needle: str, occurrence: int = -1
                     ) -> Callable[[Path], None]:
    """Refused at check with *code* at *needle* in main.vera."""
    def expect(path: Path) -> None:
        line, column = _position(path.read_text(encoding="utf-8"), needle,
                                 occurrence)
        _refused_at(path, code, line, column)
    return expect


def _refused_at(path: Path, code: str, line: int, column: int) -> None:
    """*path* is refused at check with *code* at (*line*, *column*)."""
    checked = pipeline.check(path)
    found = [d for d in checked.errors if d.error_code == code]
    assert found, [d.format() for d in checked.diagnostics]
    where = [(d.location.line, d.location.column) for d in found]
    assert (line, column) in where, where


# =====================================================================
# The instances
# =====================================================================

_LT = _fn("public forall<T where Ord<T>> fn lt(@T, @T -> @Bool)",
          "match compare(@T.1, @T.0) {\n    Less -> true,\n    _ -> false\n  }")
_REPRO_ORD = _LT + "\n" + _fn(
    "public fn main(@Unit -> @Int)",
    "if lt(true, false) then {\n    1\n  } else {\n    0\n  }")
_SAME = _fn("public forall<T where Eq<T>> fn same(@T, @T -> @Bool)",
            "@T.1 == @T.0")
_REPRO_EQ = _SAME + "\n" + _fn("public fn main(@Unit -> @Bool)",
                               "same([1], [1])")
_REPRO_CELL = _fn(
    "private forall<T> fn f(@T -> @Int)",
    "handle[State<T>](@T = @T.0) {\n    get(@Unit) -> { resume(@T.0) },\n"
    "    put(@T) -> { resume(()) }\n  } in {\n    1\n  }") + "\n" + _fn(
    "public fn main(@Unit -> @Int)", 'f("abc")')
_REPRO_E533 = _fn(
    "private forall<T> fn sneak(@T -> @T)",
    "handle[State<T>](@Nat = 3) {\n    put(@T) -> { resume(()) }\n  } in {\n"
    "    put(@T.0);\n    get(())\n  }") + "\n" + _fn(
    "public fn go(@Int, @Float64 -> @Int)",
    "let @Float64 = sneak(@Float64.0);\n  sneak(@Int.0)")
_REPRO_MAP_ARRAY_KEY = _fn(
    "public fn main(@Unit -> @Int)",
    "let @Map<Array<Int>, Int> = map_insert(map_new(), [1, 2], 5);\n"
    "  nat_to_int(map_size(@Map<Array<Int>, Int>.0))")
_REPRO_ROW = _fn(
    "private forall<T> fn peek(@T -> @T)", "get(())",
    effects="<State<T>>") + "\n" + _fn(
    "public fn f(@Int -> @Int)",
    "handle[State<Int>](@Int = 0) { get(@Unit) -> { resume(@Int.0) }, "
    "put(@Int) -> { resume(()) } } in { peek(1) }")
_M_IMPOSSIBLE = (
    "module m;\n\npublic forall<T> fn impossible(@T -> @T)\n"
    "  requires(false)\n  ensures(true)\n  effects(pure)\n{\n  @T.0\n}\n")
_REPRO_FALSE_REQUIRES = "import m(impossible);\n\n" + _fn(
    "public fn calls_generic(@Int -> @Int)", "impossible(@Int.0)")


@dataclass(frozen=True)
class Repro:
    files: dict[str, str]
    expect: Callable[[Path], None]


def _runs(fn: str, args: list[int] | None = None, *,
          value: object = None, stdout: str | None = None
          ) -> Callable[[Path], None]:
    def expect(path: Path) -> None:
        verified = pipeline.verify(path)
        assert verified.ok, [d.format() for d in verified.diagnostics]
        ran = pipeline.run(path, fn, args or [])
        assert ran.ok, (ran.stderr, ran.trap)
        if stdout is not None:
            assert ran.stdout == stdout, ran.stdout
        if value is not None:
            assert ran.value == value, ran.value
    return expect


def _verify_refuses_at(code: str, needle: str) -> Callable[[Path], None]:
    def expect(path: Path) -> None:
        line, column = _position(path.read_text(encoding="utf-8"), needle)
        verified = pipeline.verify(path)
        found = [d for d in verified.errors if d.error_code == code]
        assert found, [d.format() for d in verified.diagnostics]
        where = [(d.location.line, d.location.column) for d in found]
        assert (line, column) in where, where
    return expect


REPROS: dict[str, Repro] = {
    # The issue's two programs.
    "ord_constraint_at_bool": Repro(
        {"main.vera": _REPRO_ORD},
        _refused_at_call("E613", "lt(true, false)")),
    "eq_constraint_at_array": Repro(
        {"main.vera": _REPRO_EQ},
        _refused_at_call("E613", "same([1], [1])")),
    "state_cell_at_string": Repro(
        {"main.vera": _REPRO_CELL},
        _refused_at_call("E607", 'f("abc")')),
    # The handler state declaration a cell diverges from at an
    # instantiation (the check-implies-compile sweep's line).
    "handler_state_declaration_at_instantiation": Repro(
        {"main.vera": _REPRO_E533},
        _refused_at_call("E533", "sneak(@Float64.0)")),
    # #1680: a `Map` with an `Array` key.
    "1680_map_with_array_key": Repro(
        {"main.vera": _REPRO_MAP_ARRAY_KEY},
        _refused_at_call("E135", "Map<Array<Int>, Int>", 0)),
    # #1769: a generic callee's row, instantiated, fits the handler.
    "1769_instantiated_row_fits": Repro(
        {"main.vera": _REPRO_ROW}, _runs("f", [3], value=0)),
    # #1468: a false `requires` on a generic callee behind a module
    # boundary is refuted at the call, as on a monomorphic one.
    "1468_false_requires_on_generic_callee": Repro(
        {"m.vera": _M_IMPOSSIBLE, "main.vera": _REPRO_FALSE_REQUIRES},
        _verify_refuses_at("E501", "impossible(@Int.0)")),
}


@pytest.mark.parametrize("name", sorted(REPROS))
def test_repro_instance(name: str, tmp_path: Path) -> None:
    repro = REPROS[name]
    repro.expect(pipeline.write_tree(tmp_path, repro.files))


# =====================================================================
# The class matrix: judgment x position x verdict
# =====================================================================
#
# A judgment's generic is declared in the entry file (in module `m` for the
# module position), and the type argument is fixed by the call the position
# names.  The ROOT call -- the one written in a non-generic body, whose
# arguments fix the type -- is where an unsatisfied pair is refused.


@dataclass(frozen=True)
class Judgment:
    code: str
    generic: str            # the generic, named `g`, over its variable `T`
    nested: str             # the same over `@Option<T>`, named `g`
    ret: str                # the type a call of `g` returns
    sat: str                # an argument the judgment accepts
    unsat: str              # an argument it refuses
    effects: str = "pure"   # the row the caller declares
    handler: str = ""       # a handler the call is written inside
    #: A position whose root call an earlier rule refuses, with its code.
    refused_first: tuple[tuple[str, str], ...] = ()


_STATE_INT = ("handle[State<Int>](@Int = 0) { get(@Unit) -> { resume(@Int.0) }, "
              "put(@Int) -> { resume(()) } } in { ")

JUDGMENTS: dict[str, Judgment] = {
    "ability": Judgment(
        "E613",
        _fn("public forall<T where Eq<T>> fn g(@T -> @Bool)", "@T.0 == @T.0"),
        _fn("public forall<T where Eq<T>> fn g(@Option<T> -> @Bool)",
            "@Option<T>.0 == @Option<T>.0"),
        "Bool", "1", "[1]"),
    "cell": Judgment(
        "E607",
        _fn("public forall<T> fn g(@T -> @Int)",
            "handle[State<T>](@T = @T.0) {\n    get(@Unit) -> { resume(@T.0) },\n"
            "    put(@T) -> { resume(()) }\n  } in {\n    1\n  }"),
        _fn("public forall<T> fn g(@Option<T> -> @Int)",
            "match @Option<T>.0 {\n    Some(@T) -> handle[State<T>](@T = @T.0) {\n"
            "      get(@Unit) -> { resume(@T.0) },\n"
            "      put(@T) -> { resume(()) }\n    } in {\n      1\n    },\n"
            "    None -> 0\n  }"),
        "Int", "5", '"abc"'),
    "collection_key": Judgment(
        "E135",
        _fn("public forall<T> fn g(@T -> @Int)",
            "nat_to_int(map_size(map_insert(map_new(), @T.0, 1)))"),
        _fn("public forall<T> fn g(@Option<T> -> @Int)",
            "match @Option<T>.0 {\n    Some(@T) -> nat_to_int(map_size(map_insert("
            "map_new(), @T.0, 1))),\n    None -> 0\n  }"),
        "Int", "5", "[1]"),
    "effect_row": Judgment(
        "E125",
        _fn("public forall<T> fn g(@T -> @T)", "get(())", effects="<State<T>>"),
        _fn("public forall<T> fn g(@Option<T> -> @T)", "get(())",
            effects="<State<T>>"),
        "Int", "1", "true", handler=_STATE_INT),
    # The cell's twin: an `Exn<T>` payload at a type no tag throws.  Through
    # another generic, the one between reads its `Unit` argument, which E206
    # refuses at the root call first.
    "payload": Judgment(
        "E612",
        _fn("public forall<T> fn g(@T -> @Int)",
            "handle[Exn<T>] {\n    throw(@T) -> { 0 }\n  } in {\n    1\n  }"),
        _fn("public forall<T> fn g(@Option<T> -> @Int)",
            "handle[Exn<T>] {\n    throw(@T) -> { 0 }\n  } in {\n    1\n  }"),
        "Int", "5", "()", refused_first=(("through_generic", "E206"),)),
}

POSITIONS = ("direct", "through_generic", "through_closure", "through_module",
             "nested_in_data")


def _matrix_program(judgment: Judgment, position: str, arg: str
                    ) -> tuple[dict[str, str], int, int]:
    """The program, and the (line, column) of the root call."""
    generic = judgment.nested if position == "nested_in_data" else judgment.generic
    call_arg = f"Some({arg})" if position == "nested_in_data" else arg
    ret = judgment.ret if judgment.code != "E125" or arg == judgment.sat else "Bool"
    open_h, close_h = (judgment.handler, " }") if judgment.handler else ("", "")
    caller_effects = "pure"
    decls = ""
    call = f"g({call_arg})"
    if position == "through_generic":
        row = "<State<U>>" if judgment.code == "E125" else "pure"
        ret_u = "U" if judgment.code == "E125" else judgment.ret
        decls = _fn(f"private forall<U> fn outer(@U -> @{ret_u})", "g(@U.0)",
                    effects=row) + "\n"
        call = f"outer({call_arg})"
    if position == "through_closure":
        # The closure declares the handler's row, so what an unsatisfied
        # pair is refused for is the generic's row at its instantiation.
        inner_row = "<State<Int>>" if judgment.code == "E125" else "pure"
        body = (f"{open_h}apply_fn(fn(@Unit -> @{ret}) effects({inner_row}) "
                f"{{ {call} }}, ()){close_h}")
    else:
        body = f"{open_h}{call}{close_h}"
    entry = ""
    files: dict[str, str] = {}
    if position == "through_module":
        files["m.vera"] = "module m;\n\n" + generic
        entry = "import m(g);\n\n"
    else:
        decls = generic + "\n" + decls
    main = _fn(f"public fn main(@Unit -> @{ret})", body, effects=caller_effects)
    text = entry + decls + main
    files["main.vera"] = text
    line, column = _position(text, call)
    return files, line, column


MATRIX = [
    (j, p, v) for j in JUDGMENTS for p in POSITIONS for v in ("sat", "unsat")
]


#: At 94cef528 every unsatisfied ability, cell, key and payload pair passed
#: check (code generation refused it, or compiled an invalid module), and
#: every satisfied effect-row pair was refused (E125, #1769).
#:
#: Each satisfied pair's obligations, (kind/status, count), as `vera verify`
#: recorded them at 94cef528: the negative space, which the judgments leave
#: as it was.  The effect-row pairs, refused there, record what the other
#: judgments' pairs do.
_SAT_OBLIGATIONS: dict[str, tuple[tuple[str, int], ...]] = {
    "ability-direct": (("ensures/verified", 2), ("requires/verified", 2)),
    "ability-nested_in_data": (("ensures/verified", 2), ("requires/verified", 2)),
    "ability-through_closure": (("ensures/verified", 2), ("requires/verified", 2)),
    "ability-through_generic": (("ensures/verified", 3), ("requires/verified", 3)),
    "ability-through_module": (("ensures/verified", 2), ("requires/verified", 2)),
    "cell-direct": (("ensures/verified", 2), ("requires/verified", 2)),
    "cell-nested_in_data": (("ensures/verified", 2), ("requires/verified", 2)),
    "cell-through_closure": (("ensures/verified", 2), ("requires/verified", 2)),
    "cell-through_generic": (("ensures/verified", 3), ("requires/verified", 3)),
    "cell-through_module": (("ensures/verified", 2), ("requires/verified", 2)),
    "collection_key-direct": (("ensures/verified", 2), ("nat_bind/tier3", 1), ("requires/verified", 2)),
    "collection_key-nested_in_data": (("ensures/verified", 2), ("nat_bind/tier3", 1), ("requires/verified", 2)),
    "collection_key-through_closure": (("ensures/verified", 2), ("nat_bind/tier3", 1), ("requires/verified", 2)),
    "collection_key-through_generic": (("ensures/verified", 3), ("nat_bind/tier3", 1), ("requires/verified", 3)),
    "collection_key-through_module": (("ensures/verified", 2), ("nat_bind/tier3", 1), ("requires/verified", 2)),
    "effect_row-direct": (("ensures/verified", 2), ("requires/verified", 2)),
    "effect_row-nested_in_data": (("ensures/verified", 2), ("requires/verified", 2)),
    "effect_row-through_closure": (("ensures/verified", 2), ("requires/verified", 2)),
    "effect_row-through_generic": (("ensures/verified", 3), ("requires/verified", 3)),
    "effect_row-through_module": (("ensures/verified", 2), ("requires/verified", 2)),
    "payload-direct": (("ensures/verified", 2), ("requires/verified", 2)),
    "payload-nested_in_data": (("ensures/verified", 2), ("requires/verified", 2)),
    "payload-through_closure": (("ensures/verified", 2), ("requires/verified", 2)),
    "payload-through_generic": (("ensures/verified", 3), ("requires/verified", 3)),
    "payload-through_module": (("ensures/verified", 2), ("requires/verified", 2)),
}


@pytest.mark.parametrize(("judgment", "position", "verdict"), [
    pytest.param(j, p, v, id=f"{j}-{p}-{v}") for j, p, v in MATRIX
])
def test_instantiation_judgment(judgment: str, position: str, verdict: str,
                                tmp_path: Path) -> None:
    j = JUDGMENTS[judgment]
    arg = j.sat if verdict == "sat" else j.unsat
    files, line, column = _matrix_program(j, position, arg)
    path = pipeline.write_tree(tmp_path, files)
    if verdict == "unsat":
        _refused_at(path, dict(j.refused_first).get(position, j.code),
                    line, column)
        return
    checked = pipeline.check(path)
    assert checked.ok, [d.format() for d in checked.diagnostics]
    verified = pipeline.verify(path)
    assert verified.ok, [d.format() for d in verified.diagnostics]
    counts: dict[str, int] = {}
    for obligation in verified.obligations:
        key = f"{obligation.kind}/{obligation.status}"
        counts[key] = counts.get(key, 0) + 1
    assert tuple(sorted(counts.items())) == _SAT_OBLIGATIONS[
        f"{judgment}-{position}"]
    ran = pipeline.run(path, "main")
    assert ran.ok, (ran.stderr, ran.trap)


# =====================================================================
# A call site's precondition, for every callee (#1468)
# =====================================================================
#
# A generic callee's contract is its clone's at the call's instantiation
# (the typed program's instance of the call), so the call site judges it as
# it judges a monomorphic callee's: each precondition shape records the
# same status and code whatever the callee.  At 94cef528 the generic and
# the imported generic demoted every shape (E532), the provable and the
# false alike; the satisfiable-but-unprovable row is the control that keeps
# a fix from turning every unproven precondition into a refusal.

_CALLEE_SHAPES = ("mono", "forall", "where", "imported")

#: Each precondition, the argument the call passes, and the call site's
#: records: (status, code).
_PRECONDITIONS: dict[str, tuple[str, str, list[tuple[str, str]]]] = {
    "false": ("false", "5", [("violated", "E501")]),
    "refutable": ("@Int.0 > 10", "3", [("violated", "E501")]),
    # A call that returns an array, which has no known value even at `5`
    # (spec §6.4.2), so the precondition holds and is not proved; no built-in in it has a precondition of its own (an
    # `array_range` stand-in did until its size bound, #1502).
    "satisfiable_unprovable": (
        "array_length(string_chars(int_to_string(@Int.0))) > 0", "5",
        [("tier3", "E532")]),
    # A discharged precondition is its row's record since #1695.
    "provable": ("@Int.0 > 0", "5", [("verified", "")]),
}


#: A generic callee whose precondition the verifier cannot state: the call
#: demotes (`E532`), and its record names the precondition as the generic
#: writes it, the clause the clone's prologue check is emitted for, so the
#: record and the check pair (`vera verify` reconciles them).
_UNDECIDED_GENERIC_PRE = (
    _fn("private forall<T> fn first_len(@Array<T> -> @Nat)",
        "array_length(@Array<T>.0)").replace(
        "requires(true)",
        "requires(string_length(int_to_string(array_length(@Array<T>.0))) > 0)",
        1)
    + "\n" + _fn("public fn main(@Unit -> @Nat)", "first_len([1, 2])"))


def test_a_generic_calls_demoted_precondition_pairs_with_its_check(
        tmp_path: Path) -> None:
    path = pipeline.write_tree(tmp_path, {"main.vera": _UNDECIDED_GENERIC_PRE})
    verified = pipeline.verify(path, reconcile=True)
    assert [(o.status, o.error_code) for o in verified.obligations
            if o.kind == "call_pre"] == [("tier3", "E532")]
    assert verified.ok, [d.format() for d in verified.diagnostics]


def _callee_program(shape: str, pre: str, arg: str) -> dict[str, str]:
    callee = _fn(
        "private fn c(@Int -> @Int)" if shape in ("mono", "where")
        else "private forall<T> fn c(@T, @Int -> @Int)", "@Int.0"
    ).replace("requires(true)", f"requires({pre})", 1)
    call = f"c({arg})" if shape in ("mono", "where") else f"c(true, {arg})"
    main = _fn("public fn main(@Unit -> @Int)", call)
    if shape == "where":
        helper = callee.replace("private fn c", "fn c").replace("\n", "\n  ")
        return {"main.vera": main.rstrip("\n") + "\nwhere {\n  "
                + helper.rstrip() + "\n}\n"}
    if shape == "imported":
        return {"m.vera": "module m;\n\n" + callee.replace("private", "public"),
                "main.vera": "import m(c);\n\n" + main}
    return {"main.vera": callee + "\n" + main}


@pytest.mark.parametrize("shape", _CALLEE_SHAPES)
@pytest.mark.parametrize("precondition", list(_PRECONDITIONS))
def test_a_call_sites_precondition_is_judged_alike_for_every_callee(
        shape: str, precondition: str, tmp_path: Path) -> None:
    pre, arg, records = _PRECONDITIONS[precondition]
    path = pipeline.write_tree(tmp_path, _callee_program(shape, pre, arg))
    verified = pipeline.verify(path)
    assert [(o.status, o.error_code) for o in verified.obligations
            if o.kind == "call_pre"] == records, [
        d.format() for d in verified.diagnostics]


# =====================================================================
# A Map or Set with an Array or zero-size component, as written (#1680)
# =====================================================================
#
# A component that holds no type parameter is judged where it is written:
# a written type at the type (E135, the zero-size rule's Array sibling), an
# operation whose component only inference gives at the call.  Each refused
# shape has its nearest neighbour the check accepts beside it, which checks,
# verifies and records what it did at 94cef528.

_MAP_SIZE = "nat_to_int(map_size(@{T}.0))"
_SET_SIZE = "nat_to_int(set_size(@{T}.0))"


def _written(ty: str, size: str) -> str:
    return _fn("public fn main(@Unit -> @Int)",
               f"let @{ty} = {ty.split('<')[0].lower()}_new();\n  "
               + size.replace("{T}", ty))


#: (refused program, the needle E135 is reported at, the neighbour).
COMPONENTS: dict[str, tuple[str, str, str]] = {
    "written_map_key": (
        _written("Map<Array<Int>, Int>", _MAP_SIZE), "Map<Array<Int>, Int>",
        _written("Map<String, Int>", _MAP_SIZE)),
    "written_map_value": (
        _written("Map<String, Array<Int>>", _MAP_SIZE),
        "Map<String, Array<Int>>",
        _written("Map<String, Option<Array<Int>>>", _MAP_SIZE)),
    "written_set_element": (
        _written("Set<Array<Int>>", _SET_SIZE), "Set<Array<Int>>",
        _written("Set<String>", _SET_SIZE)),
    "inferred_map_key": (
        _fn("public fn main(@Unit -> @Int)",
            "nat_to_int(map_size(map_insert(map_new(), [1, 2], 5)))"),
        "map_insert(",
        _fn("public fn main(@Unit -> @Int)",
            "nat_to_int(map_size(map_insert(map_new(), show([1, 2]), 5)))")),
    "inferred_map_value": (
        _fn("public fn main(@Unit -> @Int)",
            'nat_to_int(map_size(map_insert(map_new(), "k", [1, 2])))'),
        "map_insert(",
        _fn("public fn main(@Unit -> @Int)",
            'nat_to_int(map_size(map_insert(map_new(), "k", Some([1, 2]))))')),
    "inferred_set_element": (
        _fn("public fn main(@Unit -> @Int)",
            "nat_to_int(set_size(set_add(set_new(), [1, 2])))"),
        "set_add(",
        _fn("public fn main(@Unit -> @Int)",
            "nat_to_int(set_size(set_add(set_new(), show([1, 2]))))")),
    "inferred_zero_size_value": (
        _fn("public fn main(@Unit -> @Int)",
            'nat_to_int(map_size(map_insert(map_new(), "k", ())))'),
        "map_insert(",
        _fn("public fn main(@Unit -> @Int)",
            'nat_to_int(map_size(map_insert(map_new(), "k", Some(()))))')),
}

#: Each neighbour's obligations at 94cef528, (kind/status, count).
_NEIGHBOUR_OBLIGATIONS: dict[str, tuple[tuple[str, int], ...]] = {
    # The `nat_bind` is `map_size`'s or `set_size`'s result narrowed at
    # `nat_to_int`: a stand-in container's size is non-negative (#1696's
    # rule), where a `Map` or `Set` value the solver has no term for (a zero
    # size value, an `Option` of an array) leaves the size undecided.
    "inferred_map_key": (("ensures/verified", 1), ("nat_bind/verified", 1), ("requires/verified", 1)),
    "inferred_map_value": (("ensures/verified", 1), ("nat_bind/tier3", 1), ("requires/verified", 1)),
    "inferred_set_element": (("ensures/verified", 1), ("nat_bind/verified", 1), ("requires/verified", 1)),
    "inferred_zero_size_value": (("ensures/verified", 1), ("nat_bind/tier3", 1), ("requires/verified", 1)),
    "written_map_key": (("ensures/verified", 1), ("nat_bind/verified", 1), ("requires/verified", 1)),
    "written_map_value": (("ensures/verified", 1), ("nat_bind/tier3", 1), ("requires/verified", 1)),
    "written_set_element": (("ensures/verified", 1), ("nat_bind/verified", 1), ("requires/verified", 1)),
}


@pytest.mark.parametrize("name", sorted(COMPONENTS))
def test_a_component_no_operation_lowers_is_refused_as_written(
        name: str, tmp_path: Path) -> None:
    source, needle, _ = COMPONENTS[name]
    path = pipeline.write_tree(tmp_path, {"main.vera": source})
    _refused_at_call("E135", needle, 0)(path)


@pytest.mark.parametrize("name", sorted(COMPONENTS))
def test_the_nearest_component_neighbour_is_accepted(
        name: str, tmp_path: Path) -> None:
    neighbour = COMPONENTS[name][2]
    path = pipeline.write_tree(tmp_path, {"main.vera": neighbour})
    checked = pipeline.check(path)
    assert checked.ok, [d.format() for d in checked.diagnostics]
    verified = pipeline.verify(path)
    assert verified.ok, [d.format() for d in verified.diagnostics]
    counts: dict[str, int] = {}
    for obligation in verified.obligations:
        key = f"{obligation.kind}/{obligation.status}"
        counts[key] = counts.get(key, 0) + 1
    assert tuple(sorted(counts.items())) == _NEIGHBOUR_OBLIGATIONS[name]
    ran = pipeline.run(path, "main")
    assert ran.ok, (ran.stderr, ran.trap)


# =====================================================================
# Each judgment's fix, applied as written, clears it
# =====================================================================

_REPLACE = re.compile(r"replace '(.+?)' with '(.+?)'")


def _fix_cases() -> dict[str, tuple[dict[str, str], str]]:
    """Every refused program here whose refusal is a judgment this change
    makes, with its code."""
    cases: dict[str, tuple[dict[str, str], str]] = {}
    for j, p, v in MATRIX:
        judgment = JUDGMENTS[j]
        if (v == "unsat" and j != "effect_row"
                and p not in dict(judgment.refused_first)):
            cases[f"{j}-{p}"] = (
                _matrix_program(judgment, p, judgment.unsat)[0],
                judgment.code)
    for name, code in (("ord_constraint_at_bool", "E613"),
                       ("eq_constraint_at_array", "E613"),
                       ("state_cell_at_string", "E607"),
                       ("handler_state_declaration_at_instantiation",
                        "E533")):
        cases[name] = (REPROS[name].files, code)
    for name, (source, _, _) in COMPONENTS.items():
        cases[name] = ({"main.vera": source}, "E135")
    return cases


FIX_CASES = _fix_cases()


@pytest.mark.parametrize("name", sorted(FIX_CASES))
def test_the_fix_applied_as_written_checks_clean(
        name: str, tmp_path: Path) -> None:
    """The diagnostic's fix is a replacement in the reported program, and
    the program it makes checks with no diagnostic of the code."""
    files, code = FIX_CASES[name]
    checked = pipeline.check(pipeline.write_tree(tmp_path / "before", files))
    found = [d for d in checked.errors if d.error_code == code]
    assert found, [d.format() for d in checked.diagnostics]
    match = _REPLACE.search(found[0].fix)
    assert match is not None, found[0].fix
    old, new = match.groups()
    fixed = {path: text.replace(old, new) for path, text in files.items()}
    assert fixed != files, (old, new)
    after = pipeline.check(pipeline.write_tree(tmp_path / "after", fixed))
    assert after.ok and code not in _codes(after.diagnostics), [
        d.format() for d in after.diagnostics]


# =====================================================================
# Node identity: the key the typed program's tables are keyed by
# =====================================================================
#
# A span cannot tell a clone's node from its template's (a clone keeps the
# template's spans), so the tables are keyed by a node's identity, which
# the parser's transform gives every node once and the link step keeps.

_ROOT = Path(__file__).resolve().parents[1]
_CORPUS = parseable(sorted((_ROOT / "examples").glob("*.vera")) + sorted(
    (_ROOT / "tests" / "conformance").glob("*.vera")))


def _nodes(root: object) -> list[ast.Node]:
    """Every node object under *root*, each once."""
    from dataclasses import fields as dc_fields

    seen: set[int] = set()
    found: list[ast.Node] = []
    stack: list[object] = [root]
    while stack:
        node = stack.pop()
        if isinstance(node, ast.Node):
            if id(node) in seen:
                continue
            seen.add(id(node))
            found.append(node)
            stack.extend(getattr(node, f.name) for f in dc_fields(node)
                         if f.name != "span")
        elif isinstance(node, tuple):
            stack.extend(node)
    return found


@pytest.mark.parametrize("path", _CORPUS, ids=lambda p: p.name)
def test_every_node_has_one_identity(path: Path) -> None:
    """Every node a corpus program parses to has an identity, and no two
    node objects share one."""
    nodes = _nodes(pipeline.parse(path).program)
    assert nodes
    assert all(node.node_id is not None for node in nodes), [
        type(n).__name__ for n in nodes if n.node_id is None][:5]
    ids = [node.node_id for node in nodes]
    assert len(ids) == len(set(ids))


@pytest.mark.parametrize("path", _CORPUS, ids=lambda p: p.name)
def test_the_link_keeps_every_identity(path: Path) -> None:
    """The linked program, its modules and its prelude hold only numbered
    nodes, and a node the link step rebuilt keeps the identity of the node
    it was rebuilt from, so the checker's table answers for it."""
    from vera.binding import link_program, source_twins

    checked = pipeline.check(path)
    if not checked.ok:
        pytest.skip("a library module or a negative fixture: no link")
    resolved = list(checked.resolved or ())
    linked = link_program(checked.program, resolved)
    twins = source_twins(checked.program, linked.program)
    for mod, lmod in zip(resolved, linked.modules, strict=True):
        source_twins(mod.program, lmod.program, twins)
    for root in (linked.program, *(m.program for m in linked.modules),
                 linked.prelude):
        for node in _nodes(root):
            assert node.node_id is not None, type(node).__name__
            twin = twins.get(id(node))
            if twin is not None:
                assert node.node_id == twin.node_id, type(node).__name__


def test_identity_is_not_serialised() -> None:
    """`vera ast --json` and `vera parse`'s tree carry no identity: it is a
    position, as a span is, not part of what the program says."""
    program = pipeline.parse(_CORPUS[0]).program
    assert "node_id" not in json.dumps(program.to_dict())
    assert "node_id" not in program.pretty()
    rebuilt = replace(program)
    assert rebuilt == program and rebuilt.node_id == program.node_id


# =====================================================================
# The checker's tables by identity
# =====================================================================
#
# The check types every node of the entry file, of each module it reaches
# and of the prelude (whose bodies it now checks, in the prelude's own
# namespace), and records each generic call's instantiation, all keyed by
# node identity.


def _checked_corpus_program(path: Path) -> pipeline.Checked:
    checked = pipeline.check(path)
    if not checked.ok:
        pytest.skip("a library module or a negative fixture: refused at check")
    return checked


def _roots(checked: pipeline.Checked) -> list[object]:
    return [checked.program, *(m.program for m in checked.resolved or ()),
            checked.artifacts.prelude]


@pytest.mark.parametrize("path", _CORPUS, ids=lambda p: p.name)
def test_the_prelude_a_program_binds_checks_clean(path: Path) -> None:
    """The prelude bodies a program is compiled with check in their own
    namespace with no diagnostic of any severity: one there would be a
    defect of the compiler's own source."""
    from vera.checker.core import TypeChecker, check_prelude_bodies

    arts = _checked_corpus_program(path).artifacts
    assert arts.prelude
    checker = TypeChecker()
    checker._bound_prelude = (arts.prelude, arts.prelude_source)
    checker.node_semantic_types, checker.node_target_types = {}, {}
    checker.instantiations = {}
    assert [d.format() for d in check_prelude_bodies(checker)] == []
    assert checker.node_semantic_types


@pytest.mark.parametrize("path", _CORPUS, ids=lambda p: p.name)
def test_every_expression_is_typed_by_its_identity(path: Path) -> None:
    """Every expression of a checked program, its modules and its prelude
    has the checker's type in the table keyed by node identity."""
    checked = _checked_corpus_program(path)
    table = checked.artifacts.node_semantic_types
    untyped = [type(node).__name__ for root in _roots(checked)
               for node in _nodes(root)
               if isinstance(node, ast.Expr) and node.node_id not in table]
    assert untyped == []


@pytest.mark.parametrize("path", _CORPUS, ids=lambda p: p.name)
def test_the_identity_tables_hold_what_the_span_tables_hold(path: Path) -> None:
    """Every type and target the check records by span it records by node
    identity too: for each expression of the entry file whose span no other
    node shares, the two tables give the same answer.  A recording site that
    writes only the span table (the constructor-field gap fill of #1503 did)
    leaves its node unanswered for the verifier and code generation, which
    read only the identity tables."""
    checked = _checked_corpus_program(path)
    arts = checked.artifacts
    by_span: dict[object, list[ast.Node]] = {}
    for node in _nodes(checked.program):
        if isinstance(node, ast.Expr) and node.span is not None:
            by_span.setdefault(ast.span_key(node), []).append(node)
    for key, nodes in by_span.items():
        if len(nodes) != 1:
            continue
        (node,) = nodes
        for spans, ids in ((arts.expr_semantic_types, arts.node_semantic_types),
                           (arts.expr_target_types, arts.node_target_types)):
            if key in spans:
                assert ids.get(node.node_id) == spans[key], (
                    ast.format_expr(node), key)


@pytest.mark.parametrize("path", _CORPUS, ids=lambda p: p.name)
def test_every_generic_call_records_its_instantiation(path: Path) -> None:
    """Every call the binding binds to a generic declaration has the
    instantiation the check inferred there, naming that declaration by its
    link name; a built-in's call records none."""
    from vera.binding import BUILTIN

    checked = _checked_corpus_program(path)
    arts = checked.artifacts
    assert arts.binding is not None
    for root in _roots(checked):
        for node in _nodes(root):
            if not isinstance(node, (ast.FnCall, ast.ModuleCall)):
                continue
            ident = arts.binding.of(node)
            record = arts.instantiations.get(node.node_id)
            if ident is None or ident.owner == BUILTIN:
                assert record is None, node
                continue
            decl = arts.binding.decls.get(ident)
            if decl is not None and decl.forall_vars:
                assert record is not None, ast.format_expr(node)
                assert record.callee == ident.link_name


# =====================================================================
# The typed program: every instance built once, every clone node typed
# =====================================================================


@pytest.mark.parametrize("path", _CORPUS, ids=lambda p: p.name)
def test_every_expression_of_every_clone_is_typed(path: Path) -> None:
    """Every expression of every clone the typed program builds has a type
    of its own, under its own identity, its template's under the instance's
    substitution (no type variable the instance binds is left in it), and
    every generic call a clone compiles names the instance it calls, which
    is built."""
    from vera.typed import build
    from vera.types import AdtType, FunctionType, RefinedType, TypeVar

    def variables(ty: object) -> set[str]:
        if isinstance(ty, TypeVar):
            return {ty.name}
        if isinstance(ty, RefinedType):
            return variables(ty.base)
        if isinstance(ty, AdtType):
            return set().union(*(variables(a) for a in ty.type_args))
        if isinstance(ty, FunctionType):
            return set().union(variables(ty.return_type),
                               *(variables(p) for p in ty.params))
        return set()

    checked = _checked_corpus_program(path)
    typed = build(checked.program, list(checked.resolved or ()),
                  checked.artifacts)
    recorded = checked.artifacts.instantiations
    template_ids = {node.node_id for root in _roots(checked)
                    for node in _nodes(root)}
    for inst in typed.instances:
        assert inst.clone is not None and inst.clone.name == inst.name
        for node in inst.compiled_nodes():
            assert node.node_id not in template_ids, inst.name
            if isinstance(node, ast.Expr):
                ty = typed.semantic_type(node)
                assert ty is not None, (inst.name, ast.format_expr(node))
                assert not variables(ty) & set(inst.sigma), (
                    inst.name, ast.format_expr(node), ty)
            if (isinstance(node, (ast.FnCall, ast.ModuleCall))
                    and typed.origin.get(node.node_id) in recorded):
                callee = typed.call_target(node)
                assert callee is not None and callee.clone is not None, (
                    inst.name, ast.format_expr(node))


# =====================================================================
# A recorded instance holds what its call's arguments fix
# =====================================================================
#
# Code generation compiles each generic call against the instance the
# check's record of it fixes.  A record that holds less than the call's
# arguments fix -- an empty array literal's unknown element bound first, a
# type variable taken for the callee's own because it is spelled like one
# -- builds the instance at the phantom type, and the call runs against the
# wrong clone.  The oracle derives each call's instance on its own: it
# matches the callee's declared parameter types against the checked types
# of the call's own arguments, and every position an argument fixes must be
# the instance's.

_INTEGERS = frozenset({"Int", "Nat", "Byte"})


def _bare_type(ty: object) -> object:
    from vera.types import RefinedType

    while isinstance(ty, RefinedType):
        ty = ty.base
    return ty


def _fixed_by(pattern: object, actual: object, variables: frozenset[str],
              out: dict[str, list[object]]) -> None:
    """Add to *out* the type *actual* holds at each position where
    *pattern* holds one of *variables*."""
    from vera.types import AdtType, FunctionType, TypeVar

    pattern, actual = _bare_type(pattern), _bare_type(actual)
    if isinstance(pattern, TypeVar) and pattern.name in variables:
        out.setdefault(pattern.name, []).append(actual)
    elif (isinstance(pattern, AdtType) and isinstance(actual, AdtType)
          and pattern.name == actual.name
          and len(pattern.type_args) == len(actual.type_args)):
        for p, a in zip(pattern.type_args, actual.type_args, strict=True):
            _fixed_by(p, a, variables, out)
    elif (isinstance(pattern, FunctionType) and isinstance(actual, FunctionType)
          and len(pattern.params) == len(actual.params)):
        for p, a in zip(pattern.params, actual.params, strict=True):
            _fixed_by(p, a, variables, out)
        _fixed_by(pattern.return_type, actual.return_type, variables, out)


def _agrees(fixed: object, built: object) -> bool:
    """Whether *built*, an instance's type argument, holds *fixed* at every
    position *fixed* determines: a type variable or an unknown there
    determines nothing, and the integer types are one (a literal's type is
    its context's)."""
    from vera.types import (
        AdtType,
        FunctionType,
        PrimitiveType,
        TypeVar,
        UnknownType,
    )

    fixed, built = _bare_type(fixed), _bare_type(built)
    if isinstance(fixed, (TypeVar, UnknownType)):
        return True
    if isinstance(fixed, PrimitiveType) and isinstance(built, PrimitiveType):
        return (fixed.name == built.name
                or {fixed.name, built.name} <= _INTEGERS)
    if isinstance(fixed, AdtType) and isinstance(built, AdtType):
        return (fixed.name == built.name
                and len(fixed.type_args) == len(built.type_args)
                and all(_agrees(f, b) for f, b in zip(
                    fixed.type_args, built.type_args, strict=True)))
    if isinstance(fixed, FunctionType) and isinstance(built, FunctionType):
        return (len(fixed.params) == len(built.params)
                and all(_agrees(f, b) for f, b in zip(
                    fixed.params, built.params, strict=True))
                and _agrees(fixed.return_type, built.return_type))
    return False


def _disagreements(checked: pipeline.Checked) -> list[str]:
    """Each generic call the typed program compiles whose instance does not
    hold what the call's own arguments fix."""
    from dataclasses import replace as dc_replace

    from vera.naming import resolve_type_expr

    typed = checked.typed
    linked = typed.linked

    def variables(key: str) -> frozenset[str]:
        names: set[str] = set()
        template = typed.templates.get(key)
        while template is not None:
            names.update(template.decl.forall_vars or ())
            template = (typed.templates.get(template.ancestor)
                        if template.ancestor else None)
        return frozenset(names)

    nodes = [node for root in (linked.program,
                               *(m.program for m in linked.modules),
                               linked.prelude)
             for node in _nodes(root)]
    nodes.extend(node for inst in typed.instances
                 for node in inst.compiled_nodes())
    found: list[str] = []
    for node in nodes:
        if not isinstance(node, (ast.FnCall, ast.ModuleCall)):
            continue
        callee = typed.call_target(node)
        if callee is None:
            continue
        scope = variables(callee.key)
        env = dc_replace(checked.artifacts.alias_env, type_params=scope)
        fixed: dict[str, list[object]] = {}
        decl = typed.templates[callee.key].decl
        for te, arg in zip(decl.params, node.args, strict=True):
            actual = typed.semantic_type(arg)
            if actual is not None:
                _fixed_by(resolve_type_expr(te, env), actual, scope, fixed)
        for var, types in fixed.items():
            built = callee.sigma.get(var)
            found.extend(
                f"{ast.format_expr(node)} -> {callee.name}: {var} = {built}, "
                f"where an argument fixes {ty}"
                for ty in types if built is None or not _agrees(ty, built))
    return found


def _holds_unknown(ty: object) -> bool:
    from vera.types import AdtType, FunctionType, RefinedType, UnknownType

    if isinstance(ty, UnknownType):
        return True
    if isinstance(ty, RefinedType):
        return _holds_unknown(ty.base)
    if isinstance(ty, AdtType):
        return any(_holds_unknown(a) for a in ty.type_args)
    if isinstance(ty, FunctionType):
        return (_holds_unknown(ty.return_type)
                or any(_holds_unknown(p) for p in ty.params))
    return False


def _unknown_records(checked: pipeline.Checked) -> list[str]:
    return [f"{record.callee}: {var} = {ty}"
            for record in checked.artifacts.instantiations.values()
            for var, ty in record.mapping.items() if _holds_unknown(ty)]


@pytest.mark.parametrize("path", _CORPUS, ids=lambda p: p.name)
def test_every_instance_holds_what_its_calls_arguments_fix(path: Path) -> None:
    """Every generic call of a corpus program is compiled against an
    instance that holds, at each position, what the call's own arguments
    fix there: the instance derived again, from the argument types alone."""
    assert _disagreements(_checked_corpus_program(path)) == []


@pytest.mark.parametrize("path", _CORPUS, ids=lambda p: p.name)
def test_no_recorded_instantiation_holds_an_unknown(path: Path) -> None:
    """An unknown in an argument's type is a hole a later argument fills,
    never a binding: the typed program refuses one, so a record holding one
    would be a check-green program code generation cannot build."""
    assert _unknown_records(_checked_corpus_program(path)) == []


_BOX_DATA = "private data Box<T> {\n  MkBox(T)\n}\n\n"
_TAG_DATA = ("private data Color {\n  Red,\n  Green\n}\n\n"
             "private data Tag {\n  MkTag(String, Color)\n}\n\n")
_EQ_OR = _fn("private forall<T where Eq<T>> fn eq_or(@Array<T>, @T, @T -> @Bool)",
             "if array_length(@Array<T>.0) > 0 then {\n    false\n  } else {\n"
             "    @T.1 == @T.0\n  }") + "\n"
_PICK_FIRST = _fn("private forall<T> fn pick_first(@Array<T>, @T -> @T)",
                  "@T.0") + "\n"
_PICK_LAST = _fn("private forall<T> fn pick_last(@T, @Array<T> -> @T)",
                 "@T.0") + "\n"
_COUNT_IF = _fn("private forall<T> fn count_if(@Array<T>, "
                "@fn(T -> Bool) effects(pure) -> @Int)",
                "array_length(@Array<T>.0)") + "\n"
_SAME_AT = _fn("private forall<T where Eq<T>> fn same(@T, @T -> @Bool)",
               "@T.1 == @T.0") + "\n"
_EMPTY = _fn("private forall<T> fn empty(@Unit -> @Option<T>)", "None") + "\n"
_M_PICK_FIRST = "module m;\n\n" + _PICK_FIRST.replace("private", "public")
_TWIN_DATA = "private data Twin<T> {\n  MkTwin(Array<T>, Array<T>)\n}\n\n"
_NOTHING = _fn("private forall<T> fn nothing(@Unit -> @Option<T>)",
               "None") + "\n"
_IS_NONE = _fn("private forall<T where Eq<T>> fn is_none(@Option<T> -> @Bool)",
               "match @Option<T>.0 {\n    None -> true,\n"
               "    Some(@T) -> @T.0 == @T.0\n  }") + "\n"
_SECOND_HEAD = _fn(
    "private forall<T> fn second_head(@Twin<T> -> @Option<T>)",
    "match @Twin<T>.0 {\n    MkTwin(@Array<T>, @Array<T>) -> "
    "if array_length(@Array<T>.0) > 0 then {\n      Some(@Array<T>.0[0])\n"
    "    } else {\n      None\n    }\n  }") + "\n"


def _prints(expr: str) -> str:
    return _fn("public fn main(@Unit -> @Unit)",
               f'IO.print("\\({expr})\\n")', "<IO>")


@dataclass(frozen=True)
class Built:
    files: dict[str, str]
    #: The instance the call is compiled against, as the module names it.
    clone: str
    stdout: str


BUILT: dict[str, Built] = {
    # An empty array literal's element type is unknown; the argument beside
    # it fixes the variable (PR #1791 review).
    "empty_literal_beside_a_data_type": Built(
        {"main.vera": _BOX_DATA + _EQ_OR
         + _prints("eq_or([], MkBox(1), MkBox(1))")},
        "eq_or$Box_LInt_R", "true\n"),
    "empty_literal_beside_an_int": Built(
        {"main.vera": _PICK_FIRST + _prints("pick_first([], 5000000000)")},
        "pick_first$Int", "5000000000\n"),
    "empty_literal_after_an_int": Built(
        {"main.vera": _PICK_LAST + _prints("pick_last(5000000000, [])")},
        "pick_last$Int", "5000000000\n"),
    "empty_literal_to_a_module_generic": Built(
        {"m.vera": _M_PICK_FIRST,
         "main.vera": "import m(pick_first);\n\n"
         + _prints("pick_first([], 5000000000)")},
        "mod$m$pick_first$Int", "5000000000\n"),
    "empty_literal_beside_an_entry_data_type": Built(
        {"main.vera": _TAG_DATA + _PICK_FIRST + _fn(
            "public fn main(@Unit -> @Unit)",
            'match pick_first([], MkTag("q", Red)) {\n'
            '    MkTag(@String, @Color) -> IO.print("\\(@String.0)\\n")\n  }',
            "<IO>")},
        "pick_first$Tag", "q\n"),
    "empty_literal_beside_an_entry_data_type_bound_by_a_let": Built(
        {"main.vera": _TAG_DATA + _PICK_FIRST + _fn(
            "public fn main(@Unit -> @Unit)",
            'let @Tag = pick_first([], MkTag("q", Red));\n'
            '  match @Tag.0 {\n'
            '    MkTag(@String, @Color) -> IO.print("\\(@String.0)\\n")\n  }',
            "<IO>")},
        "pick_first$Tag", "q\n"),
    "empty_literal_beside_a_string": Built(
        {"main.vera": _EQ_OR + _fn(
            "public fn main(@Unit -> @Unit)",
            'let @Bool = eq_or([], string_concat("a", "b"), "ab");\n'
            '  IO.print("\\(@Bool.0)\\n")', "<IO>")},
        "eq_or$String", "true\n"),
    "empty_literal_beside_a_float": Built(
        {"main.vera": _PICK_FIRST + _prints("pick_first([], 2.5)")},
        "pick_first$Float64", "2.5\n"),
    "empty_literal_beside_a_closure": Built(
        {"main.vera": _COUNT_IF + _prints(
            "count_if([], fn(@Int -> @Bool) effects(pure) { @Int.0 > 0 })")},
        "count_if$Int", "0\n"),
    "empty_literal_inside_a_constructor": Built(
        {"main.vera": _prints(
            "array_length(option_unwrap_or(Some([]), [5000000000]))")},
        "option_unwrap_or$Array_LInt_R", "0\n"),
    # At the constructor door: the field beside the empty literal fixes the
    # data type's variable, and the type it builds is the generic's only
    # source (506d2161 read the element at the phantom's width: `0`).
    "empty_literal_beside_a_constructor_field": Built(
        {"main.vera": _TWIN_DATA + _SECOND_HEAD + _fn(
            "public fn main(@Unit -> @Unit)",
            "match second_head(MkTwin([], [5000000000])) {\n"
            '    Some(@Int) -> IO.print("\\(@Int.0)\\n"),\n'
            '    None -> IO.print("none\\n")\n  }', "<IO>")},
        "second_head$Int", "5000000000\n"),
    # A variable a nested call leaves open, in a body that is not generic.
    "a_variable_a_nested_call_leaves_open": Built(
        {"main.vera": _SAME_AT + _EMPTY
         + _prints("same(empty(()), empty(()))")},
        "same$Option_LBool_R", "true\n"),
    "a_variable_a_nested_call_leaves_open_fixed_beside_it": Built(
        {"main.vera": _SAME_AT + _EMPTY + _prints("same(empty(()), Some(3))")},
        "same$Option_LInt_R", "false\n"),
}


# A type variable in an argument's type is the enclosing function's,
# whatever its name, and a variable a nested call leaves open is nobody's: a
# hole made where the nested call's type forms.  Each case is written with
# the caller's variable spelled `T`, as the callees spell theirs, and `U`,
# and the verdict, the clone and the output are the same under both (PR
# #1791 review).
_FN1_DATA = "private data Fn1 {\n  MkFn1(fn(Int -> Int) effects(pure))\n}\n\n"
_ORD_NONE = _fn("private forall<T where Ord<T>> fn ord_none("
                "@Option<T>, @Option<T> -> @Bool)", "true") + "\n"


def _caller(head: str, body: str) -> str:
    return _fn(f"private forall<{head}> fn caller(@{{V}} -> @Bool)", body) + "\n"


#: name -> (source, its caller's variable written `{V}`; the clone the call
#: runs against, or None; what main prints, or the code the check refuses
#: it with).
NAME_RULE: dict[str, tuple[str, str | None, str]] = {
    "the_callers_variable_passed_on": (
        _SAME_AT + _caller("{V} where Eq<{V}>",
                           "same(Some(@{V}.0), Some(@{V}.0))")
        + _prints("caller(7)"), "same$Option_LInt_R", "true\n"),
    "an_open_variable_into_an_eq_callee": (
        _FN1_DATA + _EMPTY + _SAME_AT + _caller(
            "{V}", "same(empty(()), empty(()))")
        + _prints("caller(MkFn1(fn(@Int -> @Int) effects(pure) { @Int.0 }))"),
        "same$Option_LBool_R", "true\n"),
    "an_open_variable_fixed_beside_it": (
        _EMPTY + _SAME_AT + _caller("{V}", "same(empty(()), Some(3))")
        + _prints("caller(5)"), "same$Option_LInt_R", "false\n"),
    "an_open_variable_beside_the_callers_own": (
        _EMPTY + _SAME_AT + _caller("{V} where Eq<{V}>",
                                    "same(empty(()), Some(@{V}.0))")
        + _prints("caller(3)"), "same$Option_LInt_R", "false\n"),
    "an_open_variable_into_a_constrained_callee": (
        _NOTHING + _IS_NONE + _caller("{V}", "is_none(nothing(()))")
        + _prints("caller([1])"), "is_none$Bool", "true\n"),
    # Refused under both spellings, as 506d2161 refused both: `ord_none` is
    # at the phantom `Bool`, which does not support `Ord`.
    "an_open_variable_into_an_ord_callee": (
        _EMPTY + _ORD_NONE + _caller("{V} where Ord<{V}>",
                                     "ord_none(empty(()), empty(()))")
        + _prints("caller(5)"), None, "E613"),
}


@pytest.mark.parametrize("spelling", ["T", "U"])
@pytest.mark.parametrize("name", sorted(NAME_RULE))
def test_a_callers_variable_is_its_own_whatever_its_name(
        name: str, spelling: str, tmp_path: Path) -> None:
    template, clone, outcome = NAME_RULE[name]
    source = template.replace("{V}", spelling)
    path = pipeline.write_tree(tmp_path, {"main.vera": source})
    checked = pipeline.check(path)
    if clone is None:
        assert [d.error_code for d in checked.errors] == [outcome], [
            d.format() for d in checked.diagnostics]
        return
    assert checked.ok, [d.format() for d in checked.diagnostics]
    assert _unknown_records(checked) == []
    wat = pipeline.compile(path).result.wat
    names = set(re.findall(r"(?m)^\s*\(func \$:?([^\s()]+)", wat))
    assert clone in names, sorted(n for n in names if "$" in n)
    ran = pipeline.run(path, "main")
    assert ran.ok, (ran.stderr, ran.trap)
    assert ran.stdout == outcome


@pytest.mark.parametrize("name", sorted(BUILT))
def test_a_call_runs_against_the_instance_its_arguments_fix(
        name: str, tmp_path: Path) -> None:
    """The call is compiled against the instance its arguments fix, named
    so in the module, and prints what that instance computes; the oracle
    and the record agree with it."""
    case = BUILT[name]
    path = pipeline.write_tree(tmp_path, case.files)
    checked = pipeline.check(path)
    assert checked.ok, [d.format() for d in checked.diagnostics]
    assert _disagreements(checked) == []
    assert _unknown_records(checked) == []
    wat = pipeline.compile(path).result.wat
    names = set(re.findall(r"(?m)^\s*\(func \$:?([^\s()]+)", wat))
    assert case.clone in names, sorted(n for n in names if "$" in n)
    ran = pipeline.run(path, "main")
    assert ran.ok, (ran.stderr, ran.trap)
    assert ran.stdout == case.stdout


# =====================================================================
# Instances that grow without bound are refused at check (E139)
# =====================================================================
#
# A call in a cycle of generic calls that instantiates the cycle at a type
# strictly containing one of its type variables needs, for every instance,
# one at a larger type: `f<T>` calling `g` at `Option<T>` and `g<U>` calling
# `f` at `Option<U>` reach `f<Option<Option<T>>>` and never stop.  No
# finite set of instances compiles the program, so the check refuses each
# such call, as it refuses a data declaration whose recursion is not
# regular (E129).

_REC_C = ("  requires(true)\n  ensures(true)\n  decreases(@Nat.0)\n"
          "  effects(pure)\n")


def _rec(head: str, base: str, step: str) -> str:
    return (f"{head}\n{_REC_C}{{\n  if @Nat.0 == 0 then {{\n    {base}\n"
            f"  }} else {{\n    {step}\n  }}\n}}\n\n")


_GROW_MUTUAL = (
    _rec("private forall<T> fn f(@T, @Nat -> @Int)", "0",
         "g(Some(@T.0), @Nat.0 - 1)")
    + _rec("private forall<U> fn g(@U, @Nat -> @Int)", "1",
           "f(Some(@U.0), @Nat.0 - 1)")
    + _fn("public fn main(@Unit -> @Int)", "f(7, 3)"))
_GROW_SELF = (
    _rec("private forall<T where Eq<T>> fn same_deep(@T, @T, @Nat -> @Bool)",
         "@T.1 == @T.0", "same_deep(Some(@T.1), Some(@T.0), @Nat.0 - 1)")
    + _fn("public fn main(@Unit -> @Bool)", "same_deep(7, 7, 1)"))
#: Never called: the cycle is the declarations', as a data declaration's is.
_GROW_UNCALLED = (
    _rec("private forall<T> fn deepen(@T, @Nat -> @Int)", "0",
         "deepen([@T.0], @Nat.0 - 1)")
    + _fn("public fn main(@Unit -> @Int)", "1"))

GROWING: dict[str, tuple[str, tuple[str, ...], str]] = {
    "mutual": (_GROW_MUTUAL,
               ("g(Some(@T.0), @Nat.0 - 1)", "f(Some(@U.0), @Nat.0 - 1)"),
               "f<T> -> g<Option<T>> -> f<Option<Option<T>>>"),
    "self": (_GROW_SELF,
             ("same_deep(Some(@T.1), Some(@T.0), @Nat.0 - 1)",),
             "same_deep<T> -> same_deep<Option<T>>"),
    "uncalled": (_GROW_UNCALLED, ("deepen([@T.0], @Nat.0 - 1)",),
                 "deepen<T> -> deepen<Array<T>>"),
}


@pytest.mark.parametrize("name", sorted(GROWING))
def test_a_call_whose_instances_grow_without_bound_is_refused(
        name: str, tmp_path: Path) -> None:
    """Each call of the cycle that instantiates it at a larger type is
    refused at check with E139, at the call, naming the cycle and the type
    it grows by; nothing else is reported and nothing crashes."""
    source, calls, chain = GROWING[name]
    path = pipeline.write_tree(tmp_path, {"main.vera": source})
    checked = pipeline.check(path)
    found = [d for d in checked.errors if d.error_code == "E139"]
    assert [d.error_code for d in checked.errors] == ["E139"] * len(calls), [
        d.format() for d in checked.diagnostics]
    where = {(d.location.line, d.location.column) for d in found}
    assert where == {_position(source, call) for call in calls}
    assert chain in found[0].description, found[0].description


@pytest.mark.parametrize("name", sorted(GROWING))
def test_each_growing_calls_fix_applied_checks_clean(
        name: str, tmp_path: Path) -> None:
    """Every E139's fix is a replacement at its call, and the program they
    make together checks clean."""
    source, calls, _ = GROWING[name]
    checked = pipeline.check(pipeline.write_tree(tmp_path / "before",
                                                 {"main.vera": source}))
    fixes = [_REPLACE.search(d.fix) for d in checked.errors
             if d.error_code == "E139"]
    assert len(fixes) == len(calls) and all(fixes), [
        d.fix for d in checked.errors]
    fixed = source
    for match in fixes:
        assert match is not None
        old, new = match.groups()
        assert fixed.count(old) == 1, old
        fixed = fixed.replace(old, new)
    after = pipeline.check(pipeline.write_tree(tmp_path / "after",
                                               {"main.vera": fixed}))
    assert after.ok, [d.format() for d in after.diagnostics]


def test_a_growing_call_in_a_where_helper_names_the_helper(
        tmp_path: Path) -> None:
    """The message names the function whose body holds the growing call,
    a `where` helper of the generic, not the generic (PR #1791 review),
    and its fix applied checks clean."""
    source = (
        "private forall<T> fn gw(@T, @Nat -> @Int)\n" + _REC_C
        + "{\n  if @Nat.0 == 0 then {\n    0\n  } else {\n"
        "    helper(@T.0, @Nat.0 - 1)\n  }\n}\nwhere {\n"
        "  fn helper(@T, @Nat -> @Int)\n    requires(true)\n"
        "    ensures(true)\n    decreases(@Nat.0)\n    effects(pure)\n"
        "  {\n    gw(Some(@T.0), @Nat.0)\n  }\n}\n\n"
        + _fn("public fn main(@Unit -> @Int)", "gw(1, 2)"))
    checked = pipeline.check(pipeline.write_tree(tmp_path / "before",
                                                 {"main.vera": source}))
    (found,) = [d for d in checked.errors if d.error_code == "E139"]
    assert (found.location.line, found.location.column) == _position(
        source, "gw(Some(@T.0), @Nat.0)")
    assert "The call 'gw(Some(@T.0), @Nat.0)' in 'helper'" in found.description
    match = _REPLACE.search(found.fix)
    assert match is not None, found.fix
    after = pipeline.check(pipeline.write_tree(
        tmp_path / "after", {"main.vera": source.replace(*match.groups())}))
    assert after.ok, [d.format() for d in after.diagnostics]


#: Cycles whose instances stay finite: a variable passed on unchanged, and
#: a call at a type that holds none of the cycle's variables.
FINITE_CYCLES: dict[str, tuple[str, str]] = {
    "mutual_at_the_variable": (
        _rec("private forall<T> fn f(@T, @Nat -> @Int)", "0",
             "g(@T.0, @Nat.0 - 1)")
        + _rec("private forall<U> fn g(@U, @Nat -> @Int)", "1",
               "f(@U.0, @Nat.0 - 1)")
        + _fn("public fn main(@Unit -> @Int)", "f(7, 3)"), "1"),
    "self_at_a_closed_type": (
        _rec("private forall<T> fn closed(@T, @Nat -> @Int)", "0",
             "closed(Some(5), @Nat.0 - 1)")
        + _fn("public fn main(@Unit -> @Int)", 'closed("x", 2)'), "0"),
}


@pytest.mark.parametrize("name", sorted(FINITE_CYCLES))
def test_a_cycle_whose_instances_stay_finite_runs(
        name: str, tmp_path: Path) -> None:
    source, value = FINITE_CYCLES[name]
    path = pipeline.write_tree(tmp_path, {"main.vera": source})
    _runs("main", value=int(value))(path)


def test_a_refinement_of_a_refinement_of_the_variable_is_not_growth(
        tmp_path: Path) -> None:
    """A self-call passing the variable on through two refinement aliases
    passes it unchanged, as an instance is built at it (every refinement
    layer stripped), so the check accepts it (PR #1791 review).  Code
    generation then drops `spin`'s clone for its `let` at a generic
    refinement alias, at 506d2161 too, a #1525 line."""
    source = ("type Loose<T> = { @T | true };\n"
              "type Looser<T> = { @Loose<T> | true };\n\n"
              + _rec("private forall<T> fn spin(@T, @Nat -> @Int)", "0",
                     "let @Looser<T> = @T.0;\n"
                     "    spin(@Looser<T>.0, @Nat.0 - 1)")
              + _fn("public fn main(@Unit -> @Int)", "spin(5, 3)"))
    checked = pipeline.check(pipeline.write_tree(tmp_path,
                                                 {"main.vera": source}))
    assert checked.ok, [d.format() for d in checked.diagnostics]


# A variable only the result mentions is fixed by no argument; where the
# result is given no type (a `match` scrutinee) nothing fixes it, and the
# fix names the edits that do (PR #1791 review).  Where the result is bound
# at a type, that type fixes it (spec §5.9, #1684).
_NONE_ORD = _fn("private forall<T where Ord<T>> fn none_ord(@Unit -> @Option<T>)",
                "None") + "\n"
_NONE_ORD_MAIN = _fn(
    "public fn main(@Unit -> @Int)",
    "match none_ord(()) {\n"
    "    None -> 7,\n    Some(@Int) -> @Int.0\n  }")
_NONE_ORD_BOUND = _fn(
    "public fn main(@Unit -> @Int)",
    "let @Option<Int> = none_ord(());\n  match @Option<Int>.0 {\n"
    "    None -> 7,\n    Some(@Int) -> @Int.0\n  }")


def test_the_fix_for_a_variable_no_argument_fixes_names_a_parameter(
        tmp_path: Path) -> None:
    """E613 at a variable no argument mentions and nothing gives a type
    says no argument fixes it and names the edits that do, a binding of
    the result at a type and a parameter that carries it; each edit made,
    the program checks clean and runs."""
    source = _NONE_ORD + _NONE_ORD_MAIN
    checked = pipeline.check(pipeline.write_tree(tmp_path / "before",
                                                 {"main.vera": source}))
    (found,) = [d for d in checked.errors if d.error_code == "E613"]
    assert "No argument of 'none_ord(())' fixes T" in found.fix, found.fix
    assert "nothing giving its result a type" in found.fix, found.fix
    assert "bind its result at a type" in found.fix, found.fix
    assert "a parameter that carries T" in found.fix, found.fix
    assert "annotating" not in found.fix, found.fix
    edited = source.replace("fn none_ord(@Unit -> @Option<T>)",
                            "fn none_ord(@T -> @Option<T>)").replace(
                                "none_ord(())", "none_ord(0)")
    _runs("main", value=7)(pipeline.write_tree(tmp_path / "after",
                                               {"main.vera": edited}))
    _runs("main", value=7)(pipeline.write_tree(
        tmp_path / "bound", {"main.vera": _NONE_ORD + _NONE_ORD_BOUND}))


def test_each_array_components_fix_replaces_its_own_component(
        tmp_path: Path) -> None:
    """A Map whose key and value are both written `Array<Int>` is refused
    once for each, and each fix replaces its own component, found by its
    position in the type as written rather than by its text, which both
    share (PR #1791 review)."""
    written = "Map<Array<Int>, Array<Int>>"
    source = _fn("public fn main(@Unit -> @Int)",
                 f"let @{written} = map_new();\n"
                 f"  nat_to_int(map_size(@{written}.0))")
    checked = pipeline.check(pipeline.write_tree(tmp_path,
                                                 {"main.vera": source}))
    fixes = {d.fix for d in checked.errors if d.error_code == "E135"}
    replaced = {m.group(2) for m in map(_REPLACE.search, fixes) if m}
    assert replaced == {"Map<String, Array<Int>>",
                        "Map<Array<Int>, Option<Array<Int>>>"}, fixes


def test_a_shared_body_check_memo_needs_the_tables_it_was_filled_with(
) -> None:
    """A check that skips a module's bodies because an earlier check of the
    batch typed them reads those nodes' entries from the batch's tables, so
    a memo handed over without them is refused rather than left to give the
    verifier and code generation no type for those nodes (PR #1791
    review)."""
    from vera.checker import typecheck_with_artifacts

    program = pipeline.parse(_fn("public fn main(@Unit -> @Int)", "1")).program
    with pytest.raises(ValueError, match="tables"):
        typecheck_with_artifacts(program, body_check_memo=set())


def test_an_unknown_is_never_an_instance_type() -> None:
    """A type the check could not infer is refused where an instance would
    be built at it, at any depth: the check makes an unknown in an
    argument's type a hole, so one reaching the derivation is a compiler
    defect, reported loud rather than built at the phantom (PR #1791
    review)."""
    from vera.typed import UnknownInstantiation, ground
    from vera.types import AdtType, UnknownType

    with pytest.raises(UnknownInstantiation):
        ground(AdtType("Option", (UnknownType(),)))
