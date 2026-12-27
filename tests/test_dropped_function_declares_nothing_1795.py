"""A function code generation drops declares nothing in the module (#1795).

Each function's record of what its code declares (its host imports, the
`trap` and `contract_fail` flag imports, its `State` cells and `Exn` tags,
the equality, show, coercion and collection helpers it generated, its lifted
closures with their table entries) joined the module's while the function
compiled, at the per-function merge and at each closure's.  A function
dropped afterwards took none of it back out: one dropped by its own
postcondition (E602) after its closures lifted, one dropped because a later
closure failed to lift after an earlier one lifted, and one dropped as the
caller of a dropped function (E620) once every function had compiled.  Its
clone of a generic, and a `where` helper of it, stayed too.  The module
declared what nothing in it called, and `--target wasi-p2` refused it for a
host family only the dropped function used.

Each compile now writes to its own record (`DeclarationRecord`,
`_compile_fn_tracked`), and the module takes the records of the functions
that survive every drop (`_merge_surviving_records`), after the functions
a dropped one owns, transitively, are taken out unless a survivor reaches
them (`_prune_unneeded`).  A
closure struct's table index is a token until the module is assembled, so
the closures of a function dropped after a later function lifted its own
leave the table, and the later closures move up.

The matrix crosses the way `f` is dropped (E602 in its body, E602 from its
postcondition, E620 as the caller of a dropped `g`, and a closure that fails
to lift after an earlier one, holding the payload, lifted) with what `f`'s
code declares (the payload).  The oracle is the same program without the
dropped functions: each cell asserts the module declares exactly what that
program's module declares, that `f` declares something there when it is
kept (the premise), and that the surviving `h`, whose closure is lifted
after `f`'s, runs.  The declarations compared are the module's imports,
tags, globals (by name), memory, types, table, element segment, functions
(by header) and exports; a data segment's strings are not, since string
constants a dropped function interned keep their offsets (and a global's
initial value, which the heap's start follows).
"""

from __future__ import annotations

import re
from functools import cache
from pathlib import Path

import pytest

from tests import pipeline

pytestmark = pytest.mark.matrix(decides=[
    "vera/codegen/core.py",
    "vera/codegen/functions.py",
    "vera/codegen/closures.py",
    "vera/codegen/assembly.py",
    "vera/wasm/closures.py",
])



#: Every function and closure here declares `<Http>`, for the payload that
#: calls a host import: only an effect operation declares one (#1731), and
#: `--target wasi-p2` refuses this one, so a component is built only when
#: the dropped function's import left with it.  A row declares nothing in
#: the module by itself.
def _fn(head: str, body: str, *, requires: str = "true",
        ensures: str = "true", tail: str = "") -> str:
    indented = "\n".join(f"  {line}" if line else line
                         for line in body.splitlines())
    return (f"{head}\n  requires({requires})\n  ensures({ensures})\n"
            f"  effects(<Http>)\n{{\n{indented}\n}}\n{tail}")


#: What every program declares beside `f`: what the payloads name, and the
#: survivors `h` (a closure, lifted after any of `f`'s) and `main`.
#: `f`'s first parameter is a `Map`, a type naming declares nothing: a data
#: type the program names is the program's own declaration, whose
#: registration declares the allocator whether or not `f` is dropped.
_SHARED = (
    "type Mk = fn(Int -> Int) effects(<Http>);\n\n"
    "private data Pt { Pt(Int, Int) }\n\n"
    "private data L { Nil, Cons(Int, L) }\n\n"
    + _fn("private forall<T> fn ident(@T -> @T)", "@T.0") + "\n")

_SURVIVORS = (
    _fn("public fn h(@Int -> @Int)",
        "let @Mk = fn(@Int -> @Int) effects(<Http>) { @Int.0 * 2 };\n"
        "apply_fn(@Mk.0, @Int.0)")
    + "\n" + _fn("public fn main(-> @Int)", "7"))

#: A statement code generation refuses (E602): nothing fixes the type of
#: its `None`, so there is no `hash` to generate.  It declares nothing itself.
_DROPPER = "let @Int = hash(None);"

_HELPER = (
    "where {\n"
    "  fn helper(@Int -> @Int)\n"
    "    requires(true)\n    ensures(true)\n    effects(<Http>)\n"
    "  {\n    let @Bool = match Http.post(\"u\", \"b\") { Ok(@String) -> true, Err(@String) -> false };\n    @Int.0 + 1\n  }\n}\n")


#: A `where` block holding `down`, guarded by a `decreases` measure over a
#: data type (#1883): its guard declares globals (`$dec_rank_down_<k>` and
#: `$dec_hop_down` among them) and the rank helpers of that type.  One
#: measure is over the built-in `Ordering`, whose registration declares no
#: allocator, the other over the program's own list `L`.
_DOWN_ORDERING = (
    "where {\n"
    "  fn down(@Ordering, @Nat -> @Int)\n"
    "    requires(true)\n    ensures(true)\n"
    "    decreases(@Nat.0, @Ordering.0)\n    effects(<Http>)\n"
    "  {\n"
    "    match @Ordering.0 {\n"
    "      Greater -> if @Nat.0 == 0 then { 0 } else {"
    " down(Less, @Nat.0 - 1) },\n"
    "      _ -> nat_to_int(@Nat.0)\n"
    "    }\n"
    "  }\n}\n")
_DOWN_LIST = (
    "where {\n"
    "  fn down(@L, @Nat -> @Int)\n"
    "    requires(true)\n    ensures(true)\n"
    "    decreases(@L.0)\n    effects(<Http>)\n"
    "  {\n"
    "    match @L.0 {\n"
    "      Nil -> nat_to_int(@Nat.0),\n"
    "      Cons(@Int, @L) -> down(@L.0, @Nat.0 + 1)\n"
    "    }\n"
    "  }\n}\n")

#: What `f`'s code declares: its `requires`, the statements ahead of its
#: result (or its first closure's), and a `where` block.
_PAYLOADS: dict[str, tuple[str, str, str]] = {
    "host_import": ("true", "let @Bool = match Http.get(\"u\") { Ok(@String) -> true, Err(@String) -> false };", ""),
    "contract_flag": ("@Int.0 > 0", "", ""),
    "trap_flag": ("true", "let @Nat = @Int.0;", ""),
    "state_cell": ("true", (
        "let @Int = handle[State<Int>](@Int = @Int.0) {\n"
        "  get(@Unit) -> { resume(@Int.0) },\n"
        "  put(@Int) -> { resume(()) }\n"
        "} in {\n  get(())\n};"), ""),
    "exn_tag": ("true", (
        "let @Int = handle[Exn<Int>] {\n"
        "  throw(@Int) -> @Int.0\n"
        "} in {\n  throw(@Int.0)\n};"), ""),
    "eq_helper": ("true", "let @Bool = Pt(@Int.0, 1) == Pt(2, 1);", ""),
    # #1978: `Float64` `%` calls the module's `$vera_f64_rem` helper.
    "f64_rem_helper": (
        "true", "let @Float64 = int_to_float(@Int.0) % 2.0;", ""),
    "show_helper": ("true", "let @String = show(Cons(@Int.0, Nil));", ""),
    "collection_helper": (
        "true", "let @Int = map_size(map_insert(map_new(), @Int.0, 1));", ""),
    "closure": ("true", (
        "let @Mk = fn(@Int -> @Int) effects(<Http>) { @Int.0 + 1 };\n"
        "let @Int = apply_fn(@Mk.0, @Int.0);"), ""),
    "clone": ("true", "let @Int = ident(@Int.0);", ""),
    "where_helper": ("true", "let @Int = helper(@Int.0);", _HELPER),
    # #1883: a helper whose `decreases` measure is a data type.
    "decreases_ordering": (
        "true", "let @Int = down(Greater, 2);", _DOWN_ORDERING),
    "decreases_data": (
        "true", "let @Int = down(Cons(@Int.0, Nil), 0);", _DOWN_LIST),
}

_ROUTES = ("body", "postcondition", "caller", "closure_after_closure")


def _indent(text: str) -> str:
    return "\n".join(f"  {line}" if line else line
                     for line in text.splitlines())


def _program(route: str, payload: str, *, drop: bool) -> str:
    """`f` with *payload*, dropped by *route* (or kept, without the drop)."""
    requires, stmts, where = _PAYLOADS[payload]
    lead = f"{stmts}\n" if stmts else ""
    ensures = "true"
    g = ""
    if route == "body":
        body = lead + (f"{_DROPPER}\n" if drop else "") + "@Int.0"
    elif route == "postcondition":
        body = lead + "@Int.0"
        if drop:
            ensures = "hash(None) == 0"
    elif route == "caller":
        body = lead + "g(@Map<Int, Int>.0, @Int.0)"
        g = _fn("private fn g(@Map<Int, Int>, @Int -> @Int)",
                (f"{_DROPPER}\n@Int.1" if drop else "@Int.0")) + "\n"
    else:
        first = ("let @Mk = fn(@Int -> @Int) effects(<Http>) {\n"
                 + _indent(lead + "@Int.0") + "\n};\n")
        if drop:
            body = first + (
                "let @Mk = fn(@Int -> @Int) effects(<Http>) {\n"
                f"  {_DROPPER}\n  @Int.1\n}};\n"
                "apply_fn(@Mk.1, apply_fn(@Mk.0, @Int.0))")
        else:
            body = first + "apply_fn(@Mk.0, @Int.0)"
    f = _fn("public fn f(@Map<Int, Int>, @Int -> @Int)", body,
            requires=requires, ensures=ensures, tail=where)
    return _SHARED + g + f + "\n" + _SURVIVORS


#: The top-level declarations of a module, each by its kind and its text: a
#: global by its name (its initial value follows the data segment), a
#: function by its header line.  The data segments are not read.
_DECLARATION = re.compile(
    r"^  \((import|tag|global|memory|type|table|elem|export|func)\b(.*)$",
    re.MULTILINE)


def _declarations(wat: str) -> list[tuple[str, str]]:
    found = []
    for kind, rest in _DECLARATION.findall(wat):
        found.append((kind, rest.split()[0] if kind == "global" else rest))
    return found


@cache
def _oracle() -> list[tuple[str, str]]:
    """What the program without `f` (and `g`) declares."""
    compiled = pipeline.compile(_SHARED + _SURVIVORS)
    assert compiled.ok, [d.format() for d in compiled.diagnostics]
    assert compiled.exports == ["h", "main"]
    return _declarations(compiled.wat)


@pytest.mark.parametrize("payload", list(_PAYLOADS))
@pytest.mark.parametrize("route", _ROUTES)
def test_a_dropped_function_declares_nothing(route: str, payload: str) -> None:
    """The module of the program whose `f` is dropped declares what the
    program without `f` declares, though `f` kept declares more, and the
    surviving `h` runs through its own closure."""
    kept = pipeline.compile(_program(route, payload, drop=False))
    assert kept.ok, [d.format() for d in kept.diagnostics]
    assert "f" in kept.exports
    assert _declarations(kept.wat) != _oracle(), "f declares nothing kept"

    dropped = pipeline.compile(_program(route, payload, drop=True))
    assert dropped.ok, [d.format() for d in dropped.diagnostics]
    codes = {d.error_code for d in dropped.warnings}
    assert "E602" in codes
    assert ("E620" in codes) == (route == "caller")
    assert dropped.exports == ["h", "main"]
    assert "f" in dropped.result.dropped_fns
    assert _declarations(dropped.wat) == _oracle()
    assert pipeline.run(dropped, "h", [5]).execution.value == 10


# ---------------------------------------------------------------------
# What a dropped function owns
# ---------------------------------------------------------------------
#
# A function that exists only for another is owned by it: a `where` helper
# by the declaration it is written in (a clone's own helpers by the clone),
# a clone by the functions that instantiate it.  What a dropped function
# owns leaves with it, transitively, unless a function that stays reaches
# it.  The axis crosses three owned shapes with the payloads, each written
# in the function the dropped one owns at the end of the chain; the oracle
# is the same program without the dropped function.

_OWNED_SHAPES = ("helper_instantiates_clone", "clone_has_helper",
                 "helper_under_dropped_middle")


def _where(*fns: str) -> str:
    return "where {\n" + "".join(_indent(fn) + "\n" for fn in fns) + "}\n"


def _owned_program(shape: str, payload: str, *, drop: bool,
                   omit: bool = False) -> str:
    """The program of *shape*, the payload in the function at the end of
    the chain the dropped function (`f`, or `f`'s helper `middle`) owns;
    *omit* writes it without the dropped function."""
    requires, stmts, where = _PAYLOADS[payload]
    lead = f"{stmts}\n" if stmts else ""
    dropper = f"{_DROPPER}\n" if drop else ""
    if shape == "helper_instantiates_clone":
        owned = _fn("private forall<T> fn own(@T, @Int -> @Int)",
                    lead + "@Int.0", requires=requires, tail=where)
        f = _fn("public fn f(@Map<Int, Int>, @Int -> @Int)",
                dropper + "via(@Int.0)",
                tail=_where(_fn("fn via(@Int -> @Int)",
                                "own(true, @Int.0)")))
    elif shape == "clone_has_helper":
        owned = _fn("private forall<T> fn own(@T, @Int -> @Int)",
                    "w(@Int.0)",
                    tail=_where(_fn("fn w(@Int -> @Int)", lead + "@Int.0",
                                    requires=requires, tail=where)))
        f = _fn("public fn f(@Map<Int, Int>, @Int -> @Int)",
                dropper + "own(true, @Int.0)")
    else:
        owned = ""
        leaf = _fn("fn leaf(@Int -> @Int)", lead + "@Int.0",
                   requires=requires, tail=where)
        middle = _fn("fn middle(@Map<Int, Int>, @Int -> @Int)",
                     dropper + "leaf(@Int.0)", tail=_where(leaf))
        f = _fn("public fn f(@Map<Int, Int>, @Int -> @Int)", "@Int.0",
                tail="" if omit else _where(middle))
        return _SHARED + f + "\n" + _SURVIVORS
    return _SHARED + owned + "\n" + ("" if omit else f + "\n") + _SURVIVORS


@pytest.mark.parametrize("payload", list(_PAYLOADS))
@pytest.mark.parametrize("shape", _OWNED_SHAPES)
def test_what_a_dropped_function_owns_declares_nothing(
        shape: str, payload: str) -> None:
    """The module of the program whose function is dropped declares what
    the program without that function declares, though what it owns
    declares more when it is kept, and the survivors run."""
    oracle = pipeline.compile(
        _owned_program(shape, payload, drop=False, omit=True))
    assert oracle.ok, [d.format() for d in oracle.diagnostics]
    kept = pipeline.compile(_owned_program(shape, payload, drop=False))
    assert kept.ok, [d.format() for d in kept.diagnostics]
    assert _declarations(kept.wat) != _declarations(oracle.wat), (
        "what the function owns declares nothing kept")

    dropped = pipeline.compile(_owned_program(shape, payload, drop=True))
    assert dropped.ok, [d.format() for d in dropped.diagnostics]
    assert "E602" in {d.error_code for d in dropped.warnings}
    assert dropped.exports == oracle.exports
    assert _declarations(dropped.wat) == _declarations(oracle.wat)
    assert pipeline.run(dropped, "h", [5]).execution.value == 10


# ---------------------------------------------------------------------
# The reported instances
# ---------------------------------------------------------------------


def _wasi(tmp_path: Path, source: str) -> pipeline.CliResult:
    path = tmp_path / "program.vera"
    path.write_text(source, encoding="utf-8")
    return pipeline.cli("compile", "--target", "wasi-p2", path,
                        "-o", tmp_path / "program.wasm")


#: The issue's program, its `g` dropped by a `hash` of a `None`: the
#: array of closures the issue dropped it with compiles since.
_ISSUE = (
    _fn("private fn g(@Map<Int, Int>, @Int -> @Int)", f"{_DROPPER}\n@Int.1")
    + "\n"
    + _fn("public fn f(@Map<Int, Int>, @Int -> @Int)", (
        "let @Bool = match Http.get(\"u\") { Ok(@String) -> true, Err(@String) -> false };\n"
        "handle[State<Int>](@Int = @Int.0) {\n"
        "  get(@Unit) -> { resume(@Int.0) },\n"
        "  put(@Int) -> { resume(()) }\n"
        "} in {\n  g(@Map<Int, Int>.0, get(()))\n}"))
    + "\npublic fn main(-> @Unit)\n  requires(true)\n  ensures(true)\n"
    "  effects(<IO>)\n{\n  IO.print(\"ok\\n\")\n}\n")


def test_repro_a_caller_of_a_dropped_function_declares_nothing(
        tmp_path: Path) -> None:
    """The issue's program: `f`, dropped as `g`'s caller (E620), declares
    neither `http_get` nor the `State<Int>` cell, and the WASI target builds
    the module."""
    compiled = pipeline.compile(_ISSUE)
    assert compiled.ok, [d.format() for d in compiled.diagnostics]
    assert {"E602", "E620"} <= {d.error_code for d in compiled.warnings}
    assert compiled.exports == ["main"]
    assert '"http_get"' not in compiled.wat
    assert "state_" not in compiled.wat
    assert pipeline.run(compiled, "main").stdout == "ok\n"
    wasi = _wasi(tmp_path, _ISSUE)
    assert wasi.returncode == 0, wasi.stderr


#: The first comment's route: `f`'s first closure lifts, calling `Http.get`
#: and using a `State<Int>` cell, and its second fails (E602).
_LATER_CLOSURE_FAILS = (
    "type Mk = fn(Int -> Int) effects(<Http>);\n\n"
    + _fn("public fn f(@Map<Int, Int>, @Int -> @Int)", (
        "let @Mk = fn(@Int -> @Int) effects(<Http>) {\n"
        "  let @Bool = match Http.get(\"u\") { Ok(@String) -> true, Err(@String) -> false };\n"
        "  handle[State<Int>](@Int = @Int.0) {\n"
        "    get(@Unit) -> { resume(@Int.0) },\n"
        "    put(@Int) -> { resume(()) }\n"
        "  } in {\n    get(())\n  }\n"
        "};\n"
        f"let @Mk = fn(@Int -> @Int) effects(<Http>) {{\n  {_DROPPER}\n"
        "  @Int.1\n};\n"
        "apply_fn(@Mk.1, apply_fn(@Mk.0, @Int.0))"))
    + "\n" + _fn("public fn main(-> @Int)", "7"))


def test_repro_a_closure_that_lifted_before_one_failed_declares_nothing(
        tmp_path: Path) -> None:
    """The closure that lifted before its sibling failed takes its `http_get`
    and its cell with it when `f` is dropped."""
    compiled = pipeline.compile(_LATER_CLOSURE_FAILS)
    assert compiled.ok, [d.format() for d in compiled.diagnostics]
    assert compiled.exports == ["main"]
    assert "f" in compiled.result.dropped_fns
    assert '"http_get"' not in compiled.wat
    assert "state_" not in compiled.wat
    assert "$anon_" not in compiled.wat
    wasi = _wasi(tmp_path, _LATER_CLOSURE_FAILS)
    assert wasi.returncode == 0, wasi.stderr


#: The second comment's: `f`, dropped by its postcondition (E602), is the
#: only function that instantiates `ident`.
_CLONE = (
    _fn("private forall<T> fn ident(@T -> @T)", "@T.0") + "\n"
    + _fn("public fn f(@Map<Int, Int>, @Int -> @Int)", "ident(@Int.0)",
          ensures="hash(None) == 0")
    + "\n" + _fn("public fn main(-> @Int)", "7"))


def test_repro_a_dropped_function_leaves_no_clone() -> None:
    """`ident$Int` exists for `f` alone, and leaves with it."""
    compiled = pipeline.compile(_CLONE)
    assert compiled.ok, [d.format() for d in compiled.diagnostics]
    assert compiled.exports == ["main"]
    assert "ident" not in compiled.wat
    assert pipeline.run(compiled, "main").execution.value == 7


#: The third comment's program, as it was reported: every closure lifts,
#: and the postcondition drops `f` after them (E602).
_AFTER_THE_LIFT = (
    "type Mk = fn(Int -> Option<Int>) effects(<Http>);\n\n"
    + _fn("public fn f(@Map<Int, Int>, @Int -> @Int)", (
        "let @Mk = fn(@Int -> @Option<Int>) effects(<Http>) {\n"
        "  let @Bool = match Http.get(\"u\") { Ok(@String) -> true, Err(@String) -> false };\n"
        "  Some(@Int.0)\n"
        "};\n"
        "match apply_fn(@Mk.0, @Int.0) {\n"
        "  None -> 0,\n"
        "  Some(@Int) -> @Int.0\n"
        "}"), ensures="hash(None) == 0")
    + "\n" + _fn("public fn main(-> @Int)", "7"))


def test_repro_a_function_dropped_after_its_closures_lifted_keeps_none(
        tmp_path: Path) -> None:
    """The module is `main` alone: no closure, no table, no allocator and
    no `http_get`, and the WASI target builds it."""
    compiled = pipeline.compile(_AFTER_THE_LIFT)
    assert compiled.ok, [d.format() for d in compiled.diagnostics]
    assert [d.error_code for d in compiled.warnings] == ["E602"]
    assert compiled.exports == ["main"]
    for absent in ("$anon_", "(table", "(elem", "$alloc", '"http_get"',
                   "closure_sig"):
        assert absent not in compiled.wat, absent
    wasi = _wasi(tmp_path, _AFTER_THE_LIFT)
    assert wasi.returncode == 0, wasi.stderr


# ---------------------------------------------------------------------
# What the class's fix moves, pinned
# ---------------------------------------------------------------------


#: `f`'s closure took table slot 0 when `h`'s lifted; `f` is dropped
#: (E620) after both compiled.
_BEFORE_A_SURVIVOR = (
    _SHARED
    + _fn("private fn g(@Map<Int, Int>, @Int -> @Int)", f"{_DROPPER}\n@Int.1")
    + "\n"
    + _fn("public fn f(@Map<Int, Int>, @Int -> @Int)", (
        "let @Mk = fn(@Int -> @Int) effects(<Http>) { @Int.0 + 1 };\n"
        "g(@Map<Int, Int>.0, apply_fn(@Mk.0, @Int.0))"))
    + "\n" + _SURVIVORS)


def test_repro_a_later_closure_takes_the_dropped_one_s_slot() -> None:
    """`h`'s closure is the module's one, at slot 0, its struct stores 0,
    and `h` runs through it."""
    compiled = pipeline.compile(_BEFORE_A_SURVIVOR)
    assert compiled.ok, [d.format() for d in compiled.diagnostics]
    assert compiled.exports == ["h", "main"]
    assert "(table 1 funcref)" in compiled.wat
    assert "(elem (i32.const 0) func $anon_0)" in compiled.wat
    assert "$anon_1" not in compiled.wat
    assert "<closure:" not in compiled.wat
    assert pipeline.run(compiled, "h", [5]).execution.value == 10
    # A trap in the closure names `h`'s closure's lines, not `f`'s.
    h_closure = 1 + _BEFORE_A_SURVIVOR.splitlines().index(
        "  let @Mk = fn(@Int -> @Int) effects(<Http>) { @Int.0 * 2 };")
    _file, first, _last = compiled.result.fn_source_map["anon_0"]
    assert first == h_closure
    assert "anon_1" not in compiled.result.fn_source_map


#: A survivor applying a closure parameter, beside a dropped `f` whose
#: closure is the program's only one.
_CARRIER_ONLY = (
    "type Mk = fn(Int -> Int) effects(<Http>);\n\n"
    + _fn("private fn g(@Map<Int, Int>, @Int -> @Int)", f"{_DROPPER}\n@Int.1")
    + "\n"
    + _fn("public fn f(@Map<Int, Int>, @Int -> @Int)", (
        "let @Bool = match Http.get(\"u\") { Ok(@String) -> true, Err(@String) -> false };\n"
        "let @Mk = fn(@Int -> @Int) effects(<Http>) {\n"
        "  let @Bool = match Http.post(\"u\", \"b\") { Ok(@String) -> true, Err(@String) -> false };\n  @Int.0 + 1\n};\n"
        "g(@Map<Int, Int>.0, apply_fn(@Mk.0, @Int.0))"))
    + "\n"
    + _fn("public fn k(@Mk, @Int -> @Int)", "apply_fn(@Mk.0, @Int.0)")
    + "\n" + _fn("public fn main(-> @Int)", "7"))


#: The same, `f` dropped by its postcondition after its closure lifted.
_CARRIER_BESIDE_A_POSTCONDITION_DROP = (
    "type Mk = fn(Int -> Int) effects(<Http>);\n\n"
    + _fn("public fn f(@Map<Int, Int>, @Int -> @Int)", (
        "let @Bool = match Http.get(\"u\") { Ok(@String) -> true, Err(@String) -> false };\n"
        "let @Mk = fn(@Int -> @Int) effects(<Http>) {\n"
        "  let @Bool = match Http.post(\"u\", \"b\") { Ok(@String) -> true, Err(@String) -> false };\n  @Int.0 + 1\n};\n"
        "apply_fn(@Mk.0, @Int.0)"), ensures="hash(None) == 0")
    + "\n"
    + _fn("public fn k(@Mk, @Int -> @Int)", "apply_fn(@Mk.0, @Int.0)")
    + "\n" + _fn("public fn main(-> @Int)", "7"))


@pytest.mark.parametrize("source", [
    _CARRIER_ONLY, _CARRIER_BESIDE_A_POSTCONDITION_DROP,
], ids=["caller", "postcondition"])
def test_repro_a_survivor_s_indirect_call_keeps_the_table_as_stubs(
        source: str) -> None:
    """The drop pass judged `k`'s `call_indirect` with `f`'s closure in the
    table, as it did when the closure stayed, so the table stays, its slot
    a stub that declares nothing: `k` is kept, and neither `http_get` nor
    `http_post` is declared."""
    compiled = pipeline.compile(source)
    assert compiled.ok, [d.format() for d in compiled.diagnostics]
    assert compiled.exports == ["k", "main"]
    assert "(table 1 funcref)" in compiled.wat
    assert "(func $anon_0 unreachable)" in compiled.wat
    assert '"http_get"' not in compiled.wat
    assert '"http_post"' not in compiled.wat
    assert pipeline.run(compiled, "main").execution.value == 7


#: `f`'s `where` helper compiles on its own, after `f`, which is dropped
#: (E620) once every function has.
_HELPER_OF_A_CALLER = (
    _fn("private fn g(@Map<Int, Int>, @Int -> @Int)", f"{_DROPPER}\n@Int.1")
    + "\n"
    + _fn("public fn f(@Map<Int, Int>, @Int -> @Int)",
          "g(@Map<Int, Int>.0, helper(@Int.0))", tail=_HELPER)
    + "\n" + _fn("public fn main(-> @Int)", "7"))


def test_repro_a_dropped_function_s_where_helper_leaves_with_it() -> None:
    """The helper, and the `Http.post` it calls, go with `f`."""
    compiled = pipeline.compile(_HELPER_OF_A_CALLER)
    assert compiled.ok, [d.format() for d in compiled.diagnostics]
    assert compiled.exports == ["main"]
    assert "helper" not in compiled.wat
    assert '"http_post"' not in compiled.wat


# ---------------------------------------------------------------------
# The resolution reads code, never the program's text
# ---------------------------------------------------------------------
#
# The closure index token, a closure's name and a closure type's name are
# written as their final values in the module's code before the data
# segments join it: a string literal spelling one is the program's, and
# reaches the module unchanged, by a data segment (a string printed, the
# text an assertion's trap quotes).  The cells cross the spelling with the
# route and with a module where no function is dropped and one where `f`'s
# closures leave and `h`'s move up (`$anon_1` and `$closure_sig_1` then
# have new names, so a rewrite of the program's text would reach them).


_SPELLINGS = {
    "index_token": "<closure:1>",
    "closure_name": "$anon_1",
    "closure_type": "$closure_sig_1",
}

#: `f`'s closure, of a type `h`'s is not, is lifted first and leaves with
#: `f` (E620): `h`'s closure moves from slot 1 to 0, its type from
#: `$closure_sig_1` to `$closure_sig_0`.
_MOVES_UP = (
    "type Mk = fn(Int -> Int) effects(<Http>);\n\n"
    "type Pr = fn(Int -> Bool) effects(<Http>);\n\n"
    + _fn("private fn g(@Map<Int, Int>, @Int -> @Int)", f"{_DROPPER}\n@Int.1")
    + "\n"
    + _fn("public fn f(@Map<Int, Int>, @Int -> @Int)", (
        "let @Pr = fn(@Int -> @Bool) effects(<Http>) { @Int.0 > 1 };\n"
        "if apply_fn(@Pr.0, @Int.0) then { g(@Map<Int, Int>.0, 1) } else { 0 }"))
    + "\n"
    + _fn("public fn h(@Int -> @Int)",
          "let @Mk = fn(@Int -> @Int) effects(<Http>) { @Int.0 * 2 };\n"
          "apply_fn(@Mk.0, @Int.0)")
    + "\n")


def _io_main(body: str) -> str:
    return ("public fn main(@Unit -> @Unit)\n  requires(true)\n"
            "  ensures(true)\n  effects(<IO>)\n{\n"
            + _indent(body) + "\n}\n")


def _literal_program(module: str, route: str, literal: str) -> str:
    head = _MOVES_UP if module == "drop_moves_up" else ""
    if route == "printed":
        body = f'IO.print("{literal}\\n")'
    else:
        body = (f'assert(string_length("{literal}") > 1000);\n'
                'IO.print("unreached\\n")')
    return head + _io_main(body)


def test_repro_a_string_spelling_the_resolution_s_tokens_prints_as_written(
) -> None:
    """The reported program: its string is printed as the source writes
    it, every byte of it."""
    source = _io_main(
        'IO.print("token: <closure:7> name: $anon_3 sig: $closure_sig_2\\n")')
    ran = pipeline.run(source, "main")
    assert ran.stdout == (
        "token: <closure:7> name: $anon_3 sig: $closure_sig_2\n")


@pytest.mark.parametrize("module", ["no_drop", "drop_moves_up"])
@pytest.mark.parametrize("route", ["printed", "trap_message"])
@pytest.mark.parametrize("spelling", list(_SPELLINGS))
def test_the_program_s_text_is_not_rewritten(
        spelling: str, route: str, module: str) -> None:
    """The literal reaches the run as the source writes it."""
    literal = f"at {_SPELLINGS[spelling]} end"
    compiled = pipeline.compile(_literal_program(module, route, literal))
    assert compiled.ok, [d.format() for d in compiled.diagnostics]
    if module == "drop_moves_up":
        # The premise: the drop moves `h`'s closure and its type.
        assert "f" in compiled.result.dropped_fns
        assert "(elem (i32.const 0) func $anon_0)" in compiled.wat
        assert "call_indirect (type $closure_sig_0)" in compiled.wat
        assert pipeline.run(compiled, "h", [5]).execution.value == 10
    ran = pipeline.run(compiled, "main")
    if route == "printed":
        assert ran.stdout == f"{literal}\n"
    else:
        assert ran.trap is not None
        assert f'string_length("{literal}")' in str(ran.trap)


# A user's name may spell a closure's or a closure type's: a top-level
# function `anon_1` is `$:anon_1`, and a `where` helper `anon_1` of `k` is
# `$:k$where$anon_1`, which holds `$anon_1` inside it.  The renaming reads
# whole WAT identifiers, so neither is renamed.  The cells cross the name
# with where it is declared and with the two modules above.


def _user_named_program(module: str, name: str, place: str) -> str:
    head = _MOVES_UP if module == "drop_moves_up" else ""
    fns = [_fn(f"fn {name}_{i}(@Int -> @Int)", f"@Int.0 + {i + 1}")
           for i in (0, 1)]
    body = f"{name}_0(@Int.0) * 10 + {name}_1(@Int.0)"
    if place == "where_helper":
        return head + _fn("public fn k(@Int -> @Int)", body,
                          tail=_where(*fns)) + "\n" + _fn(
            "public fn main(-> @Int)", "7")
    return (head + "".join(f"private {fn}\n" for fn in fns)
            + _fn("public fn k(@Int -> @Int)", body) + "\n"
            + _fn("public fn main(-> @Int)", "7"))


@pytest.mark.parametrize("module", ["no_drop", "drop_moves_up"])
@pytest.mark.parametrize("place", ["where_helper", "top_level"])
@pytest.mark.parametrize("name", ["anon", "closure_sig"])
def test_a_user_s_name_is_not_renamed(
        name: str, place: str, module: str) -> None:
    """`k` calls its two functions, each by its own name, after the drop
    renames `h`'s closure and its type."""
    compiled = pipeline.compile(_user_named_program(module, name, place))
    assert compiled.ok, [d.format() for d in compiled.diagnostics]
    if module == "drop_moves_up":
        assert "f" in compiled.result.dropped_fns
        assert "(elem (i32.const 0) func $anon_0)" in compiled.wat
        assert "call_indirect (type $closure_sig_0)" in compiled.wat
    assert pipeline.run(compiled, "k", [5]).execution.value == 67
