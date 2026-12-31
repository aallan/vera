"""The differential for #2158: a predicate the verifier holds in a refutation
is one the compiled module checks.

A refinement over a base the solver does not model states nothing to a proof.
A refutation holds its predicate, because a check stops every run in which the
predicate is false (spec §6.4.2).  Where no check is compiled that reason is
gone, and a run that has the value ends with the claim false, so the
refutation has to stand.

`cell` runs both sides of one program: the verifier, watched where it states a
predicate, and code generation, by the record of the checks its module holds.
The program binds one value of a refined type `D`, at one position, and
claims something false about another parameter.  `BASES` is every base a
refinement can be written over, `FORMS` how it is written, `POSITIONS` where
the value is bound, and `PREDICATES` what is said of it.
"""
from __future__ import annotations

from collections.abc import Iterator
from contextlib import contextmanager
from dataclasses import dataclass

import pytest
import z3

from tests import pipeline
from tests.module_fixture_helpers import resolved_module
from vera import ast, types
from vera.smt import SmtContext

pytestmark = pytest.mark.matrix(decides=[
    "vera/smt.py", "vera/verifier.py", "vera/obligations/table.py",
    "vera/codegen/contracts.py", "vera/codegen/functions.py"])


def fn(signature: str, body: str, *, ensures: str = "true",
       effects: str = "pure", visibility: str = "private ") -> str:
    return (f"{visibility}{signature}\n  requires(true)\n"
            f"  ensures({ensures})\n  effects({effects})\n"
            f"{{\n  {body}\n}}\n\n")


@dataclass(frozen=True)
class Base:
    """A base as written, a value of it, the class of its type, and what the
    program declares for it."""

    written: str
    value: str
    kind: type[types.Type]
    declares: str = ""
    row: str = ""
    #: A zero-size base: no slot reads its value and no `let` binds it, so a
    #: parameter of it is not read and a call's result is a statement.
    erased: bool = False


BASES: dict[str, Base] = {
    "Int": Base("Int", "7", types.PrimitiveType),
    "Nat": Base("Nat", "7", types.PrimitiveType),
    "Bool": Base("Bool", "true", types.PrimitiveType),
    "Float64": Base("Float64", "1.5", types.PrimitiveType),
    "String": Base("String", '"a"', types.PrimitiveType),
    "Byte": Base("Byte", "7", types.PrimitiveType),
    "Unit": Base("Unit", "()", types.PrimitiveType, erased=True),
    "function": Base("fn(Int -> Int) effects(pure)",
                     "fn(@Int -> @Int) effects(pure) { @Int.0 }",
                     types.FunctionType),
    "data": Base("Tree", "Leaf(7)", types.AdtType,
                 "private data Tree { Leaf(Int) }\n\n"),
    "array": Base("Array<Int>", "[7]", types.AdtType),
    "array of Byte": Base("Array<Byte>", "[7]", types.AdtType),
    "tuple": Base("Tuple<Int, Bool>", "Tuple(7, true)", types.AdtType),
    "option": Base("Option<Int>", "Some(7)", types.AdtType),
    "option of Byte": Base("Option<Byte>", "Some(7)", types.AdtType),
    "map": Base("Map<Int, Int>", "map_insert(map_new(), 1, 2)",
                types.AdtType),
    "erased": Base("Future<Unit>", "async(())", types.AdtType, row="Async",
                   erased=True),
    "refinement": Base("{ @Byte | !false }", "7", types.RefinedType),
}

#: How `D` is written over the base `%`, whose alias is `W`.  The last is a
#: type variable at the base.
FORMS: dict[str, str] = {
    "inline": "type D = {{ @{written} | {predicate} }};\n\n",
    "alias": "type D = {{ @W | {predicate} }};\n\n",
    "variable": "type R<T> = {{ @T | {predicate} }};\n\ntype D = R<W>;\n\n",
}

#: True of every value, false of every value, and one the solver cannot read.
PREDICATES: dict[str, str] = {
    "true": "true", "false": "false", "unread": "unread(())"}
UNREAD = fn("fn unread(@Unit -> @Bool)", "true")


@dataclass(frozen=True)
class Position:
    """Where the one value of `D` is bound: what precedes `f`, what `f`
    takes, the value it reads, what `go` gives it, and the function a check
    of the binding stands in."""

    declares: str
    takes: str
    body: str
    given: str
    owner: str
    effects: str = ""
    forall: str = ""
    #: `f`'s body over a zero-size base, where the position has one.
    erased: str | None = None
    #: What precedes `f` over a zero-size base, where it is not the same.
    erased_declares: str | None = None


_READ = "let @W = @D.0; 0"
POSITIONS: dict[str, Position] = {
    "parameter": Position("", "@D", _READ, "bring(())", "f", erased="0"),
    "generic": Position(
        "", "@R<T>", "0", "bring(())", "f", forall="forall<T> ",
        erased="0"),
    "result": Position(
        fn("fn g(@W -> @D)", "@W.0"), "@W",
        f"let @D = g(@W.0); {_READ}", "bring(())", "g",
        erased="g(bring(())); 0",
        erased_declares=fn("fn g(@W -> @D)", "{value}", effects="{row}")),
    "unused result": Position(
        fn("fn g(@W -> @D)", "@W.0"), "@W",
        "let @D = g(@W.0); 0", "bring(())", "g"),
    "no result": Position(
        fn("fn g(@W -> @D)", "throw(1)", effects="<Exn<Int>>"), "@W",
        f"let @D = g(@W.0); {_READ}", "bring(())", "g", "Exn<Int>",
        erased="g(bring(())); 0"),
    "let": Position("", "@W", f"let @D = @W.0; {_READ}", "bring(())", "f"),
    "closure": Position(
        "", "@W", f"apply_fn(fn(@D -> @Int) effects(pure) {{ {_READ} }}, "
        "@W.0)", "bring(())", "anon"),
    "field": Position(
        "private data Box { Box(D) }\n\n", "@Box",
        f"match @Box.0 {{ Box(@D) -> {{ {_READ} }} }}", "Box(bring(()))",
        "go"),
    "payload": Position(
        "", "@Option<D>", f"match @Option<D>.0 {{ Some(@D) -> {{ {_READ} }}, "
        "None -> 0 }", "Some(bring(()))", "go"),
    "element": Position(
        "", "@Array<D>", "if array_length(@Array<D>.0) > 0 then "
        "{ let @W = @Array<D>.0[0]; 0 } else { 0 }", "[bring(())]", "go"),
    "component": Position(
        "", "@Tuple<D, Bool>",
        f"let Tuple<@D, @Bool> = @Tuple<D, Bool>.0; {_READ}",
        "Tuple(bring(()), true)", "f"),
}


def _row(*effects: str) -> str:
    named = [e for e in effects if e]
    return f"<{', '.join(named)}>" if named else "pure"


def program_of(base: str, form: str, position: str, predicate: str,
               claim: str) -> str:
    of, at = BASES[base], POSITIONS[position]
    effects = _row(at.effects, of.row)
    declares, body = at.declares, at.body
    if of.erased:
        if at.erased_declares is not None:
            declares = at.erased_declares
        body = at.erased if at.erased is not None else body
    declares = declares.replace("{value}", of.value).replace(
        "{row}", _row(of.row))
    return (
        of.declares + f"type W = {of.written};\n\n"
        + FORMS[form].format(written=of.written,
                             predicate=PREDICATES[predicate])
        + "type Key = Int;\n\n" + UNREAD
        + fn("fn bring(@Unit -> @W)", of.value, effects=_row(of.row))
        + declares
        + fn(f"{at.forall}fn f({at.takes}, @Key -> @Int)", body,
             ensures=claim, effects=effects)
        + fn("fn go(@Unit -> @Int)", f"f({at.given}, 3)", effects=effects,
             visibility="public "))


@contextmanager
def held_predicates() -> Iterator[list[str]]:
    """The predicates the verifier states for a refutation alone, each as
    written, in the order it states them."""
    held: list[str] = []
    of_type = SmtContext._type_facts

    def watched(self, term, ty, **how):  # type: ignore[no-untyped-def]
        facts = of_type(self, term, ty, **how)
        unstated = {fact.get_id() for fact in self._unstated}
        if any(z3.is_implies(fact) and fact.arg(0).get_id() in unstated
               for fact in facts):
            held.append(ast.format_expr(ty.predicate))
        return facts

    with pytest.MonkeyPatch.context() as patch:
        patch.setattr(SmtContext, "_type_facts", watched)
        yield held


@dataclass(frozen=True)
class Cell:
    """One program from both sides."""

    held: bool
    #: Whether the module holds a check of the binding's refinement.
    checked: bool
    #: The status of the claim `f` makes.
    claim: str


def cell(base: str, form: str, position: str, predicate: str) -> Cell | None:
    """The cell, or None for a program the checker refuses, which has no
    run.  A program code generation refuses has no check."""
    def program(said: str, claim: str) -> str:
        return program_of(base, form, position, said, claim)

    with held_predicates() as held:
        verified = pipeline.verify(program(predicate, "@Key.0 == 3"))
    if not verified.ran:
        return None
    (claim,) = [o.status for o in verified.obligations
                if o.kind == "ensures" and o.fn_name == "f"]
    if position == "no result" or (
            BASES[base].erased and form == "variable"
            and position in ("parameter", "generic")):
        # A body that is a `throw` has no value to check, and what stops its
        # run is the throw.  A type variable at a zero-size type gives a
        # parameter code generation raises on.
        checked = False
    elif BASES[base].kind is types.RefinedType:
        # The base's own bindings are checked too, and hold; so a run that
        # traps is stopped by the check of `D`, whose predicate decides
        # nothing about whether it has one.
        compiled = pipeline.compile(program("false", "true"))
        checked = compiled.ok and not pipeline.run(
            program("false", "true"), fn="go").ok
    else:
        compiled = pipeline.compile(program(predicate, "@Key.0 == 3"))
        checked = compiled.ok and any(
            "refine_bind" in check.obligations
            and check.function.startswith(POSITIONS[position].owner)
            for check in compiled.result.emitted_checks)
    return Cell(PREDICATES[predicate] in held, checked, claim)


CELLS = [(base, form, position, predicate)
         for base in BASES for form in FORMS for position in POSITIONS
         for predicate in PREDICATES
         if position != "generic" or form == "variable"]


#: The positions where a predicate a proof is not told is held: a parameter,
#: and a call's result.  Any other binding is of a value a refutation does not
#: rest on, or of one its own row asks about.
HELD_AT = ("parameter", "generic", "result", "unused result")


@pytest.mark.parametrize(("base", "form", "position", "predicate"), CELLS)
def test_a_predicate_a_refutation_holds_is_one_the_module_checks(
    base: str, form: str, position: str, predicate: str,
) -> None:
    found = cell(base, form, position, predicate)
    if found is None:
        return
    assert found.checked or not found.held, found
    if base in ("Byte", "function"):
        # A base no proof is told of.  Checked, it is held where it is bound;
        # not checked, the claim is refuted as it is without the binding.
        assert found.held == (found.checked and position in HELD_AT), found
        if not found.held:
            assert found.claim == "violated", found


def test_the_bases_are_every_kind_there_is() -> None:
    """Each class of type a program can write as a base, and each primitive.
    A type variable is the last of `FORMS`.  `Never` has no value to bind."""
    assert {base.written for base in BASES.values()} >= (
        set(types.PRIMITIVES) - {"Never"})
    written = {kind for kind in vars(types).values()
               if isinstance(kind, type) and issubclass(kind, types.Type)}
    assert {base.kind for base in BASES.values()} == written - {
        types.Type, types.TypeVar, types.UnknownType, types.UnresolvedAdtType}


# =====================================================================
# The programs that were accepted
# =====================================================================


def _claim(program: str) -> str:
    verified = pipeline.verify(program)
    assert verified.ran, verified.checked.errors
    (claim,) = [o.status for o in verified.obligations
                if o.kind == "ensures" and o.fn_name == "f"]
    return claim


def test_repro_2158_a_statement_whose_type_is_a_refined_unit() -> None:
    program = "type U = { @Unit | false };\n\n" + fn(
        "fn mk(@Int -> @U)", "()") + fn(
        "fn f(@Int -> @Int)", "mk(@Int.0); @Int.0",
        ensures="@Int.result < 10", visibility="public ")
    assert _claim(program) == "violated"
    assert pipeline.run(program, fn="f", args=[5]).value == 5
    assert not pipeline.run(program, fn="f", args=[100]).ok


@pytest.mark.parametrize("predicate", ["false", "no(())"])
def test_repro_2158_a_function_type_written_inline(predicate: str) -> None:
    """Nothing checks the postcondition of `f` or the predicate, so the run
    returns with both false."""
    no = fn("fn no(@Unit -> @Bool)", "false", ensures="!@Bool.result")
    of = f"type R = {{ @fn(Int -> Int) effects(pure) | {predicate} }};\n\n"
    given = "fn(@Int -> @Int) effects(pure) { @Int.0 }"
    claim = "string_length(@String.result) < 3"
    parameter = no + of + fn(
        "fn f(@R -> @String)", '"abcdef"', ensures=claim) + fn(
        "fn go(@Unit -> @String)", f"f({given})", visibility="public ")
    result = no + of + fn("fn mk(@Unit -> @R)", given) + fn(
        "fn f(@Unit -> @String)", 'let @R = mk(()); "abcdef"',
        ensures=claim) + fn(
        "fn go(@Unit -> @String)", "f(())", visibility="public ")
    for program in (parameter, result):
        assert _claim(program) == "violated"
        assert pipeline.run(program, fn="go").value == "abcdef"


def test_repro_2158_a_function_type_through_an_alias() -> None:
    """The same refinement over a named function type is checked, so no run
    returns, and the claim is not refuted."""
    program = ("type F = fn(Int -> Int) effects(pure);\n\n"
               "type R = { @F | false };\n\n") + fn(
        "fn f(@R -> @Int)", "1", ensures="@Int.result == 2") + fn(
        "fn go(@Unit -> @Int)", "f(fn(@Int -> @Int) effects(pure) { @Int.0 })",
        visibility="public ")
    assert _claim(program) == "tier3"
    ran = pipeline.run(
        program.replace("@Int.result == 2", "true"), fn="go")
    assert not ran.ok


@pytest.mark.parametrize("base", ["Byte", "F"])
def test_repro_2158_a_call_that_only_throws(base: str) -> None:
    """The type is one the module can check, and the callee has no value for
    it to check."""
    program = ("type F = fn(Int -> Int) effects(pure);\n\n"
               f"type U = {{ @{base} | false }};\n\n") + fn(
        "fn mk(@Int -> @U)", "throw(@Int.0)", effects="<Exn<Int>>") + fn(
        "fn f(@Int -> @Int)", "let @U = mk(@Int.0); @Int.0",
        ensures="@Int.result == @Int.0 + 1", effects="<Exn<Int>>",
        visibility="public ")
    assert _claim(program) == "violated"


def test_repro_2158_an_imported_functions_result_is_checked_there() -> None:
    """The row a call reads is its callee's, whichever module writes it."""
    library = resolved_module(("lib",), (
        "type Low = { @Byte | byte_to_int(@Byte.0) < 100 };\n\n"
        + fn("fn low(@Byte -> @Low)", "@Byte.0", visibility="public ")))
    program = "import lib(low);\n\n" + fn(
        "fn f(@Byte -> @Int)", "byte_to_int(low(@Byte.0))",
        ensures="@Int.result < CLAIM", visibility="public ")
    for claim, status in (("100", "tier3"), ("99", "violated")):
        verified = pipeline.verify(
            program.replace("CLAIM", claim), modules=[library])
        assert verified.ran, verified.checked.errors
        assert [o.status for o in verified.obligations
                if o.kind == "ensures" and o.fn_name == "f"] == [status]


def test_repro_2158_a_call_in_a_contract_reads_its_callees_row() -> None:
    program = ("type Low = { @Byte | byte_to_int(@Byte.0) < 100 };\n\n"
               + fn("fn low(@Byte -> @Low)", "@Byte.0")
               + fn("fn f(@Byte -> @Byte)", "@Byte.0",
                    ensures="byte_to_int(low(@Byte.0)) < CLAIM"))
    assert _claim(program.replace("CLAIM", "100")) == "tier3"
    assert _claim(program.replace("CLAIM", "99")) == "violated"
