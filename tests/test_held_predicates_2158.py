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

A call's result is read by the type its callee declares, whichever way the
call names the callee: bare, by the program's own path, or across an import.
A closure's result and an operation's have no callee to read, and nothing is
held of either.  Two kinds of position have no check at the call.  There the
module's side is the check `g` holds for a value it returns, and the predicate
is held:

- `g` only throws ("no result").  It returns no value outside `D`, and no run
  gets past the call, so none reaches the claim.
- The call is written in a clause, `CLAUSES`, and some clauses are not
  compiled.  A clause that never runs has no value outside `D` either.
"""
from __future__ import annotations

from collections.abc import Iterator
from contextlib import contextmanager
from dataclasses import dataclass
from typing import Any

import pytest
import z3

from tests import pipeline
from tests.module_fixture_helpers import resolved_module
from vera import ast, types
from vera.resolver import ResolvedModule
from vera.smt import SmtContext
from vera.verifier import ContractVerifier

pytestmark = pytest.mark.matrix(decides=[
    "vera/smt.py", "vera/verifier.py", "vera/obligations/table.py",
    "vera/codegen/contracts.py", "vera/codegen/functions.py"])


def fn(signature: str, body: str, *, requires: str = "true",
       ensures: str = "true", clause: str = "", effects: str = "pure",
       visibility: str = "private ") -> str:
    """*clause* is written between the `requires` and the `ensures`."""
    return (f"{visibility}{signature}\n  requires({requires})\n{clause}"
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
    requires: str = "true"
    #: A clause of `f` before the claim.
    clause: str = ""
    returns: str = "Int"
    #: Whether `go` calls `f`.  A function that takes a `Never` is not
    #: compiled, and has no caller.
    called: bool = True
    #: The program's first line, where it has one.
    header: str = ""
    #: Whether `g` is a function of the module `lib`.
    imported: bool = False


_G = fn("fn g(@W -> @D)", "@W.0")
_G_ERASED = fn("fn g(@W -> @D)", "{value}", effects="{row}")
_READS = (fn("fn saw(@D -> @Bool)", "true")
          + fn("fn size(@D -> @Nat)", "0"))
_SAW, _SIZE = "saw(g(bring(())))", "size(g(bring(())))"


def _clause(takes: str = "@Unit", given: str = "()", *, declares: str = "",
            **how: Any) -> Position:
    """A position where the call of `g` is written in a clause of `f`."""
    return Position(
        _G + _READS + declares, takes, how.pop("body", "0"), given, "g",
        erased_declares=_G_ERASED + _READS + declares, **how)


#: A call of `g` in each clause, in a function whose clause is compiled and in
#: one whose clause is not: nothing that takes a `Never` is compiled, nor is
#: an `ensures` over a `String` result, nor the predicate a refinement is
#: refined over.
CLAUSES: dict[str, Position] = {
    "requires": _clause(requires=_SAW),
    "requires, not compiled": _clause("@Never", requires=_SAW, called=False),
    "ensures": _clause(clause=f"  ensures({_SAW})\n"),
    "ensures, not compiled": _clause(
        clause=f"  ensures({_SAW})\n", returns="String", body='"a"'),
    "decreases": _clause(clause=f"  decreases({_SIZE})\n"),
    "decreases, not compiled": _clause(
        "@Never", clause=f"  decreases({_SIZE})\n", called=False),
    "predicate": _clause(
        "@P", "true", declares=f"type P = {{ @Bool | {_SAW} }};\n\n"),
    "predicate, not compiled": _clause(
        "@P", "true", declares="type P = { @{ @Bool | "
        f"{_SAW} }} | true }};\n\n"),
}

_READ = "let @W = @D.0; 0"
POSITIONS: dict[str, Position] = {
    "parameter": Position("", "@D", _READ, "bring(())", "f", erased="0"),
    "generic": Position(
        "", "@R<T>", "0", "bring(())", "f", forall="forall<T> ",
        erased="0"),
    "result": Position(
        _G, "@W", f"let @D = g(@W.0); {_READ}", "bring(())", "g",
        erased="g(bring(())); 0", erased_declares=_G_ERASED),
    "unused result": Position(
        _G, "@W", "let @D = g(@W.0); 0", "bring(())", "g"),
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
    "by the program's path": Position(
        _G, "@W", f"let @D = ma::g(@W.0); {_READ}", "bring(())", "g",
        erased="ma::g(bring(())); 0", erased_declares=_G_ERASED,
        header="module ma;\n\n"),
    "imported": Position(
        "", "@W", f"let @D = g(@W.0); {_READ}", "bring(())", "mod$lib$g",
        erased="g(bring(())); 0", imported=True),
    "imported, by path": Position(
        "", "@W", f"let @D = lib::g(@W.0); {_READ}", "bring(())",
        "mod$lib$g", erased="lib::g(bring(())); 0", imported=True),
    "closure's result": Position(
        "type G = fn(W -> D) effects(pure);\n\n", "@G, @W",
        f"let @D = apply_fn(@G.0, @W.0); {_READ}",
        "fn(@W -> @D) effects(pure) { @W.0 }, bring(())", "anon"),
    "operation's result": Position(
        "", "@Unit", f"let @D = get(()); {_READ}", "()", "f",
        "State<D>"),
    **CLAUSES,
}


def _row(*effects: str) -> str:
    named = [e for e in effects if e]
    return f"<{', '.join(named)}>" if named else "pure"


def _types(base: str, form: str, predicate: str) -> str:
    written = BASES[base].written
    return f"type W = {written};\n\n" + FORMS[form].format(
        written=written, predicate=PREDICATES[predicate]) + UNREAD


def modules_of(base: str, form: str, position: str,
               predicate: str) -> list[ResolvedModule]:
    """The module `g` is a function of, where it is imported."""
    of = BASES[base]
    if not POSITIONS[position].imported:
        return []
    g = _G_ERASED if of.erased else _G
    return [resolved_module(("lib",), (
        of.declares.replace("private data", "public data")
        + _types(base, form, predicate)
        + g.replace("private fn", "public fn").replace(
            "{value}", of.value).replace("{row}", _row(of.row))))]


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
    header, data = at.header, of.declares
    if at.imported:
        header = f"import lib(g{', Tree' if data else ''});\n\n"
        data = ""
    return (
        header + data + _types(base, form, predicate)
        + "type Key = Int;\n\n"
        + fn("fn bring(@Unit -> @W)", of.value, effects=_row(of.row))
        + declares
        + fn(f"{at.forall}fn f({at.takes}, @Key -> @{at.returns})", body,
             requires=at.requires, clause=at.clause, ensures=claim,
             effects=effects)
        + fn(f"fn go(@Unit -> @{at.returns})",
             f"f({at.given}, 3)" if at.called else "0", effects=effects,
             visibility="public "))


@contextmanager
def held_predicates(of: str = "f") -> Iterator[list[str]]:
    """The predicates the verifier states for a refutation alone while it
    verifies the function *of*, each as written, in the order it states
    them."""
    held: list[str] = []
    verifying: list[str] = []
    of_type = SmtContext._type_facts
    verify_fn = ContractVerifier._verify_fn

    def within(self, decl, *args, **how):  # type: ignore[no-untyped-def]
        verifying.append(decl.name)
        try:
            return verify_fn(self, decl, *args, **how)
        finally:
            verifying.pop()

    def watched(self, term, ty, **how):  # type: ignore[no-untyped-def]
        facts = of_type(self, term, ty, **how)
        unstated = {fact.get_id() for fact in self._unstated}
        if verifying[-1:] == [of] and any(
                z3.is_implies(fact) and fact.arg(0).get_id() in unstated
                for fact in facts):
            # A function of `lib` is called by its linked name.
            held.append(
                ast.format_expr(ty.predicate).replace("mod$lib$", ""))
        return facts

    with pytest.MonkeyPatch.context() as patch:
        patch.setattr(SmtContext, "_type_facts", watched)
        patch.setattr(ContractVerifier, "_verify_fn", within)
        yield held


@dataclass(frozen=True)
class Cell:
    """One program from both sides."""

    held: bool
    #: Whether the module checks the binding's refinement, or for a call's
    #: result a value its callee returns.
    checked: bool
    #: The status of the claim `f` makes.
    claim: str


def checks(base: str, form: str, position: str, predicate: str) -> bool:
    """Whether the compiled module holds a check of the refinement at
    *position*.  A program code generation refuses holds none."""
    if position == "operation's result":
        # What a handler gives is no declared function's to check.
        return False
    if BASES[base].erased and form == "variable" and position in (
            "parameter", "generic"):
        # A type variable at a zero-size type gives a parameter code
        # generation raises on.
        return False
    if BASES[base].kind is types.RefinedType:
        # The base's own bindings are checked too, and hold; so a run that
        # traps is stopped by the check of `D`, whose predicate decides
        # nothing about whether it has one.
        program = program_of(base, form, position, "false", "true")
        modules = modules_of(base, form, position, "false")
        return pipeline.compile(
            program, modules=modules).ok and not pipeline.run(
                program, fn="go", modules=modules).ok
    compiled = pipeline.compile(
        program_of(base, form, position, predicate, "@Key.0 == 3"),
        modules=modules_of(base, form, position, predicate))
    return compiled.ok and any(
        "refine_bind" in check.obligations
        and check.function.startswith(POSITIONS[position].owner)
        for check in compiled.result.emitted_checks)


def cell(base: str, form: str, position: str, predicate: str) -> Cell | None:
    """The cell, or None for a program the checker refuses, which has no
    run."""
    with held_predicates() as held:
        verified = pipeline.verify(
            program_of(base, form, position, predicate, "@Key.0 == 3"),
            modules=modules_of(base, form, position, predicate))
    if not verified.ran:
        return None
    claim = [o.status for o in verified.obligations
             if o.kind == "ensures" and o.fn_name == "f"][-1]
    return Cell(PREDICATES[predicate] in held, checks(
        base, form, "result" if position in OF_A_SIGNATURE else position,
        predicate), claim)


#: The positions with no check at the call, read by what `g` declares.
OF_A_SIGNATURE = ("no result", *CLAUSES)

CELLS = [(base, form, position, predicate)
         for base in BASES for form in FORMS for position in POSITIONS
         for predicate in PREDICATES
         if position != "generic" or form == "variable"]


#: The positions where a predicate a proof is not told is held: a parameter,
#: and a call's result, wherever the call is written.  Any other binding is of
#: a value a refutation does not rest on, or of one its own row asks about.
HELD_AT = (
    "parameter", "generic", "result", "unused result",
    "by the program's path", "imported", "imported, by path",
    *OF_A_SIGNATURE)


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
    """The verifier reads what `mk` declares and not its body, and no run
    gets past the call, so none makes the claim false."""
    program = ("type F = fn(Int -> Int) effects(pure);\n\n"
               f"type U = {{ @{base} | false }};\n\n") + fn(
        "fn mk(@Int -> @U)", "throw(@Int.0)", effects="<Exn<Int>>") + fn(
        "fn f(@Int -> @Int)", "let @U = mk(@Int.0); @Int.0",
        ensures="CLAIM", effects="<Exn<Int>>",
        visibility="public ") + fn(
        "fn go(@Unit -> @Int)", "handle[Exn<Int>] {\n"
        "    throw(@Int) -> { 0 - @Int.0 }\n  } in {\n    f(7)\n  }",
        visibility="public ")
    assert _claim(program.replace(
        "CLAIM", "@Int.result == @Int.0 + 1")) == "tier3"
    # `f` returns its argument, so a 7 would be a return of `f`.
    ran = pipeline.run(program.replace("CLAIM", "true"), fn="go")
    assert ran.value == -7


def test_repro_2158_an_imported_functions_result_is_checked_there() -> None:
    """The type a call reads is its callee's, whichever module writes it."""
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


def test_repro_2158_a_call_in_a_contract_reads_its_callees_type() -> None:
    program = ("type Low = { @Byte | byte_to_int(@Byte.0) < 100 };\n\n"
               + fn("fn low(@Byte -> @Low)", "@Byte.0")
               + fn("fn f(@Byte -> @Byte)", "@Byte.0",
                    ensures="byte_to_int(low(@Byte.0)) < CLAIM"))
    assert _claim(program.replace("CLAIM", "100")) == "tier3"
    assert _claim(program.replace("CLAIM", "99")) == "violated"


DIGIT = ("type D = { @Byte | byte_to_int(@Byte.0) < 10 };\n\n"
         + fn("fn digit(@Byte -> @D)", "@Byte.0"))


def _codes(program: str) -> list[str]:
    verified = pipeline.verify(program)
    assert verified.ran, verified.checked.errors
    return sorted(d.error_code for d in verified.diagnostics)


def test_repro_2158_a_true_claim_of_a_call_that_is_not_compiled() -> None:
    """An `ensures` over a `String` result is not compiled, so nothing checks
    this one.  It is true of every value `digit` returns."""
    assert _codes(DIGIT + fn(
        "fn label(@Byte -> @String)", '"abcdefghij"',
        ensures="byte_to_int(digit(@Byte.0)) < 10",
        visibility="public ")) == ["E506", "E543"]


def test_repro_2158_a_false_claim_of_a_call_that_is_not_compiled() -> None:
    """The verifier cannot tell this program from the one above without a
    model of `Byte`: at an argument of 12 no value `digit` returns meets the
    claim, or its type.  It is disclosed, and not refused."""
    program = ("type D = { @Byte | byte_to_int(@Byte.0) < 10 };\n\n" + fn(
        "fn digit(@Byte -> @D)", "@Byte.0",
        ensures="byte_to_int(@D.result) == byte_to_int(@Byte.0)") + fn(
        "fn label(@Byte -> @String)", '"abcdefghij"',
        requires="byte_to_int(@Byte.0) == 12",
        ensures="string_length(@String.result) == "
        "byte_to_int(digit(@Byte.0))", visibility="public "))
    assert _codes(program) == ["E506", "E543"]
    assert pipeline.run(program, fn="label", args=[12]).value == "abcdefghij"


def test_repro_2158_the_same_type_serves_a_proof_over_int() -> None:
    """A base the solver models: the result's type is a premise of the proof,
    where the call is not compiled either."""
    verified = pipeline.verify(
        "type F = fn(Int -> Int) effects(pure);\n\n"
        "type D = { @Int | @Int.0 < 10 };\n\n"
        + fn("fn digit(@F, @Int -> @D)", "apply_fn(@F.0, @Int.0)")
        + fn("fn f(@F, @Int -> @String)", '"abcdefghij"',
             ensures="digit(@F.0, @Int.0) < 10", visibility="public "))
    assert [o.status for o in verified.obligations
            if o.kind == "ensures" and o.fn_name == "f"] == ["verified"]


def test_repro_2158_a_parameter_over_never() -> None:
    """A type with no value.  The function is not compiled, and no run calls
    it, so no run makes its claim false."""
    assert _codes("type D = { @Never | false };\n\n" + fn(
        "fn f(@D -> @String)", '"abcdef"',
        ensures="string_length(@String.result) < 3",
        visibility="public ")) == ["E543"]


def test_repro_2158_an_imported_type_written_inline() -> None:
    """Whether a check guards the type is asked of it as its module writes
    it: a refined function type has a check only through an alias."""
    given = "fn(@Int -> @Int) effects(pure) { @Int.0 }"
    for written, status in (("F", "tier3"),
                            ("fn(Int -> Int) effects(pure)", "violated")):
        types_of = ("type F = fn(Int -> Int) effects(pure);\n\n"
                    f"type R = {{ @{written} | false }};\n\n")
        library = resolved_module(("lib",), types_of + fn(
            "fn mk(@Unit -> @R)", given, visibility="public "))
        verified = pipeline.verify("import lib(mk);\n\n" + types_of + fn(
            "fn f(@Unit -> @Int)", "let @R = mk(()); 1",
            ensures="@Int.result == 2", visibility="public "),
            modules=[library])
        assert verified.ran, verified.checked.errors
        assert [o.status for o in verified.obligations
                if o.kind == "ensures" and o.fn_name == "f"] == [status]


def test_repro_2158_a_context_that_cannot_ask_holds_nothing(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Whether a check guards a type is the obligation table's to say.  Where
    nothing answers, no predicate is held and the refutation stands."""
    program = "type U = { @Byte | false };\n\n" + fn(
        "fn mk(@Byte -> @U)", "@Byte.0") + fn(
        "fn f(@Byte -> @Int)", "let @U = mk(@Byte.0); 1",
        ensures="@Int.result == 2")
    assert _claim(program) == "tier3"
    fresh = ContractVerifier._fresh_smt

    def untold(self, *args, **how):  # type: ignore[no-untyped-def]
        smt = fresh(self, *args, **how)
        smt._guarded_type_hook = None
        return smt

    monkeypatch.setattr(ContractVerifier, "_fresh_smt", untold)
    assert _claim(program) == "violated"


# =====================================================================
# A generic function no call instantiates
# =====================================================================

LOW = "type Low = { @Int | @Int.0 < 10 };\n\n"


def _return(program: str) -> tuple[set[str], str, str]:
    """The predicates held while `f` is verified, with the status and the
    code of its refined return's row."""
    with held_predicates() as held:
        verified = pipeline.verify(program)
    assert verified.ran, verified.checked.errors
    # The parameter's own row comes before it.
    row = [o for o in verified.obligations
           if o.kind == "refine_bind" and o.fn_name == "f"][-1]
    return set(held), row.status, row.error_code


def test_repro_2158_a_parameter_of_a_generic_no_call_instantiates() -> None:
    """A generic function with no instance has its refined return decided by
    a path of its own (`_check_generic_refined_return`), over parameters
    declared as every other function's are.  It refuted this return at
    `@D.0 = 10`, which the type refuses."""
    body = "byte_to_int(@D.0)"
    of = ("type D = { @Byte | byte_to_int(@Byte.0) < 10 };\n\n"
          "type Low = { @Int | @Int.0 < LIMIT };\n\n")
    for limit, outcome in (("10", ("tier3", "E506")),
                           ("9", ("violated", "E505"))):
        for forall, takes in (("", "@Bool"), ("forall<T> ", "@T")):
            program = of.replace("LIMIT", limit) + fn(
                f"{forall}fn f({takes}, @D -> @Low)", body)
            assert _return(program)[1:] == outcome, (forall, limit)


@pytest.mark.parametrize("predicate", PREDICATES)
@pytest.mark.parametrize("form", FORMS)
@pytest.mark.parametrize("base", BASES)
def test_a_generic_holds_of_a_parameter_what_any_function_holds(
    base: str, form: str, predicate: str,
) -> None:
    """One parameter of a refined type, in a function and in a generic that
    no call instantiates: the same predicates held, and the same refutations.
    Whether premises that contradict each other prove a claim is not asked
    here."""
    of = BASES[base]
    declares = of.declares + _types(base, form, predicate) + LOW
    (held, status, _), (generic_held, generic_status, _) = (
        _return(declares + fn(f"{forall}fn f({takes}, @D -> @Low)", "11"))
        for forall, takes in (("", "@Bool"), ("forall<T> ", "@T")))
    assert generic_held == held
    assert (generic_status == "violated") == (status == "violated")


def test_repro_2158_a_predicates_binder_is_held_to_no_check() -> None:
    """The binder of a predicate over a refined `Byte` is a value of the
    base that nothing has checked: the table lists no check of a refinement
    over a refinement.  So the division is refuted at 10, which `D` refuses."""
    verified = pipeline.verify(
        "type D = { @Byte | byte_to_int(@Byte.0) < 10 };\n\n"
        "type E = { @D | 100 / (10 - byte_to_int(@D.0)) > 0 };\n\n"
        + fn("fn f(@Int -> @Int)", "@Int.0"))
    assert verified.ran, verified.checked.errors
    assert [(o.status, o.counterexample) for o in verified.obligations
            if o.kind == "div_zero"] == [("violated", {"@D.0": "10"})]
