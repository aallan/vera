"""A diagnostic's text is built from its site's own facts (#1953).

A diagnostic is built at its site from fixed text and a few values, and at
five sites the text stated something the site's own facts do not support:

- #1910, E613: the fix rewrote the call's arguments whenever any parameter
  held a type variable, so for a variable no parameter holds the edit it
  named could not clear the error.  The fix now traces the failing variable
  back to the root call's (`vera.typed._failing_root_variables`) and
  rewrites only the arguments whose parameters hold it, names the
  parameter or the binding for a variable no parameter holds, and names
  the call in a body where no type argument reaches it.
- #1920, E202 and E213: the expected type was rendered with `pretty_type`,
  so a variable the call's inference minted printed by its internal name
  (`Option<T$1>`).  It renders through `_expected_text` (`?`).
- #1923, E506: the rationale named the function boundary as where the
  run-time check stands, at every site.  It names the place the site's
  check stands (`vera.binders.check_place`), which the trap reports.
- E177: the effect and the fix's row were rendered from the resolved type,
  which elides a refinement's predicate (`State<{@Int | ...}>` does not
  parse).  They are written as the program writes them.
- E009: an interpolation's text was quoted raw, so a character with no
  glyph showed as nothing.  It is named by its code point, as E006 names
  it, with E006's remedy.

The `repro` tests pin each member's program and its exact text.  The
parametrised cells are the class instrument: per site, the axis its
mechanism spans, one rule each.
"""

from __future__ import annotations

import re
from pathlib import Path

import pytest

from tests import pipeline
from tests.codegen_helpers import under_handler
from vera import binders
from vera.errors import _name_character

pytestmark = pytest.mark.matrix(decides=[
    "vera/typed.py",
    "vera/checker/calls.py",
    "vera/checker/expressions.py",
    "vera/verifier.py",
    "vera/binders.py",
    "vera/transform.py",
])

ROOT = Path(__file__).resolve().parent.parent

MINTED_NAME = re.compile(r"[A-Za-z?]\$[0-9]")


def _fn(name: str, params: str, ret: str, body: str, *,
        vis: str = "private", forall: str = "", effects: str = "pure",
        ensures: str = "true") -> str:
    head = f"{vis} {forall + ' ' if forall else ''}fn {name}"
    return (f"{head}({params} -> {ret})\n  requires(true)\n"
            f"  ensures({ensures})\n  effects({effects})\n{{\n  {body}\n}}\n")


def _diagnostics(code: str, source: str, stage: str = "check") -> list:  # type: ignore[type-arg]
    result = (pipeline.verify(source) if stage == "verify"
              else pipeline.check(source))
    return [d for d in result.diagnostics if d.error_code == code]


def _the(code: str, source: str, stage: str = "check"):  # type: ignore[no-untyped-def]
    found = _diagnostics(code, source, stage)
    assert found, (code, source)
    return found[0]


def _clean(source: str) -> bool:
    return pipeline.check(source).ok


# =====================================================================
# #1910, E613: the fix names the edit for the variable that failed
# =====================================================================

_R1910 = _fn("f", "@U", "@Tuple<U, Int>", "Tuple(@U.0, 1)",
             forall="forall<T, U where Ord<T>>") + "\n" + _fn(
    "main", "@Unit", "@Int", "match f(5) {\n    _ -> 0\n  }", vis="public")

_PARAM_FIX = ("give 'f' a parameter that carries T ('@T' for example) and "
              "pass it a value at a type that supports 'Ord', Int for "
              "example.")


def test_repro_1910_e613_names_a_parameter_for_a_variable_none_holds() -> None:
    """`T` fails `Ord` at the phantom type and no parameter holds it: the
    fix names a parameter for `T`, never a rewrite of `U`'s argument, and
    given, the parameter clears E613 (at main the fix read "replace 'f(5)'
    with 'f(0)'", and that edit left E613 standing)."""
    fix = _the("E613", _R1910).fix
    assert fix == ("No argument of 'f(5)' fixes T, so the call instantiates "
                   "T at Bool, nothing giving its result a type: "
                   + _PARAM_FIX), fix
    carried = (_R1910.replace("fn f(@U ", "fn f(@T, @U ")
               .replace("f(5)", "f(1, 5)"))
    assert _clean(carried)


#: Each generic shape by where the failing variable stands: the generic's
#: declaration, the call, and the edit the fix must name (a rewritten
#: call, the parameter for each variable no parameter holds, the block, or
#: the call in a body).
_H_ORD = _fn("h", "@A", "@Int", "0", forall="forall<A where Ord<A>>")
_H_HOLE = _fn("h", "@Unit", "@Option<A>", "None",
              forall="forall<A where Ord<A>>")

E613_SHAPES: dict[str, tuple[str, str, tuple[str, str]]] = {
    # A parameter holds the failing variable: the first, a later one, two.
    "first": (_fn("f", "@T, @U", "@Int", "0",
                  forall="forall<T, U where Ord<T>>"),
              "f(true, false)", ("replace", "f(0, false)")),
    "later": (_fn("f", "@T, @U", "@Int", "0",
                  forall="forall<T, U where Ord<U>>"),
              "f(true, false)", ("replace", "f(true, 0)")),
    "two": (_fn("f", "@T, @T", "@Int", "0", forall="forall<T where Ord<T>>"),
            "f(true, false)", ("replace", "f(0, 0)")),
    "one_of_two_held": (_fn("f", "@Option<T>, @U", "@Int", "0",
                            forall="forall<T, U where Ord<T>>"),
                        "f(Some(true), false)", ("replace", "f(Some(0), false)")),
    # No parameter holds it.
    "none": (_fn("f", "@U", "@Int", "0", forall="forall<T, U where Ord<T>>"),
             "f(false)", ("parameter", "T")),
    "none_result_holds_it": (
        _fn("f", "@U", "@Option<T>", "None",
            forall="forall<T, U where Ord<T>>"),
        "f(false)", ("block", "{ let @Option<Int> = f(false); "
                              "@Option<Int>.0 }")),
    "none_result_holds_both": (
        _fn("f", "@U", "@Option<Tuple<T, U>>", "None",
            forall="forall<T, U where Ord<T>>"),
        "f(false)", ("parameter", "T")),
    # The failing variable is a callee's, traced back through the call.
    "traced_held": (_H_ORD + "\n" + _fn(
        "f", "@U, @T", "@Int", "h(@T.0)", forall="forall<T, U>"),
        "f(false, true)", ("replace", "f(false, 0)")),
    "traced_none": (_H_HOLE + "\n" + _fn(
        "f", "@U", "@Int", "let @Option<T> = h(());\n  0",
        forall="forall<T, U>"),
        "f(false)", ("parameter", "T")),
    "traced_fixed_in_body": (_H_ORD + "\n" + _fn(
        "f", "@U", "@Int", "h(true)", forall="forall<U>"),
        "f(false)", ("body", "h(true)")),
    # The callee's variable is one the call in the body leaves open, at the
    # phantom type: no argument of the root call reaches it.
    "traced_open_in_body": (_H_HOLE + "\n" + _fn(
        "f", "@U", "@Int", "h(());\n  0", forall="forall<U>"),
        "f(false)", ("open", "h(())")),
    # The body builds a type from the root's variable that no type passes
    # Ord at: no argument of the root call clears it, Int included.
    "traced_grown": (_H_ORD + "\n" + _fn(
        "f", "@U, @T", "@Int", "h(Some(@T.0))", forall="forall<T, U>"),
        "f(false, true)", ("grown", "h(Some(@T.0))")),
}

#: The edit in the body each body form's fix asks for, as the program
#: makes it.
_BODY_EDITS = {
    "body": ("h(true)", "h(0)"),
    "open": ("h(());", "let @Option<Int> = h(());"),
    "grown": ("h(Some(@T.0))", "h(0)"),
}

#: What each body form's fix must say, the root's rewrite at Int excluded.
_BODY_TEXTS = {
    "body": r"Instantiate 'h' at a type that supports 'Ord' where 'f' calls "
            r"it",
    "open": r"where 'f' calls it, nothing fixes A, so that call "
            r"instantiates it at Bool.*Fix A where 'f' calls 'h'",
    "grown": r"'f' instantiates it at a type built from one of its own, "
             r"and no type built from others supports 'Ord'",
}


def _e613_program(shape: str) -> str:
    decl, call, _ = E613_SHAPES[shape]
    return decl + "\n" + _fn("main", "@Unit", "@Int",
                             f"let @Int = match {call} {{\n    _ -> 0\n  }};"
                             "\n  @Int.0", vis="public")


def _e613_apply(shape: str, source: str, fix: str) -> str:
    """*source* with *fix* applied as its text says."""
    _, call, (form, _) = E613_SHAPES[shape]
    if form == "replace":
        (old, new), = re.findall(r"replace '([^']+)' with '([^']+)'", fix)
        return source.replace(old, new)
    if form == "block":
        (block,), = [re.findall(r"`(\{ let [^`]+ \})`", fix)]
        return source.replace(f"match {call} {{", f"match {block} {{")
    if form == "parameter":
        names = re.search(r"give 'f' a parameter (?:that carries|for each "
                          r"of) ([A-Z, ]+?) \(", fix)
        assert names, fix
        variables = names.group(1).split(", ")
        params = ", ".join(f"@{v}" for v in variables)
        values = ", ".join("1" for _ in variables)
        return (source.replace("fn f(", f"fn f({params}, ")
                .replace(f"{call}", f"f({values}, {call[2:]}"))
    assert re.search(_BODY_TEXTS[form], fix), fix
    old, new = _BODY_EDITS[form]
    return source.replace(old, new)


@pytest.mark.parametrize("shape", sorted(E613_SHAPES))
def test_e613_names_the_edit_for_the_failing_variable(shape: str) -> None:
    """The rule: the fix's form is the one where the failing variable
    stands (a parameter holds it: the call with those arguments, and only
    those, rewritten; no parameter: a parameter or the block for each
    variable none holds; a body fixes it: the call there), and applied as
    its text says it clears E613."""
    source = _e613_program(shape)
    fix = _the("E613", source).fix
    _, call, (form, written) = E613_SHAPES[shape]
    if form == "replace":
        assert fix.endswith(f": replace '{call}' with '{written}'."), fix
    elif form == "block":
        assert f"`{written}` in the call's place" in fix, fix
    elif form == "parameter":
        assert "replace '" not in fix, fix
        assert f"No argument of '{call}' fixes {written}," in fix, fix
    else:
        assert "replace '" not in fix and "'h'" in fix, fix
        if form == "grown":
            assert "Int" not in fix, fix
    applied = _e613_apply(shape, source, fix)
    assert applied != source, fix
    assert not _diagnostics("E613", applied), fix


# =====================================================================
# #1920, E202 and E213: the expected type names no minted variable
# =====================================================================

_R1920 = (_fn("idg", "@T", "@T", "@T.0", forall="forall<T>") + "\n"
          + _fn("pick", "@U, @U", "@U", "@U.0", forall="forall<U>") + "\n"
          + _fn("main", "@Int", "@Int", "pick(idg(None), 1)", vis="public"))


def test_repro_1920_e202_expected_type_names_no_minted_variable() -> None:
    """At main: "expected Option<T$1>", a variable no program wrote."""
    assert _the("E202", _R1920).description == (
        "Argument 1 of 'pick' has type Int, expected Option<?>.")


def test_repro_1920_e213_expected_type_names_no_minted_variable() -> None:
    """The constructor's form of the same slot (at main "Option<T$3>")."""
    source = ("private data Q2<B> { MkQ2(B, B) }\n\n"
              + _fn("idg", "@T", "@T", "@T.0", forall="forall<T>") + "\n"
              + _fn("main", "@Int", "@Int",
                    "match MkQ2(idg(None), 1) {\n    _ -> 0\n  }",
                    vis="public"))
    assert _the("E213", source).description == (
        "Constructor 'MkQ2' field 1 has type Int, expected Option<?>.")


_MINTED_HELPERS = (
    "type Endo<T> = fn(T -> T) effects(pure);\n\n"
    "private data Q2<B> { MkQ2(B, B) }\n\n"
    + _fn("mkf", "@Unit", "@Endo<T>", "fn(@T -> @T) effects(pure) { @T.0 }",
          forall="forall<T>") + "\n"
    + _fn("mk", "@Array<T>", "@T", "@Array<T>.0[0]", forall="forall<T>")
    + "\n"
    + _fn("idg", "@T", "@T", "@T.0", forall="forall<T>") + "\n"
    + _fn("pick", "@U, @U", "@U", "@U.0", forall="forall<U>") + "\n")

#: Where the minted variable sits in the expected type: the value whose
#: type holds it, and the expected type as the message must render it
#: (``None``: a bare variable unifies with the argument, so no mismatch).
MINTED: dict[str, tuple[str, str | None]] = {
    "bare": ("mk([])", None),
    "option": ("idg(None)", "Option<?>"),
    "array": ("idg([])", "Array<?>"),
    "nested": ("Some(idg([]))", "Option<Array<?>>"),
    "function": ("mkf(())", "fn(? -> ?) effects(pure)"),
}

MISMATCH_SLOTS = {
    "E202": ("let @Int = pick({value}, true);",
             "Argument 1 of 'pick' has type Bool, expected {expected}."),
    "E213": ("let @Q2<Int> = MkQ2({value}, true);",
             "Constructor 'MkQ2' field 1 has type Bool, expected {expected}."),
}


@pytest.mark.parametrize("where", sorted(MINTED))
@pytest.mark.parametrize("code", sorted(MISMATCH_SLOTS))
def test_the_expected_type_renders_a_minted_variable_as_unknown(
        code: str, where: str) -> None:
    """The rule: no diagnostic's text names a minted variable, and the
    expected slot renders each one as `?`, at the top and nested."""
    value, expected = MINTED[where]
    body, message = MISMATCH_SLOTS[code]
    source = _MINTED_HELPERS + _fn(
        "main", "@Int", "@Int", body.format(value=value) + "\n  0",
        vis="public")
    diagnostics = pipeline.check(source).diagnostics
    for d in diagnostics:
        for text in (d.description, d.rationale, d.fix):
            assert not MINTED_NAME.search(text or ""), (d.error_code, text)
    if expected is not None:
        assert message.format(expected=expected) in [
            d.description for d in diagnostics if d.error_code == code]


#: A built-in's variable no parameter of the call mentions (`map_new`'s
#: `K` and `V`, minted `K#b#f3`): the call leaves it open, so the expected
#: slot renders it `?` too, the ability operation's (E241) included.
FREE_BUILTIN: dict[str, tuple[str, str]] = {
    "map": ("map_new()", "Map<?, ?>"),
    "nested": ("Some(map_new())", "Option<Map<?, ?>>"),
}

FREE_SLOTS = {
    **MISMATCH_SLOTS,
    "E241": ("let @Bool = eq({value}, true);",
             "Argument 1 of 'eq' has type Bool, expected {expected}."),
}


@pytest.mark.parametrize("where", sorted(FREE_BUILTIN))
@pytest.mark.parametrize("code", sorted(FREE_SLOTS))
def test_the_expected_type_renders_a_free_builtin_variable_as_unknown(
        code: str, where: str) -> None:
    """At main, `eq(map_new(), true)` read "expected Map<K, V>", naming
    variables the program never wrote."""
    value, expected = FREE_BUILTIN[where]
    body, message = FREE_SLOTS[code]
    source = _MINTED_HELPERS + _fn(
        "main", "@Int", "@Int", body.format(value=value) + "\n  0",
        vis="public")
    assert message.format(expected=expected) in [
        d.description for d in pipeline.check(source).diagnostics
        if d.error_code == code]

def test_every_expected_slot_of_a_call_mismatch_renders_through_one_reader() -> None:
    """The census: each mismatch in `vera/checker/calls.py` that renders a
    parameter's or a field's expected type does so through
    `_expected_text`, the one reader that hides a minted variable; none
    through `pretty_type` itself."""
    text = (ROOT / "vera" / "checker" / "calls.py").read_text(encoding="utf-8")
    assert not re.search(r'expected "\s*\n\s*f"\{pretty_type\((param|field)_ty\)\}',
                         text)
    assert len(re.findall(r'f"\{_expected_text\((param|field)_ty\)\}\.",',
                          text)) == 5


# =====================================================================
# #1923, E506: the rationale names where the run-time check stands
# =====================================================================

_POS = "type PosInt = { @Int | @Int.0 > 0 };\n\n"
_V = "float_to_int(@Float64.0)"


def _go(body: str, ret: str = "@Int", effects: str = "pure") -> str:
    return _fn("go", "@Float64", ret, body, vis="public", effects=effects)


_R1923 = _POS + _go(
    f"let @Option<PosInt> = Some({_V});\n  match @Option<PosInt>.0 {{\n"
    "    Some(_) -> 1,\n    None -> 0\n  }")


def test_repro_1923_e506_names_the_construction() -> None:
    """At main the rationale named "the function boundary"; the check of
    a constructor's field stands at the construction, where the trap is."""
    d = _the("E506", _R1923, "verify")
    assert d.rationale == (
        "The refinement predicate was not discharged statically: the only "
        "countermodel ran over an opaque stand-in for a value the verifier "
        "cannot translate, or over a value outside its type, which refutes "
        "nothing the program produces.  "
        "Codegen emits a runtime predicate guard at the constructor field "
        "itself, so the narrowing is checked at run time (Tier 3) rather "
        "than silently accepted."), d.rationale
    ran = pipeline.run(_R1923, "go", [-2.0])
    assert ran.trap is not None
    assert "Some(…) construction" in str(ran.trap)


_STATE = ("handle[State<PosInt>](@PosInt = {init}) {{\n"
          "    get(@Unit) -> {{ resume({get}) }},\n"
          "    put(@PosInt) -> {{ resume(()) }}{update}\n"
          "  }} in {{\n    put(5);\n    get(())\n  }}")

#: Each site E506 is raised at, by the label its description names: the
#: program that draws it at `go`, which a value of -2.0 violates.
E506_SITES: dict[str, str] = {
    "return type": _go(_V, ret="@PosInt"),
    "call argument": _fn("take", "@PosInt", "@Int", "@PosInt.0")
    + "\n" + _go(f"take({_V})"),
    "constructor field": _R1923[len(_POS):],
    "let binding": _go(f"let @PosInt = {_V};\n  @PosInt.0"),
    "tuple component": _go(f"let @Tuple<PosInt, Int> = Tuple({_V}, 1);\n  0"),
    "array element": _go(f"let @Array<PosInt> = [{_V}];\n  0"),
    "map value": _go(
        f"let @Map<String, PosInt> = map_insert(map_new(), \"k\", {_V});\n"
        "  0"),
    "tuple destructure": _go(
        f"let Tuple<@PosInt, @Int> = Tuple({_V}, 1);\n  @PosInt.0"),
    "ADT sub-pattern bind": _go(
        f"match Some({_V}) {{\n    Some(@PosInt) -> @PosInt.0,\n"
        "    None -> 0\n  }"),
    "closure return": _go(
        "let @Int = apply_fn(fn(@Float64 -> @PosInt) effects(pure) "
        "{ float_to_int(@Float64.0) }, @Float64.0);\n  @Int.0"),
    "closure argument": _go(
        f"apply_fn(fn(@PosInt -> @Int) effects(pure) {{ @PosInt.0 }}, {_V})"),
    "handler state init": _go(_STATE.format(
        init=_V, get="@PosInt.0", update="")),
    "handler state update": _go(_STATE.format(
        init="1", get="@PosInt.0", update=f" with @PosInt = {_V}")),
    "State-op resume": _go(_STATE.format(init="1", get=_V, update="")),
    "State-op argument": _go(f"put({_V});\n  0",
                             effects="<State<PosInt>>"),
    "effect-operation argument": _go(
        f"handle[Exn<PosInt>] {{\n    throw(@PosInt) -> {{ @PosInt.0 }}\n"
        f"  }} in {{\n    throw({_V})\n  }}"),
    "handler clause binder": _go(
        f"handle[Exn<Int>] {{\n    throw(@PosInt) -> {{ @PosInt.0 }}\n"
        f"  }} in {{\n    throw({_V})\n  }}"),
}

@pytest.mark.parametrize("site", ["return type", "call argument",
                                  "closure return"])
def test_a_boundary_site_names_whose_boundary(site: str) -> None:
    """A parameter's or a return's check is a function's own guard: the
    rationale names whose (the callee's for an argument, the closure's for
    a closure's return) and where, from `binders.check_place`."""
    d = _the("E506", _POS + E506_SITES[site], "verify")
    owner = {"return type": "function", "call argument": "callee"}.get(
        site, "closure")
    assert f"at the {owner}'s boundary, where it " in d.rationale, d.rationale
    assert (f"runtime predicate guard {binders.check_place(site)}, so"
            in d.rationale), d.rationale


#: The trap's second line for a check a function's own guard makes: the
#: guard of a parameter or of a return value.
_BOUNDARY_TRAP = re.compile(r"\n\s*(parameter|return value):")


@pytest.mark.parametrize("site", sorted(E506_SITES))
def test_e506_names_the_place_its_check_stands(site: str) -> None:
    """The rule: the rationale names the place a violating value traps, read
    off the site the description names: a function's boundary exactly
    where the trap is a parameter's or a return value's guard, and the site
    itself everywhere else."""
    source = _POS + E506_SITES[site]
    d = _the("E506", source, "verify")
    assert d.description.startswith(
        f"Refinement predicate at a {site} in 'go' "), d.description
    entry = "go"
    if site == "State-op argument":
        # `go` leaves its cell to a handler, which no host has (E914).
        entry = "main"
        source += under_handler("go(@Float64.0)", cell="PosInt", first="1",
                                params="@Float64", returns="Int")
    ran = pipeline.run(source, entry, [-2.0])
    assert ran.trap is not None, site
    sentence = d.rationale.split("Codegen emits", 1)[1]
    if site == "closure argument":
        assert "at the call or at the closure's entry" in sentence, (
            d.rationale)
    elif _BOUNDARY_TRAP.search(str(ran.trap)):
        assert "boundary" in sentence, d.rationale
    else:
        assert "boundary" not in sentence, d.rationale
        assert f"guard at the {site} itself, so" in sentence, d.rationale


#: A closure a variable holds, applied to a narrowed argument: its check
#: stands at the call, where the closure written in place checks at its
#: entry (`E506_SITES["closure argument"]`).
_CLOSURE_HELD = (
    "type Take = fn(PosInt -> Int) effects(pure);\n\n"
    + _fn("use", "@Take, @Float64", "@Int",
          "apply_fn(@Take.0, float_to_int(@Float64.0))")
    + "\n" + _go("use(fn(@PosInt -> @Int) effects(pure) { @PosInt.0 }, "
                 "@Float64.0)"))


@pytest.mark.parametrize("source", [E506_SITES["closure argument"],
                                    _CLOSURE_HELD],
                         ids=["written in place", "held by a variable"])
def test_a_closure_argument_names_both_places(source: str) -> None:
    """A closure argument's check stands at the closure's entry for a
    closure written in place, and at the call for one a variable holds:
    the rationale names both, and the trap is at one of them."""
    d = _the("E506", _POS + source, "verify")
    assert d.description.startswith(
        "Refinement predicate at a closure argument in "), d.description
    assert ("guard where the closure is applied to the argument, at the "
            "call or at the closure's entry, so" in d.rationale), d.rationale
    ran = pipeline.run(_POS + source, "go", [-2.0])
    assert ran.trap is not None
    trap = str(ran.trap)
    assert (_BOUNDARY_TRAP.search(trap)
            or "Refinement violation in closure argument" in trap), trap

# =====================================================================
# E177: the effect reference as the program writes it
# =====================================================================

_R177 = "type Positive = { @Int | @Int.0 > 0 };\n\n" + _fn(
    "f", "@Int", "@Int", "@Int.0", vis="public",
    ensures="old(State<Positive>) == 1")


def test_repro_e177_writes_the_refinement_cell_as_written() -> None:
    """At main: "old(State<{@Int | ...}>) names an effect ...", and the fix
    wrote the row as `effects(<State<{@Int | ...}>>)`, which does not
    parse.  Written as the program writes it, the row clears E177."""
    d = _the("E177", _R177)
    assert d.description == ("old(State<Positive>) names an effect this "
                             "function does not declare. Declared: pure.")
    assert d.fix == ("Add State<Positive> to the effects row — "
                     "effects(<State<Positive>>) — or name a family the row "
                     "already declares.")
    assert _clean(_R177.replace("effects(pure)",
                                "effects(<State<Positive>>)"))


#: The state cell's type as the program writes it, with the declarations
#: it needs.
E177_CELLS: dict[str, tuple[str, str]] = {
    "plain": ("", "Int"),
    "refinement_alias": ("type Positive = { @Int | @Int.0 > 0 };\n\n",
                         "Positive"),
    "inline_refinement": ("", "{ @Int | @Int.0 > 0 }"),
    "parameterised": ("", "Option<Int>"),
}

#: The function's written row, the row the fix must write, and a body
#: that needs the row's own effects.
E177_ROWS: dict[str, tuple[str, str, str]] = {
    "pure": ("pure", "<{cell}>", "@Int.0"),
    "io": ("<IO>", "<IO, {cell}>", "IO.print(\"x\");\n  @Int.0"),
}


@pytest.mark.parametrize("row", sorted(E177_ROWS))
@pytest.mark.parametrize("form", ["old", "new"])
@pytest.mark.parametrize("cell", sorted(E177_CELLS))
def test_e177_writes_the_effect_and_its_row_as_written(
        cell: str, form: str, row: str) -> None:
    """The rule: the description and the fix write the effect as the
    program writes it, the fix's row is the function's own with the effect
    added, and that row, pasted, passes the check."""
    decls, written = E177_CELLS[cell]
    declared, fixed, body = E177_ROWS[row]
    effect = f"State<{written}>"
    source = decls + _fn("f", "@Int", "@Int", body, vis="public",
                         effects=declared,
                         ensures=f"{form}({effect}) == {form}({effect})")
    d = _the("E177", source)
    assert d.description.startswith(f"{form}({effect}) names an effect "), (
        d.description)
    row_text = fixed.format(cell=effect)
    assert f"effects({row_text})" in d.fix, d.fix
    assert MINTED_NAME.search(d.fix) is None
    assert "..." not in d.description + d.fix
    pasted = source.replace(f"effects({declared})", f"effects({row_text})")
    assert _clean(pasted), d.fix


@pytest.mark.parametrize("form", ["old", "new"])
@pytest.mark.parametrize("cell", sorted(E177_CELLS))
def test_e191_in_a_closure_writes_the_binding_as_written(
        cell: str, form: str) -> None:
    """A form in a closure is refused for its place, whatever row the
    closure writes (#2113; it was E177, held to the closure's row, whose fix
    led to E187).  The fix's `let` writes the cell's type as the program
    does, and pasted outside the closure it passes the check."""
    decls, written = E177_CELLS[cell]
    effect = f"State<{written}>"
    closure = ("forall(@Int, 1, fn(@Int -> @Bool) effects(pure) {{ {} }})")
    named = f"{form}({effect})"

    def program(clause: str) -> str:
        return decls + _fn("f", "@Int", "@Int", "@Int.0", vis="public",
                           effects=f"<{effect}>", ensures=clause)

    d = _the("E191", program(closure.format(f"{named} == {named}")))
    assert d.description.startswith(
        f"{named} is written in the body of an anonymous function"), (
        d.description)
    binding = f"let @{written} = {named};"
    assert f"`{binding}`" in d.fix, d.fix
    assert _clean(program(
        "{ " + binding + " " + closure.format("@Int.0 >= 0") + " }")), d.fix


# =====================================================================
# E009: a character with no glyph is named
# =====================================================================

_INTERP = _fn("main", "@Unit", "@Unit",
              "let @Int = 1;\n  IO.print(\"v=\\(TEXT)\")", vis="public",
              effects="<IO>")


def test_repro_e009_names_an_invisible_character() -> None:
    """At main: "Invalid expression in string interpolation: \\(@Int.0 +
    1)" with the no-break space invisible, and a fix about parentheses.
    The character is named, with E006's remedy, which applied parses."""
    source = _INTERP.replace("TEXT", "@Int.0\u00a0+ 1")
    (d,) = pipeline.parse(source).diagnostics
    assert d.error_code == "E009"
    assert d.description == (
        "Invalid expression in string interpolation: \\(@Int.0\u00a0+ 1) "
        "holds U+00A0 (no-break space), a character that is not valid in "
        "Vera source code.")
    assert d.fix == ("Replace U+00A0 (no-break space) with a space: only the "
                     "space, the tab and the newline separate tokens.")
    assert pipeline.parse(source.replace("\u00a0", " ")).ok


#: Every character E006 names by its code point, bar the three that
#: separate tokens (which it never refuses).
INVISIBLE = [chr(c) for c in range(0x110000)
             if not 0xD800 <= c <= 0xDFFF and chr(c) not in "\t\n\r"
             and _name_character(chr(c)).startswith("U+")]

POSITIONS = {"start": "X@Int.0 + 1", "middle": "@Int.0X+ 1",
             "end": "@Int.0 + 1X"}


@pytest.mark.parametrize("position", sorted(POSITIONS))
@pytest.mark.parametrize("char", INVISIBLE, ids=lambda c: f"U+{ord(c):04X}")
def test_e009_names_each_invisible_character(char: str, position: str) -> None:
    """The rule: E009 at the interpolation names the character by its code
    point, and its fix (a space for a whitespace character, else removal),
    applied, parses."""
    source = _INTERP.replace("TEXT", POSITIONS[position].replace("X", char))
    (d,) = pipeline.parse(source).diagnostics
    named = _name_character(char)
    assert d.error_code == "E009"
    assert f" holds {named}, " in d.description, d.description
    if char.isspace():
        assert d.fix.startswith(f"Replace {named} with a space"), d.fix
        applied = source.replace(char, " ")
    else:
        assert d.fix.startswith(f"Remove {named} "), d.fix
        applied = source.replace(char, "")
    assert pipeline.parse(applied).ok
