"""Class instrument: a `State<T>` or `Exn<T>` whose `T` is a generic's type
parameter is the cell, or the exception, of the type the generic is called at
(spec §7.5.1, §12.4.2).

A clone's text spells its type arguments without a refinement and without a
function type's effect row, which is enough for a value's representation and
not for a cell: the checker holds `State<Pos>` and `State<Int>` apart.  Named
from that text, the clone's cell was one of its own, so what a generic put
never reached the handler around it, and what it threw was not caught.

The matrix crosses the effect, the type argument (`TYPES`), its spelling (the
type itself, an alias of it) and where the generic stands (`PLACES`), each
plain and with a collection at every allocation.

The oracle is the same program with each generic written out by hand at the
type, and both must print the text the values give.  No value is one an unset
cell gives.  A program the checker refuses is recorded with its code.  The
tests above the matrix hold the reported programs, and those that call one
generic at two types a clone's text does not tell apart.
"""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import pytest

from tests import pipeline

pytestmark = pytest.mark.matrix(
    decides=["vera/typed.py", "vera/naming.py", "vera/types.py"])


def _fn(name: str, sig: str, row: str, body: str, *, forall: str = "",
        vis: str = "private") -> str:
    return (f"{vis} {forall}fn {name}({sig})\n  requires(true)\n"
            f"  ensures(true)\n  effects({row})\n{{\n  {body}\n}}\n\n")


def _state(name: str, initial: str, body: str) -> str:
    return (f"handle[State<{name}>](@{name} = {initial}) {{ "
            f"get(@Unit) -> {{ resume(@{name}.0) }}, "
            f"put(@{name}) -> {{ resume(()) }} }} in {{ {body} }}")


def _main(body: str) -> str:
    return _fn("main", "@Unit -> @Unit", "<IO>", f"IO.print({{ {body} }})",
               vis="public")


_ADDER = """\
type Added = fn(Int -> Int) effects(pure);

type Asked = fn(Int -> Int) effects(<IO>);

""" + _fn("adder", "@Int -> @Added", "pure",
          "fn(@Int -> @Int) effects(pure) { @Int.0 + @Int.1 }") + _fn(
    "asker", "@Int -> @Asked", "pure",
    "fn(@Int -> @Int) effects(<IO>) { @Int.0 + @Int.1 }")

#: Puts its argument and gives back what the cell held.
_SWAP = _fn("swap_in", "@T -> @T", "<State<T>>",
            "let @T = get(()); put(@T.1); @T.0", forall="forall<T> ")
_TOSS = _fn("toss", "@T -> @T", "<Exn<T>>", "throw(@T.0)",
            forall="forall<T> ")


# =====================================================================
# The reported programs, and one generic at two types of one spelling
# =====================================================================


def _ran(source: str) -> tuple[object, str]:
    ran = pipeline.run(source)
    return (ran.trap.kind if ran.trap else None, ran.stdout)


def _reported(alias: str, first: str, second: str, shown: str) -> str:
    fill = _fn("fill_with", "@T -> @Unit", "<State<T>>", "put(@T.0)",
               forall="forall<T> ")
    return _ADDER + alias + fill + _main(_state(
        "A", first, f"let @A = {second}; fill_with(@A.0); "
        f"int_to_string({shown})"))


def test_repro_a_generic_puts_a_function_in_its_handlers_cell() -> None:
    """adf06759 prints 7, the handler's initial value, and verifies."""
    assert _ran(_reported(
        "type A = fn(Int -> Int) effects(pure);\n\n", "adder(6)", "adder(40)",
        "apply_fn(get(()), 1)")) == (None, "41")


def test_repro_a_generic_puts_a_refined_value_in_its_handlers_cell() -> None:
    """adf06759 prints 7, the handler's initial value, and verifies."""
    assert _ran(_reported("type A = { @Int | @Int.0 > 0 };\n\n", "7", "41",
                          "get(())")) == (None, "41")


def test_repro_a_generic_throws_to_the_handler_of_its_type() -> None:
    """adf06759 prints -41: the outer `Exn<Int>` handler caught it."""
    inner = ("handle[Exn<A>] { throw(@A) -> { @A.0 } } in "
             "{ let @A = 41; toss(@A.0) }")
    assert _ran("type A = { @Int | @Int.0 > 0 };\n\n" + _TOSS + _main(
        "let @Int = handle[Exn<Int>] { throw(@Int) -> { 0 - @Int.0 } } in "
        f"{{ {inner} }}; int_to_string(@Int.0)")) == (None, "41")


def _two(p: str, q: str, first: tuple[str, str], second: tuple[str, str],
         shown: tuple[str, str]) -> str:
    """`swap_in` at `P` and at `Q`, each under its own handler, twice."""
    swaps = "".join(
        f"let @P = {second[0]}; let @P = swap_in(@P.0); "
        f"let @Q = {second[1]}; let @Q = swap_in(@Q.0); "
        f"IO.print(int_to_string({shown[0]})); IO.print(\",\"); "
        f"IO.print(int_to_string({shown[1]})); IO.print(\",\"); "
        for _ in range(2))
    inner = _fn("inner", "@Unit -> @Unit", "<IO, State<P>, State<Q>>",
                swaps + "()")
    body = _state("P", first[0], _state("Q", first[1], "inner(())"))
    return (_ADDER + f"type P = {p};\n\ntype Q = {q};\n\n" + _SWAP + inner
            + _fn("main", "@Unit -> @Unit", "<IO>", body, vis="public"))


def test_repro_one_generic_at_a_type_and_its_refinement_is_two_cells() -> None:
    """adf06759 prints 2,10,20,10: one clone served both."""
    assert _ran(_two("{ @Int | @Int.0 > 0 }", "Int", ("1", "2"), ("10", "20"),
                     ("@P.0", "@Q.0"))) == (None, "1,2,10,20,")


def test_repro_one_generic_at_two_effect_rows_is_two_cells() -> None:
    """adf06759 traps: one clone served both, and its cell was unset."""
    assert _ran(_two(
        "fn(Int -> Int) effects(pure)", "fn(Int -> Int) effects(<IO>)",
        ("adder(1)", "asker(2)"), ("adder(10)", "asker(20)"),
        ("apply_fn(@P.0, 0)", "apply_fn(@Q.0, 0)"))) == (None, "1,2,10,20,")


def test_repro_one_generic_throws_at_a_type_and_at_its_refinement() -> None:
    """Both handlers stand round each throw, so a clone serving both types
    throws one of the two to the other's handler."""
    pick = _fn("pick", "@Bool -> @Int", "<Exn<P>, Exn<Int>>",
               "let @P = 41; let @Int = 51; "
               "if @Bool.0 then { toss(@P.0) } else { toss(@Int.0) }")
    caught = _fn(
        "caught", "@Bool -> @Int", "pure",
        "handle[Exn<Int>] { throw(@Int) -> { @Int.0 + 200 } } in { "
        "handle[Exn<P>] { throw(@P) -> { @P.0 + 100 } } in { "
        "pick(@Bool.0) } }")
    assert _ran("type P = { @Int | @Int.0 > 0 };\n\n" + _TOSS + pick + caught
                + _main("string_concat(int_to_string(caught(true)), "
                        "int_to_string(caught(false)))")) == (None, "141251")


_WRAPPED = """\
type P = { @Int | @Int.0 > 0 };

private fn boom(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(<Exn<Int>>)
{
  throw(7)
}

private forall<T> fn f(@T -> @Int)
  requires(true)
  ensures(true)
  effects(<Exn<Int>>)
{
  handle[Exn<T>] { throw(@T) -> { 100 } } in { boom(()) }
}

private forall<U> fn g(@U -> @Int)
  requires(true)
  ensures(true)
  effects(<Exn<Int>>)
{
  f(@U.0)
}

private fn direct(@Bool -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  handle[Exn<Int>] { throw(@Int) -> { 200 } } in {
    let @P = 41; let @Int = 51;
    if @Bool.0 then { f(@P.0) } else { f(@Int.0) }
  }
}

private fn wrapped(@Bool -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  handle[Exn<Int>] { throw(@Int) -> { 200 } } in {
    let @P = 41; let @Int = 51;
    if @Bool.0 then { g(@P.0) } else { g(@Int.0) }
  }
}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  IO.print(string_concat(string_concat(int_to_string(direct(true)), int_to_string(direct(false))), string_concat(int_to_string(wrapped(true)), int_to_string(wrapped(false)))))
}
"""


def test_repro_a_call_through_a_generic_that_names_no_cell() -> None:
    """a88080c0 prints 200100100100: `g` at `P` and at `Int` was one copy,
    which called `f` at `Int` for both."""
    assert _ran(_WRAPPED) == (None, "200100200100")


def test_repro_a_cells_generic_that_grows_by_a_refinement_is_refused(
) -> None:
    """a88080c0 stops in the check with E699: `f` at each refinement of `T`
    is another instance, so the instances never end."""
    source = _growing("state_handler", "alias", "direct")
    call = "f(@R<T>.0, @Nat.0 - 1)"
    (found,) = pipeline.check(source).errors
    assert found.error_code == "E139"
    line = source.splitlines()[found.location.line - 1]
    assert line[found.location.column - 1:].startswith(call)
    assert found.fix == ("Call 'f' at the caller's type variable itself, "
                         "not at a refinement of it.")


def test_a_variable_that_reaches_no_cell_may_grow_beside_one_that_does(
) -> None:
    """`U` is no cell's type, so a refinement of it is the same instance."""
    source = ("type R<T> = { @T | true };\n\n" + _TOSS
              + "private forall<T, U> fn f(@T, @U, @Nat -> @Int)\n"
              "  requires(true)\n  ensures(true)\n  decreases(@Nat.0)\n"
              "  effects(<Exn<T>>)\n{\n  if @Nat.0 == 0 then {\n"
              "    throw(@T.0)\n  } else {\n    let @R<U> = @U.0;\n"
              "    f(@T.0, @R<U>.0, @Nat.0 - 1)\n  }\n}\n\n" + _main(
                  "int_to_string(handle[Exn<Int>] { throw(@Int) -> "
                  "{ @Int.0 } } in { f(41, true, 3) })"))
    assert _ran(source) == (None, "41")


@pytest.mark.parametrize("recursion", ["direct", "mutual"])
def test_a_generic_that_names_no_cell_may_grow_by_a_refinement(
        recursion: str) -> None:
    """Its instance at a refinement of `T` is its instance at `T`."""
    assert _ran(_growing("none", "alias", recursion)) == (None, "103")


@pytest.mark.parametrize("helper", ["", "forall<U> "])
def test_repro_a_helpers_handler_is_of_the_enclosing_type(helper: str) -> None:
    """The cell is named in a `where` helper alone, plain or generic, and
    the enclosing generic is called at a type and at its refinement."""
    sig, arg = (("@T, @U -> @T", "@T.0, true") if helper
                else ("@T -> @T", "@T.0"))
    held = _state("T", "@T.0", "let @T = swap_in(@T.0); get(())")
    outer = (
        "private forall<T> fn outer(@T -> @T)\n  requires(true)\n"
        f"  ensures(true)\n  effects(pure)\n{{\n  held({arg})\n}}\n"
        f"where {{\n  {helper}fn held({sig})\n    requires(true)\n"
        f"    ensures(true)\n    effects(pure)\n  {{\n    {held}\n  }}\n}}\n\n")
    source = ("type A = { @Int | @Int.0 > 0 };\n\n" + _SWAP + outer + _main(
        "let @A = 41; let @Int = 51; let @A = outer(@A.0); "
        "let @Int = outer(@Int.0); "
        "string_concat(int_to_string(@A.0), int_to_string(@Int.0))"))
    assert _ran(source) == (None, "4151")


def test_repro_a_modules_generic_and_predicate_name_the_cell(
        tmp_path: Path) -> None:
    """The generic's module gives the refinement's binder alias another
    meaning, and a predicate calls a function of a name another module
    declares: the cell is the caller's type, as it resolved there."""
    positive = _fn("big", "@Int -> @Bool", "pure", "@Int.0 > 0")
    (tmp_path / "cells.vera").write_text(
        "module cells;\n\ntype A = Bool;\n\n"
        + _SWAP.replace("private", "public") + positive
        + "type Big = { @Int | big(@Int.0) };\n\n"
        + _fn("local", "@Unit -> @Int", "pure", _state(
            "Big", "1", "let @Big = 30; let @Big = swap_in(@Big.0); get(())"),
            vis="public"), encoding="utf-8")
    main = tmp_path / "main.vera"
    main.write_text(
        "import cells(swap_in, local);\n\ntype A = Nat;\n\n"
        "type P = { @A | @A.0 > 0 };\n\n"
        + positive.replace("> 0", "> 9") + _main(_state(
            "P", "1", "let @P = 40; let @P = swap_in(@P.0); "
            "string_concat(nat_to_string(get(())), int_to_string(local(())))",
        )), encoding="utf-8")
    ran = pipeline.run(main)
    assert (ran.trap, ran.stdout) == (None, "4030")


def test_a_modules_generic_names_its_own_and_its_callers_cells(
        tmp_path: Path) -> None:
    """A module's generic of `State<T>` and of its own `State<Box>`: a type
    the module declares is the type the caller imports."""
    (tmp_path / "lib.vera").write_text(
        "module lib;\n\npublic data Box {\n  B(Int)\n}\n\n" + _SWAP
        + _fn("both", "@T -> @Unit", "<State<T>, State<Box>>",
              "let @T = swap_in(@T.0); let @Box = swap_in(B(42)); ()",
              forall="forall<T> ", vis="public"), encoding="utf-8")
    main = tmp_path / "main.vera"
    main.write_text(
        "import lib(Box, B, both);\n\ntype P = { @Int | @Int.0 > 0 };\n\n"
        + _main(_state("Box", "B(1)", "let @Int = " + _state(
            "P", "2", "let @P = 9; both(@P.0); get(())")
            + "; match get(()) { B(@Int) -> string_concat("
              "int_to_string(@Int.1), int_to_string(@Int.0)) }")),
        encoding="utf-8")
    ran = pipeline.run(main)
    assert (ran.trap, ran.stdout) == (None, "942")


# =====================================================================
# The matrix
# =====================================================================


@dataclass(frozen=True)
class Kind:
    """A type argument: its text, two values of it, a reader over the slot
    ``SLOT``, and what that gives for each value."""

    type: str
    first: str
    second: str
    show: str
    shows: tuple[str, str]


TYPES: dict[str, Kind] = {
    "int": Kind("Int", "40 + 1", "50 + 1", "int_to_string(SLOT)",
                ("41", "51")),
    "data": Kind("Box", 'B(string_concat("he", "llo"))',
                 'B(string_concat("wo", "rld"))',
                 "match SLOT { B(@String) -> @String.0 }",
                 ("hello", "world")),
    "tuple": Kind("Tuple<Int, String>", 'Tuple(41, string_concat("a", "b"))',
                  'Tuple(51, string_concat("c", "d"))',
                  "match SLOT { Tuple(@Int, @String) -> "
                  "string_concat(int_to_string(@Int.0), @String.0) }",
                  ("41ab", "51cd")),
    "option": Kind("Option<Int>", "Some(40 + 1)", "Some(50 + 1)",
                   "match SLOT { Some(@Int) -> int_to_string(@Int.0), "
                   'None -> "none" }', ("41", "51")),
    "function": Kind("fn(Int -> Int) effects(pure)", "adder(40)", "adder(50)",
                     "int_to_string(apply_fn(SLOT, 1))", ("41", "51")),
    "refined": Kind("{ @Int | @Int.0 > 0 }", "40 + 1", "50 + 1",
                    "int_to_string(SLOT)", ("41", "51")),
}
EFFECTS = ("State", "Exn")
#: The callee of the handler's body; a generic that calls a generic; the
#: handler written inside a generic.
PLACES = ("callee", "chain", "inside")
SPELLINGS = ("written", "alias")


def _generics(effect: str, place: str) -> tuple[str, str]:
    """The program's generic declarations, and the one its body calls."""
    base, name = (_SWAP, "swap_in") if effect == "State" else (_TOSS, "toss")
    if place == "callee":
        return base, name
    if place == "chain":
        return (base + _fn("through", "@T -> @T", f"<{effect}<T>>",
                           f"{name}(@T.0)", forall="forall<T> "), "through")
    if effect == "State":
        sig = "@T, @T, @Bool -> @T"
        held = _state("T", "@T.1", "let @T = swap_in(@T.0); "
                      "if @Bool.0 then { get(()) } else { @T.0 }")
    else:
        sig = "@T -> @T"
        held = "handle[Exn<T>] { throw(@T) -> { @T.0 } } in { toss(@T.0) }"
    return base + _fn("held", sig, "pure", held, forall="forall<T> "), "held"


def _program(effect: str, kind: Kind, spelling: str, place: str,
             by_hand: bool) -> str:
    name = "A" if spelling == "alias" else kind.type
    alias = f"type A = {kind.type};\n\n" if spelling == "alias" else ""
    generics, called = _generics(effect, place)
    if by_hand:
        generics = (generics.replace("forall<T> ", "")
                    .replace("@T", f"@{name}").replace("<T>", f"<{name}>"))
    text = _fn("text", f"@{name} -> @String", "pure",
               kind.show.replace("SLOT", f"@{name}.0"))
    first = f"let @{name} = {kind.first}; "
    second = f"let @{name} = {kind.second}; "
    if place == "inside" and effect == "State":
        held = f"text({called}(@{name}.1, @{name}.0, FLAG))"
        body = (f"{first}{second}string_concat({held.replace('FLAG', 'false')}"
                f", {held.replace('FLAG', 'true')})")
    elif effect == "State":
        body = _state(name, kind.first, f"{second}let @{name} = "
                      f"{called}(@{name}.0); "
                      f"string_concat(text(@{name}.0), text(get(())))")
    else:
        body = f"{first}text({called}(@{name}.0))"
        if place != "inside":
            body = (f"handle[Exn<{name}>] {{ throw(@{name}) -> "
                    f"{{ text(@{name}.0) }} }} in {{ {body} }}")
    return ("private data Box {\n  B(String)\n}\n\n" + _ADDER + alias + text
            + generics + _main(body))


def _outcome(source: str) -> str:
    """What the program prints, how it stopped, or the codes it is refused
    with."""
    compiled = pipeline.compile(source)
    if not compiled.ok:
        return "refused " + " ".join(sorted(
            {d.error_code or "" for d in compiled.diagnostics
             if d.severity == "error"}))
    ran = pipeline.run(compiled, budget_s=60)
    return ran.stdout if ran.trap is None else f"trapped: {ran.trap.kind}"


def _cells() -> Iterator[Any]:
    for effect in EFFECTS:
        for ty in TYPES:
            for spelling in SPELLINGS:
                for place in PLACES:
                    for heap in ("plain", "eager"):
                        yield pytest.param(
                            effect, ty, spelling, place, heap,
                            id=f"{effect}-{ty}-{spelling}-{place}-{heap}")


@pytest.mark.parametrize(("effect", "ty", "spelling", "place", "heap"),
                         list(_cells()))
def test_a_generics_cell_is_the_one_written_out_by_hand(
        effect: str, ty: str, spelling: str, place: str, heap: str,
        monkeypatch: pytest.MonkeyPatch) -> None:
    if heap == "eager":
        monkeypatch.setenv("VERA_EAGER_GC", "1")
    else:
        monkeypatch.delenv("VERA_EAGER_GC", raising=False)
    kind = TYPES[ty]
    got = _outcome(_program(effect, kind, spelling, place, False))
    hand = _outcome(_program(effect, kind, spelling, place, True))
    if spelling == "written" and kind.type.startswith(("fn(", "{")):
        # A slot names a type, and neither of these is a type name.
        assert (got, hand) == ("refused E005",) * 2
        return
    want = "".join(kind.shows) if effect == "State" else kind.shows[0]
    assert (got, hand) == (want, want)


# =====================================================================
# A generic that calls itself at a larger type
# =====================================================================

#: What a call passes for `@T.0`: the binding before it, the argument, and
#: the argument's type as a cell names it.
SHAPES: dict[str, tuple[str, str, str]] = {
    "same": ("", "@T.0", "T"),
    "alias": ("let @R<T> = @T.0; ", "@R<T>.0", "R<T>"),
    "inline": ("", "refine(@T.0)", "R<T>"),
    "twice": ("let @RR<T> = @T.0; ", "@RR<T>.0", "RR<T>"),
    "option": ("let @Option<T> = Some(@T.0); ", "@Option<T>.0", "Option<T>"),
    "inside": ("let @Option<R<T>> = Some(@T.0); ", "@Option<R<T>>.0",
               "Option<R<T>>"),
}
#: Where the recursive generic names the cell, or that it names none.
NAMED = ("state_row", "state_handler", "state_old_new", "exn_row",
         "exn_handler", "none")
#: `f` calls itself; `f` and `g` name the cell; `g` has it in its row alone;
#: `g` names none but calls `f`, which does, and `f` or `g` makes the larger
#: call.
RECURSIONS = ("direct", "mutual", "row_only", "through", "into")


def _under(named: str, ty: str, initial: str, body: str) -> str:
    """*body* under a handler of the cell of *ty*."""
    if named.startswith("state"):
        return _state(ty, initial, body)
    return f"handle[Exn<{ty}>] {{ throw(@{ty}) -> {{ 100 }} }} in {{ {body} }}"


def _growing(named: str, shape: str, recursion: str) -> str:
    """A recursion of three steps, each of which adds one to the 100 its
    last gives, and passes its argument on in *shape*."""
    effect = "State" if named.startswith("state") else "Exn"
    row = "pure" if named in ("none", "state_handler", "exn_handler") else (
        f"<{effect}<T>>")
    use = {"State": "put(@T.0); 100", "Exn": "throw(@T.0)"}[effect]

    def step(name: str, callee: str, passed: str, effects: str, base: str,
             handled: bool) -> str:
        bound, arg, ty = SHAPES[passed]
        call = f"{callee}({arg}, @Nat.0 - 1)"
        if handled:
            call = _under(named, ty, arg, call)
        ensures = ("same(old(State<T>), new(State<T>))"
                   if named == "state_old_new" and effects != "pure"
                   and base != "100" else "true")
        return (f"private forall<T> fn {name}(@T, @Nat -> @Int)\n"
                f"  requires(true)\n  ensures({ensures})\n"
                f"  decreases(@Nat.0)\n  effects({effects})\n{{\n"
                f"  if @Nat.0 == 0 then {{\n    {base}\n  }} else {{\n"
                f"    {bound}let @Int = {call};\n    @Int.0 + 1\n  }}\n}}\n\n")

    base = "100" if named == "none" else (
        use if row != "pure" else _under(named, "T", "@T.0", use))
    handled = row != "pure"
    if recursion == "direct":
        fns = step("f", "f", shape, row, base, handled)
    elif recursion == "mutual":
        fns = (step("f", "g", shape, row, base, handled)
               + step("g", "f", "same", row, base, handled))
    elif recursion == "row_only":
        fns = (step("f", "g", shape, row, base, True)
               + step("g", "f", "same", f"<{effect}<T>>", "100", False))
    else:
        first, second = ((shape, "same") if recursion == "through"
                         else ("same", shape))
        fns = (step("f", "g", first, row, base, handled)
               + step("g", "f", second, "pure", "100", False))
    call = "f(7, 3)"
    if handled:
        call = _under(named, "Int", "7", call)
    return ("type R<T> = { @T | true };\n\n"
            "type RR<T> = { @R<T> | true };\n\n"
            + _fn("refine", "@T -> @{ @T | true }", "pure", "@T.0",
                  forall="forall<T> ")
            + _fn("same", "@T, @T -> @Bool", "pure", "true",
                  forall="forall<T> ")
            + fns + _main(f"int_to_string({call})"))


def _growths() -> Iterator[Any]:
    for named in NAMED:
        for recursion in RECURSIONS:
            if recursion in ("through", "into") and not named.endswith("_handler"):
                continue  # `g` would name the cell, or it is `mutual`.
            if recursion == "row_only" and named == "none":
                continue
            for shape in SHAPES:
                yield pytest.param(named, shape, recursion,
                                   id=f"{named}-{shape}-{recursion}")


@pytest.mark.parametrize(("named", "shape", "recursion"), list(_growths()))
def test_a_recursion_is_refused_where_its_instances_never_end(
        named: str, shape: str, recursion: str) -> None:
    """A call at a larger type is refused, a refinement of `T` being larger
    where the cycle reaches a cell; every other program runs to its
    value."""
    ends = shape == "same" or (named == "none"
                               and shape in ("alias", "inline", "twice"))
    got = _outcome(_growing(named, shape, recursion))
    assert got == ("103" if ends else "refused E139")


# =====================================================================
# A cell's generic called through others
# =====================================================================

#: How a wrapper passes its `@U.0`: as itself, in an `Option`, or beside
#: another variable the callers fix at `Bool`.
PASSES = ("itself", "option", "beside")
#: The wrapper: a function, or a function and the `where` helper that calls.
WRAPPERS = ("function", "helper")


def _wrapped(effect: str, place: str, passed: str, wrapper: str,
             depth: int) -> str:
    """A probe at `P` and one at `Int`, each under a handler of `Int`'s cell
    (and, where the generic has the cell in its row, one of `P`'s), of the
    cell's generic `f` through *depth* wrappers."""
    option = passed == "option"

    def held(ty: str) -> str:
        return f"Option<{ty}>" if option else ty

    def value(ty: str, slot: str) -> str:
        return (f"match {slot} {{ Some(@{ty}) -> @{ty}.0, None -> 0 }}"
                if option else slot)

    y, yp = held("Int"), held("P")
    some = "Some({})" if option else "{}"
    handled = place == "handler"

    def row(ty: str) -> str:
        return f"<{effect}<{y if handled else ty}>>"

    if effect == "Exn":
        out = _fn("out", "@Unit -> @Int", f"<Exn<{y}>>",
                  f"throw({some.format(7)})")
        use = ("handle[Exn<T>] { throw(@T) -> { 100 } } in { out(()) }"
               if handled else "throw(@T.0)")
    else:
        out = _fn("out", "@Unit -> @Int", f"<State<{y}>>",
                  f"put({some.format(9)}); 0")
        use = _state("T", "@T.0", "out(())") if handled else "put(@T.0); 0"
    fns = _fn("f", "@T -> @Int", row("T"), use, forall="forall<T> ")
    called = "f"
    beside = passed == "beside"
    for level in range(depth):
        name = f"g{level}"
        # The wrapper next to `f` passes in the form *passed* names; the one
        # outside it passes on what it is given.
        first = level == 0
        cell = held("U")
        arg = some.format("@U.0") if first else (
            "@U.0, @V.0" if beside else "@U.0")
        call = f"{called}({arg})"
        variables, sig = (("U, V", "@U, @V -> @Int") if beside
                          else ("U", "@U -> @Int"))
        if wrapper == "helper" and first:
            passed_on = "@U.0, @V.0" if beside else "@U.0"
            fns += (f"private forall<{variables}> fn {name}({sig})\n"
                    f"  requires(true)\n  ensures(true)\n"
                    f"  effects({row(cell)})\n{{\n  inside({passed_on})\n}}\n"
                    f"where {{\n  forall<{variables.replace('U', 'W').replace('V', 'X')}>"
                    f" fn inside({sig.replace('@U', '@W').replace('@V', '@X')})\n"
                    f"    requires(true)\n    ensures(true)\n"
                    f"    effects({row(cell.replace('U', 'W'))})\n  {{\n"
                    f"    {call.replace('@U', '@W')}\n  }}\n}}\n\n")
        else:
            fns += _fn(name, sig, row(cell), call,
                       forall=f"forall<{variables}> ")
        called = name

    def at(ty: str) -> str:
        if depth == 0:
            return f"let @{held(ty)} = {some.format(f'@{ty}.0')}; f(@{held(ty)}.0)"
        return f"{called}(@{ty}.0{', true' if beside else ''})"

    inner = (f"let @P = 41; let @Int = 51; "
             f"if @Bool.0 then {{ {at('P')} }} else {{ {at('Int')} }}")
    reads = ""
    if effect == "Exn":
        if not handled:
            inner = f"handle[Exn<{yp}>] {{ throw(@{yp}) -> {{ 100 }} }} in {{ {inner} }}"
        body = (f"int_to_string(handle[Exn<{y}>] {{ throw(@{y}) -> {{ 200 }} }}"
                f" in {{ {inner} }})")
    else:
        for name, ty, base in (("read_int", y, "Int"), ("read_p", yp, "P")):
            reads += _fn(name, "@Unit -> @Int", f"<State<{ty}>>",
                         f"let @{ty} = get(()); {value(base, f'@{ty}.0')}")
        shown = "int_to_string(read_int(()))"
        if handled:
            body = _state(y, some.format(1), f"let @Int = {{ {inner} }}; {shown}")
        else:
            body = _state(y, some.format(1), _state(
                yp, some.format(2), f"let @Int = {{ {inner} }}; "
                f"string_concat({shown}, int_to_string(read_p(())))"))
    return ("type P = { @Int | @Int.0 > 0 };\n\n" + out + fns + reads
            + _fn("probe", "@Bool -> @String", "pure", body)
            + _main("string_concat(probe(true), probe(false))"))


#: At `P` and then at `Int`: whose handler answered, or what the cells hold.
_ANSWERS = {("Exn", "handler"): "200100", ("Exn", "row"): "100200",
            ("State", "handler"): "91", ("State", "row"): "141512"}


def _wrappings() -> Iterator[Any]:
    for effect in EFFECTS:
        for place in ("handler", "row"):
            for depth in (0, 1, 2):
                for passed in PASSES:
                    for wrapper in WRAPPERS:
                        if depth == 0 and (passed == "beside"
                                           or wrapper == "helper"):
                            continue  # No wrapper to pass it or to be one.
                        yield pytest.param(
                            effect, place, passed, wrapper, depth,
                            id=f"{effect}-{place}-{passed}-{wrapper}-{depth}")


@pytest.mark.parametrize(("effect", "place", "passed", "wrapper", "depth"),
                         list(_wrappings()))
def test_a_wrapped_call_reaches_the_cell_the_direct_call_does(
        effect: str, place: str, passed: str, wrapper: str,
        depth: int) -> None:
    direct = _outcome(_wrapped(effect, place, passed, wrapper, 0))
    wrapped = _outcome(_wrapped(effect, place, passed, wrapper, depth))
    assert (wrapped, direct) == (_ANSWERS[effect, place],) * 2
