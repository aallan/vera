"""Class instrument for #2105: a `State<T>` reached under two spellings of
one type is one cell (spec §7.5.1, §12.4.2).

The checker matches a `State<T>` to its handler by the type `T` resolves to.
Code generation named the cell from the type expression as it was written
where that type is a function type, so a handler and a callee that spelled
it with two aliases had a global each, and the callee read one nothing set.

The matrix crosses the cell's type (`TYPES`), the pair of spellings
(`SPELLINGS`), and where the second spelling stands (`PLACES`), the first
standing everywhere else.  Each cell runs plain and with a collection at
every allocation.

The oracle is a run.  Each program puts one value through a callee, swaps it
for another in a function whose contract reads the cell before and after, and
prints what it read each time.  It must print what the program with one
spelling throughout prints, and that is compared with the program's own text.
No value is one an unset cell gives.  The second test is the converse: one
alias name of two types, in two modules, is two cells.  A program the checker
refuses is recorded with its code, and must be refused with it.

A function type or a refinement written in place can stand in an effect and
not in a slot reference (E005), so `_slot` writes the slot by the alias.
"""

from __future__ import annotations

from collections.abc import Callable, Iterator
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import pytest

from tests import pipeline
from tests.codegen_helpers import state_exports

pytestmark = pytest.mark.matrix(decides=["vera/naming.py", "vera/types.py"])


@dataclass(frozen=True)
class Kind:
    """A cell type: its text, three values of it, a reader over the slot
    ``SLOT``, and what that gives for the first two values.  *other* is a
    different type, near it: its text, a value, its reader, and the text."""

    type: str
    first: str
    second: str
    initial: str
    show: str
    shows: tuple[str, str]
    other: tuple[str, str, str, str]


TYPES: dict[str, Kind] = {
    "int": Kind(
        "Int", "40 + 1", "50 + 1", "6 + 1", "int_to_string(SLOT)",
        ("41", "51"), ("Nat", "9", "nat_to_string(SLOT)", "9")),
    "data": Kind(
        "Box", 'B(string_concat("he", "llo"))', 'B(string_concat("wo", "rld"))',
        'B("unset")', "match SLOT { B(@String) -> @String.0 }",
        ("hello", "world"),
        ("Box", "O(9)", "match SLOT { O(@Int) -> int_to_string(@Int.0) }", "9")),
    "tuple": Kind(
        "Tuple<Int, String>", 'Tuple(41, string_concat("he", "llo"))',
        'Tuple(51, string_concat("wo", "rld"))', 'Tuple(7, "unset")',
        "match SLOT { Tuple(@Int, @String) -> "
        "string_concat(int_to_string(@Int.0), @String.0) }",
        ("41hello", "51world"),
        ("Tuple<Int, Int>", "Tuple(4, 5)",
         "match SLOT { Tuple(@Int, @Int) -> int_to_string(@Int.0 + @Int.1) }",
         "9")),
    "option": Kind(
        "Option<Int>", "Some(40 + 1)", "Some(50 + 1)", "Some(7)",
        'match SLOT { Some(@Int) -> int_to_string(@Int.0), None -> "none" }',
        ("41", "51"),
        ("Option<Bool>", "Some(true)",
         'match SLOT { Some(@Bool) -> bool_to_string(@Bool.0), None -> "none" }',
         "true")),
    "function": Kind(
        "fn(Int -> Int) effects(pure)", "adder(40)", "adder(50)", "adder(6)",
        "int_to_string(apply_fn(SLOT, 1))", ("41", "51"),
        ("fn(Int -> String) effects(pure)", "teller(8)",
         "apply_fn(SLOT, 1)", "9")),
    "refined": Kind(
        "{ @Int | @Int.0 > 0 }", "40 + 1", "50 + 1", "6 + 1",
        "int_to_string(SLOT)", ("41", "51"),
        ("{ @Int | @Int.0 > 8 }", "9", "int_to_string(SLOT)", "9")),
}


def _slot(name: str, kind: Kind) -> str:
    """How a slot of the type spelled *name* is written."""
    return "A" if name == kind.type and _in_place_only(kind) else name


def _in_place_only(kind: Kind) -> bool:
    """Whether the type's own text is no type name."""
    return kind.type.startswith(("fn(", "{"))


def _fn(name: str, sig: str, row: str, body: str, *, vis: str = "private",
        ensures: tuple[str, ...] = ("true",)) -> str:
    promises = "".join(f"  ensures({e})\n" for e in ensures)
    return (f"{vis} fn {name}({sig})\n  requires(true)\n{promises}"
            f"  effects({row})\n{{\n  {body}\n}}\n\n")


def _makers(alias: str, result: str, name: str, body: str) -> str:
    """A function that returns a closure over its argument, so an unset
    cell, which is 0, calls no closure that gives its answer."""
    return (f"type {alias} = fn(Int -> {result}) effects(pure);\n\n"
            + _fn(name, f"@Int -> @{alias}", "pure",
                  f"fn(@Int -> @{result}) effects(pure) {{ {body} }}"))


_ADDER = _makers("Added", "Int", "adder", "@Int.0 + @Int.1")
_TELLER = _makers("Told", "String", "teller", "int_to_string(@Int.0 + @Int.1)")


def _show(kind: Kind, name: str) -> str:
    name = _slot(name, kind)
    return _fn("show", f"@{name} -> @String", "pure",
               kind.show.replace("SLOT", f"@{name}.0"))


def _fill(kind: Kind, row: str, vis: str = "private") -> str:
    return _fn("fill", "@Unit -> @Unit", f"<State<{row}>>",
               f"put({kind.first})", vis=vis)


def _swap(kind: Kind, row: str, contract: str, vis: str = "private") -> str:
    return _fn(
        "swap", "@Unit -> @Unit", f"<State<{row}>>", f"put({kind.second})",
        vis=vis, ensures=(
            f'show(old(State<{contract}>)) == "{kind.shows[0]}"',
            f'show(new(State<{contract}>)) == "{kind.shows[1]}"'))


_READS = ("let @String = show(get(())); swap(()); "
          "string_concat(@String.0, show(get(())))")


def _handle(name: str, initial: str, body: str, slot: str = "") -> str:
    slot = slot or name
    return (f"handle[State<{name}>](@{slot} = {initial}) {{ "
            f"get(@Unit) -> {{ resume(@{slot}.0) }}, "
            f"put(@{slot}) -> {{ resume(()) }} }} in {{ {body} }}")


def _main(body: str, row: str = "<IO>") -> str:
    return _fn("main", "@Unit -> @Unit", row, f"IO.print({{ {body} }})",
               vis="public")


Files = dict[str, str]

PLACES = ("handler", "callee", "contract", "entry")


def _one_file(kind: Kind, aliases: str, first: str, second: str,
              place: str) -> Files:
    """The program in one file: *second* at *place*, *first* elsewhere."""
    at = {p: second if p == place else first for p in PLACES}
    decls = (_show(kind, first) + _swap(kind, first, at["contract"])
             + _fill(kind, at["callee"]))
    body = f"fill(()); {_READS}"
    if place == "entry":
        # The row of the function `main`'s handler runs.  A handler takes no
        # function type or refinement written in place (E340).
        handled = (second if _in_place_only(kind) and first == kind.type
                   else first)
        main = _fn("work", "@Unit -> @String", f"<State<{at['entry']}>>",
                   body) + _main(_handle(handled, kind.initial, "work(())"))
    else:
        main = _main(_handle(at["handler"], kind.initial, body,
                             _slot(at["handler"], kind)))
    return {"main": "private data Box {\n  B(String)\n}\n\n" + _ADDER
            + aliases + decls + main}


def _two_files(kind: Kind, place: str) -> Files:
    """The program with an alias `Far` at *place* in a module `far`, and an
    alias `Near` of the same type, in another file, elsewhere."""
    box = "public data Box {\n  B(String)\n}\n\n"
    far = f"type Far = {kind.type};\n\n"
    near = f"type Near = {kind.type};\n\n"
    shown = ("import base(Box);\n\n", _ADDER)
    base = {"base": "module base;\n\n" + box}

    def file(module: str, alias: str, name: str, imports: str,
             body: str) -> str:
        head = f"module {module};\n\n" if module else ""
        return (head + shown[0] + imports + shown[1] + alias
                + _show(kind, name) + body)

    if place == "handler":
        # The module that holds the handler calls the other's functions.
        run = _fn("run", "@Unit -> @String", "pure",
                  _handle("Far", kind.initial, f"fill(()); {_READS}"),
                  vis="public")
        return {**base,
                "near": file("near", near, "Near", "",
                             _fill(kind, "Near", "public")
                             + _swap(kind, "Near", "Near", "public")),
                "far": file("far", far, "Far", "import near(fill, swap);\n\n",
                            run),
                "main": "import far(run);\n\n" + _main("run(())")}
    if place == "callee":
        return {**base,
                "far": file("far", far, "Far", "",
                            _fill(kind, "Far", "public")),
                "main": file("", near, "Near", "import far(fill);\n\n",
                             _swap(kind, "Near", "Near") + _main(_handle(
                                 "Near", kind.initial,
                                 f"fill(()); {_READS}")))}
    if place == "contract":
        return {**base,
                "far": file("far", far, "Far", "",
                            _swap(kind, "Far", "Far", "public")),
                "main": file("", near, "Near", "import far(swap);\n\n",
                             _fill(kind, "Near") + _main(_handle(
                                 "Near", kind.initial,
                                 f"fill(()); {_READS}")))}
    return {**base,
            "far": file("far", far, "Far", "",
                        _fill(kind, "Far", "public")
                        + _swap(kind, "Far", "Far", "public")),
            "main": file("", near, "Near", "import far(fill, swap);\n\n",
                         _fn("work", "@Unit -> @String", "<State<Near>>",
                             f"fill(()); {_READS}")
                         + _main(_handle(
                             "Near", kind.initial, "work(())")))}


#: Each pair's aliases, given the type's text, and its two spellings.
SPELLINGS: dict[str, Callable[[str], tuple[str, str, str]]] = {
    "alias_type": lambda t: (f"type A = {t};\n\n", "A", t),
    "type_alias": lambda t: (f"type A = {t};\n\n", t, "A"),
    "two_aliases": lambda t: (
        f"type A = {t};\n\ntype C = {t};\n\n", "A", "C"),
    "alias_of_alias": lambda t: (
        f"type A = {t};\n\ntype C = A;\n\n", "A", "C"),
}


def _refusal(kind: Kind, spelling: str, place: str) -> str | None:
    """The code the program is refused with, or ``None``: a handler names its
    cell's type, so it takes no function type or refinement written in place
    (E340)."""
    in_handler = ((spelling == "alias_type" and place == "handler")
                  or (spelling == "type_alias"
                      and place in ("callee", "contract")))
    return "E340" if in_handler and _in_place_only(kind) else None


def _write(files: Files, where: Path) -> Path:
    for name, text in files.items():
        (where / f"{name}.vera").write_text(text, encoding="utf-8")
    return where / "main.vera"


def _outcome(files: Files, where: Path) -> str:
    """What the program prints, how it stopped, or the codes it is refused
    with."""
    compiled = pipeline.compile(_write(files, where))
    if not compiled.ok:
        return "refused " + " ".join(sorted(
            {d.error_code or "" for d in compiled.diagnostics
             if d.severity == "error"}))
    ran = pipeline.run(compiled, budget_s=60)
    return ran.stdout if ran.trap is None else f"trapped: {ran.trap.kind}"


# =====================================================================
# The reported program, and one for each place a key was built
# =====================================================================

_SPLIT = _makers("F", "Int", "adder", "@Int.0 + @Int.1") + """\
type G = fn(Int -> Int) effects(pure);

private fn use_g(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(<State<G>>)
{
  apply_fn(get(()), 7)
}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  handle[State<F>](@F = adder(100)) {
    get(@Unit) -> { resume(@F.0) },
    put(@F) -> { resume(()) }
  } in {
    IO.print(int_to_string(use_g(())))
  }
}
"""


def test_repro_2105_two_aliases_of_a_function_type_are_one_cell() -> None:
    """94645e88 prints 7: the callee calls the closure at address 0."""
    ran = pipeline.run(_SPLIT)
    assert (ran.trap, ran.stdout) == (None, "107")
    assert state_exports(pipeline.compile(_SPLIT).result.wasm_bytes) == {
        "fn(Int -> Int) effects(pure)"}


@pytest.mark.parametrize("place", PLACES)
def test_repro_2105_a_second_alias_names_the_cell_at_each_place(
        place: str, tmp_path: Path) -> None:
    kind = TYPES["function"]
    files = _one_file(kind, *SPELLINGS["two_aliases"](kind.type), place)
    assert _outcome(files, tmp_path) == "4151"


def test_repro_2105_an_exception_of_a_second_alias_is_caught() -> None:
    """An `Exn<E>` tag is named by the same function (spec §7.5.1)."""
    source = _makers("F", "Int", "adder", "@Int.0 + @Int.1") + """\
type G = fn(Int -> Int) effects(pure);

private fn fail(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(<Exn<G>>)
{
  throw(adder(100))
}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  IO.print(int_to_string(handle[Exn<F>] { throw(@F) -> { apply_fn(@F.0, 7) } } in { fail(()) }))
}
"""
    ran = pipeline.run(source)
    assert (ran.trap, ran.stdout) == (None, "107")


# =====================================================================
# The matrix
# =====================================================================


def _cells() -> Iterator[Any]:
    for ty in TYPES:
        for spelling in (*SPELLINGS, "two_modules"):
            for place in PLACES:
                for heap in ("plain", "eager"):
                    yield pytest.param(
                        ty, spelling, place, heap,
                        id=f"{ty}-{spelling}-{place}-{heap}")


def _collects(heap: str, patch: pytest.MonkeyPatch) -> None:
    if heap == "eager":
        patch.setenv("VERA_EAGER_GC", "1")
    else:
        patch.delenv("VERA_EAGER_GC", raising=False)


@pytest.mark.parametrize(("ty", "spelling", "place", "heap"), list(_cells()))
def test_two_spellings_of_a_type_name_one_cell(
        ty: str, spelling: str, place: str, heap: str,
        monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    _collects(heap, monkeypatch)
    kind = TYPES[ty]
    if spelling == "two_modules":
        files = _two_files(kind, place)
    else:
        files = _one_file(kind, *SPELLINGS[spelling](kind.type), place)
    got = _outcome(files, tmp_path)
    refused = _refusal(kind, spelling, place)
    if refused is not None:
        assert got == f"refused {refused}"
        return
    alone = f"type A = {kind.type};\n\n"
    one = _outcome(_one_file(kind, alone, "A", "A", place), tmp_path)
    assert (got, one) == ("".join(kind.shows),) * 2


@pytest.mark.parametrize("heap", ["plain", "eager"])
@pytest.mark.parametrize("place", PLACES)
@pytest.mark.parametrize("ty", TYPES)
def test_one_alias_name_of_two_types_is_two_cells(
        ty: str, place: str, heap: str, monkeypatch: pytest.MonkeyPatch,
        tmp_path: Path) -> None:
    """`Cell` is one type in `main` and another in the module it calls, whose
    own cell is live while `main`'s is."""
    _collects(heap, monkeypatch)
    kind = TYPES[ty]
    other, value, show, shown = kind.other
    show = show.replace("SLOT", "@Cell.0")
    module = ("module far;\n\nprivate data Box {\n  O(Int)\n}\n\n" + _TELLER
              + f"type Cell = {other};\n\n"
              + _fn("show", "@Cell -> @String", "pure", show))
    # `reads` returns a String, whose `ensures` is not lowered (E543), so the
    # contract stands on `seen`, which returns Unit.
    seen, sees = "", ""
    if place == "contract":
        seen = _fn("seen", "@Unit -> @Unit", "<State<Cell>>", "()",
                   ensures=(f'show(new(State<Cell>)) == "{shown}"',))
        sees = "seen(()); "
    reads = _fn("reads", "@Unit -> @String", "<State<Cell>>",
                f"{sees}show(get(()))",
                vis="public" if place == "callee" else "private")
    own = _fn("own", "@Unit -> @String", "pure",
              _handle("Cell", value, "reads(())"), vis="public")
    called = "reads" if place == "callee" else "own"
    body = (f"fill(()); let @String = {called}(()); "
            "string_concat(@String.0, show(get(())))")
    if place == "entry":
        main = _fn("work", "@Unit -> @String", "<State<Cell>>", body) + _main(
            _handle("Cell", kind.initial, "work(())"))
    else:
        main = _main(_handle("Cell", kind.initial, body))
    files = {"far": module + seen + reads + own,
             "main": f"import far({called});\n\nprivate data Box {{\n"
                     "  B(String)\n}\n\n" + _ADDER
                     + f"type Cell = {kind.type};\n\n" + _show(kind, "Cell")
                     + _fill(kind, "Cell") + main}
    got = _outcome(files, tmp_path)
    if place == "callee":
        # The module's `reads` needs a handler of another cell.
        assert got == "refused E125"
    else:
        assert got == shown + kind.shows[0]
