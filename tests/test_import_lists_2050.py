"""Every name in an import list names a public function or data type of its
module, or the import is refused for it, once (#2050, spec §8.3.2).

The class is every name in every import list.  The binder resolves each one
once (`vera.binding.ImportTable`; its own cells are
`tests/test_import_table_2050.py`'s), and the checker reports at the import
what names nothing importable: E150 for a private declaration or a `where`
helper, E192 for anything else.  A use of a refused name adds no error.

The matrix crosses the kind of thing named, by public, private or absent
where that applies, with the shape of the import and with how the importer
uses the name.  Each cell holds the program's whole list of diagnostics,
warnings included, with the file and line of each.

A second matrix crosses each kind of name E192 refuses with every reader of
what the name resolved to: a caller, a handler, a closure, a function type, a
contract, an importer.  Each cell is the import's one error, from the check
and from `vera verify`.
"""

from __future__ import annotations

import json
import re
from collections.abc import Callable
from pathlib import Path
from typing import NamedTuple

import pytest

from tests import pipeline
from vera.errors import Diagnostic

pytestmark = pytest.mark.matrix(decides=[
    "vera/binding.py",
    "vera/checker/calls.py",
    "vera/checker/control.py",
    "vera/checker/core.py",
    "vera/checker/expressions.py",
    "vera/checker/modules.py",
    "vera/checker/registration.py",
    "vera/checker/resolution.py",
    "vera/types.py",
])

_C = "\n  requires(true) ensures(true) effects(pure)\n"

_SUP = (
    "module sup;\n"
    f"public fn pub_fn(@Nat -> @Nat){_C}{{ hlp(@Nat.0) }}\n"
    f"where {{ fn hlp(@Nat -> @Nat){_C}{{ @Nat.0 }} }}\n"
    f"private fn priv_fn(@Nat -> @Nat){_C}{{ @Nat.0 }}\n"
    f"public fn other(@Nat -> @Nat){_C}{{ @Nat.0 }}\n"
    "public data PubT { PubC(Int) }\n"
    "private data PrivT { PrivC(Int) }\n"
    "type Ali = Int;\n"
    "effect Eff { op ping(Unit -> Unit); }\n"
    "ability Abi<T> { op abi_op(T -> Int); }\n"
)


def _fn(body: str, *, param: str = "@Unit", row: str = "pure",
        forall: str = "") -> str:
    return (f"public {forall}fn go({param} -> @Int)\n"
            f"  requires(true) ensures(true) effects({row})\n"
            f"{{ {body} }}\n")


def _call(name: str) -> str:
    return _fn(f"nat_to_int({name}(1))")


def _typed(name: str) -> str:
    return _fn("1", param=f"@{name}")


def _built(ctor: str) -> str:
    return _fn(f"match {ctor}(1) {{ {ctor}(@Int) -> @Int.0 }}")


class Kind(NamedTuple):
    """One kind of thing a list names."""

    name: str
    #: The import's error, or ``None`` where the name is bound.
    code: str | None
    #: A function that uses the name.
    use: str
    #: What the module calls it in the error.
    says: str = ""


KINDS: dict[str, Kind] = {
    "public function": Kind("pub_fn", None, _call("pub_fn")),
    "private function": Kind(
        "priv_fn", "E150", _call("priv_fn"), "it is private"),
    "absent function": Kind(
        "pub_fnn", "E192", _call("pub_fnn"), "declares nothing of that name"),
    "where helper": Kind(
        "hlp", "E150", _call("hlp"), "it is a where-helper of 'pub_fn'"),
    "public data type": Kind("PubT", None, _typed("PubT")),
    "constructor with its public type": Kind("PubT", None, _built("PubC")),
    "private data type": Kind(
        "PrivT", "E150", _typed("PrivT"), "it is private"),
    "constructor with its private type": Kind(
        "PrivT", "E150", _built("PrivC"), "it is private"),
    "absent data type": Kind(
        "PubTt", "E192", _typed("PubTt"), "declares nothing of that name"),
    "constructor of a public type": Kind(
        "PubC", "E192", _built("PubC"), "a constructor of 'PubT'"),
    "constructor of a private type": Kind(
        "PrivC", "E192", _built("PrivC"), "a constructor of 'PrivT'"),
    "type alias": Kind("Ali", "E192", _typed("Ali"), "a type alias"),
    "effect in a row": Kind(
        "Eff", "E192", _fn("1", row="<Eff>"), "an effect"),
    "effect performed": Kind(
        "Eff", "E192", _fn("Eff.ping(()); 1", row="<Eff>"), "an effect"),
    "effect handled": Kind(
        "Eff", "E192",
        _fn("handle[Eff] { ping(@Unit) -> { resume(()) } } in { 1 }"),
        "an effect"),
    "effect operation": Kind(
        "ping", "E192", _fn("ping(()); 1"),
        "an operation of the effect 'Eff'"),
    "ability": Kind(
        "Abi", "E192",
        _fn("abi_op(@A.0)", param="@A", forall="forall<A where Abi<A>> "),
        "an ability"),
    "ability operation": Kind(
        "abi_op", "E192", _fn("abi_op(1)"),
        "an operation of the ability 'Abi'"),
    # A built-in's name is in scope without an import, and `sup` declares
    # none of these; the use means the built-in and is right.
    "built-in function": Kind(
        "abs", "E192", _fn("nat_to_int(abs(1))"),
        "declares nothing of that name"),
    "built-in data type": Kind(
        "Option", "E192", _typed("Option<Int>"),
        "declares nothing of that name"),
    "built-in constructor": Kind(
        "Some", "E192",
        _fn("match Some(1) { Some(@Int) -> @Int.0, None -> 0 }"),
        "declares nothing of that name"),
    "built-in effect": Kind(
        "IO", "E192", _fn('IO.print("x"); 1', row="<IO>"),
        "declares nothing of that name"),
}

#: Each shape: the import lines, `{}` being the name, and the line the name
#: is on.
SHAPES: dict[str, tuple[str, int]] = {
    "alone": ("import sup({});\n", 1),
    "beside a bound name": ("import sup(other, {});\n", 1),
    "in a second import": ("import sup(other);\nimport sup({});\n", 2),
    "in both imports": ("import sup({});\nimport sup(other, {});\n", 1),
    "beside a whole-module import": (
        "import sup;\nimport sup({});\n", 2),
}


def _check(tmp_path: Path, files: dict[str, str]) -> list[Diagnostic]:
    pipeline.write_tree(tmp_path, files)
    return list(pipeline.check(tmp_path / "main.vera").diagnostics)


def _where(diags: list[Diagnostic]) -> list[tuple[str | None, str, int]]:
    return [(d.error_code, Path(d.location.file or "?").name, d.location.line)
            for d in diags]


_UNUSED = _fn("1")


#: Every kind, shape, use and holder.  A qualified use is a cell only for a
#: lower-case name: the grammar writes no other after `::` (§8.5.3).
CELLS = [
    (kind, shape, used, holder)
    for kind in KINDS for shape in SHAPES
    for used in ("unused", "bare", "qualified")
    if used != "qualified" or KINDS[kind].name[0].islower()
    for holder in ("entry", "module")
]


@pytest.mark.parametrize(
    ("kind", "shape", "used", "holder"), CELLS,
    ids=["-".join(cell) for cell in CELLS])
def test_a_listed_name_draws_its_one_diagnostic(
    tmp_path: Path, kind: str, shape: str, used: str, holder: str,
) -> None:
    """The import's error, at the import, or nothing: whichever file holds
    the import, and whether or not the file uses the name."""
    cell = KINDS[kind]
    imports, line = SHAPES[shape]
    if used == "qualified":
        body = _fn(f"nat_to_int(sup::{cell.name}(1))")
    else:
        body = cell.use if used == "bare" else _UNUSED
    text = imports.replace("{}", cell.name) + body
    if holder == "module":
        files = {"sup.vera": _SUP, "mid.vera": text,
                 "main.vera": "import mid;\n" + _fn("1").replace("go", "top")}
        file = "mid.vera"
    else:
        files, file = {"sup.vera": _SUP, "main.vera": text}, "main.vera"
    diags = _check(tmp_path, files)
    expected = [] if cell.code is None else [(cell.code, file, line)]
    assert _where(diags) == expected, [d.format() for d in diags]
    if cell.code is not None:
        assert cell.says in diags[0].description
        assert f"'{cell.name}'" in diags[0].description
        assert "'sup'" in diags[0].description


# =====================================================================
# The report's program, and the two names the lookups disagreed on
# =====================================================================

def test_repro_2050_an_absent_name_is_refused_at_the_import(
    tmp_path: Path,
) -> None:
    diags = _check(tmp_path, {
        "sup.vera": _SUP,
        "main.vera": "import sup(pub_fn, no_such_name, NoSuchType);\n"
                     + _call("pub_fn")})
    assert _where(diags) == [("E192", "main.vera", 1)] * 2
    assert "'NoSuchType'" in diags[0].description
    assert "'no_such_name'" in diags[1].description


@pytest.mark.parametrize("used", [False, True])
def test_repro_2050_a_refused_function_is_declared(
    tmp_path: Path, used: bool,
) -> None:
    """`public fn abs` is E151 in its module.  The module declares it, so
    the import that lists it draws nothing."""
    diags = _check(tmp_path, {
        "bad.vera": f"module bad;\npublic fn abs(@Int -> @Int){_C}"
                    "{ @Int.0 }\n",
        "main.vera": "import bad(abs);\n"
                     + (KINDS["built-in function"].use if used else _UNUSED)})
    assert _where(diags) == [("E151", "bad.vera", 2)]


@pytest.mark.parametrize("used", [False, True])
def test_repro_2050_a_refused_data_type_is_declared(
    tmp_path: Path, used: bool,
) -> None:
    """The same for `public data Option`, E158 in its module, and for a use
    of the constructor it would have brought."""
    diags = _check(tmp_path, {
        "bad.vera": "module bad;\npublic data Option<T> { Nope(T) }\n",
        "main.vera": "import bad(Option);\n"
                     + (_built("Nope") if used else _UNUSED)})
    assert _where(diags) == [("E158", "bad.vera", 2)]


def test_repro_2050_a_library_name_is_e154_alone(tmp_path: Path) -> None:
    diags = _check(tmp_path, {
        "sup.vera": _SUP, "main.vera": "import sup(vera_x);\n" + _UNUSED})
    assert _where(diags) == [("E154", "main.vera", 1)]


def test_a_module_that_did_not_resolve_is_the_one_error(
    tmp_path: Path,
) -> None:
    """Nothing says what a missing module declares, so its names draw no
    E192."""
    diags = _check(tmp_path, {
        "main.vera": "import gone(anything);\n" + _UNUSED})
    assert _where(diags) == [("E012", "main.vera", 1)]


# =====================================================================
# What else reads the table: §8.5's rules are as they were
# =====================================================================

_TWO = f"module two;\npublic fn pub_fnn(@Nat -> @Nat){_C}{{ @Nat.0 }}\n"


def test_a_name_one_module_lacks_binds_to_the_one_that_has_it(
    tmp_path: Path,
) -> None:
    diags = _check(tmp_path, {
        "sup.vera": _SUP, "two.vera": _TWO,
        "main.vera": "import sup(pub_fnn);\nimport two(pub_fnn);\n"
                     + _call("pub_fnn")})
    assert _where(diags) == [("E192", "main.vera", 1)]


def test_a_local_declaration_still_takes_a_refused_name(
    tmp_path: Path,
) -> None:
    """The use means the file's own declaration, and is checked as it."""
    own = f"private fn pub_fnn(@Bool -> @Nat){_C}{{ 1 }}\n"
    diags = _check(tmp_path, {
        "sup.vera": _SUP,
        "main.vera": "import sup(pub_fnn);\n" + own + _call("pub_fnn")})
    assert [d.error_code for d in diags] == ["E192", "E202"]


def test_two_suppliers_are_still_ambiguous(tmp_path: Path) -> None:
    three = _TWO.replace("module two", "module three")
    diags = _check(tmp_path, {
        "two.vera": _TWO, "three.vera": three,
        "main.vera": "import two(pub_fnn);\nimport three;\n"
                     + _call("pub_fnn")})
    assert _where(diags) == [("E155", "main.vera", 2)]


@pytest.mark.parametrize(("name", "use", "codes"), [
    ("pub_fn", _call("pub_fn"), []),
    ("priv_fn", _call("priv_fn"), ["E200"]),
    ("priv_fn", _call("sup::priv_fn"), ["E232"]),
    ("hlp", _call("hlp"), ["E178"]),
    ("pub_fnn", _call("sup::pub_fnn"), ["E233"]),
    ("PrivT", _typed("PrivT"), ["E136"]),
    ("Ali", _typed("Ali"), ["E136"]),
    ("Eff", _fn("1", row="<Eff>"), ["E338"]),
])
def test_a_whole_module_import_refuses_nothing_and_a_use_reports(
    tmp_path: Path, name: str, use: str, codes: list[str],
) -> None:
    """With no list to refuse the name in, its use is where it is wrong."""
    diags = _check(tmp_path, {
        "sup.vera": _SUP, "main.vera": "import sup;\n" + use})
    assert [d.error_code for d in diags
            if Path(d.location.file or "?").name == "main.vera"] == codes


def test_repro_2050_e231_suggests_no_name_the_list_cannot_bind(
    tmp_path: Path,
) -> None:
    """The import E231 suggests, and the names it says are imported, are the
    bound ones: written out, it leaves no error."""
    files = {
        "sup.vera": _SUP,
        "main.vera": "import sup(other, nope, PubC);\n"
                     + _call("sup::pub_fn")}
    diags = _check(tmp_path, files)
    assert [d.error_code for d in diags] == ["E192", "E192", "E231"]
    assert "Imported names: ['other']." in diags[2].description
    line = "import sup(other, pub_fn);"
    assert diags[2].fix == f"Change the import to include 'pub_fn': {line}"
    files["main.vera"] = f"{line}\n" + _call("sup::pub_fn")
    assert _check(tmp_path, files) == []


def test_a_qualified_call_outside_the_list_is_e231(tmp_path: Path) -> None:
    diags = _check(tmp_path, {
        "sup.vera": _SUP,
        "main.vera": "import sup(other);\n" + _call("sup::pub_fn")})
    assert _where(diags) == [("E231", "main.vera", 4)]
    assert "import sup(other, pub_fn);" in diags[0].fix


# =====================================================================
# The fix
# =====================================================================

@pytest.mark.parametrize(("listed", "fix"), [
    # Close names first, written as the import that corrects the list.
    ("other, pub_fnn", "import sup(other, pub_fn);"),
    ("PubTt", "import sup(PubT);"),
    ("Pubt", "import sup(PubT);"),
    ("other, PubC", "import sup(PubT, other);"),
    ("PrivC", "public data PrivT"),
    ("Ali", "type Ali = Int;"),
    ("Eff", "effect Eff { ... }"),
    ("ping", "effect Eff { ... }"),
    ("Abi", "ability Abi<T> { ... }"),
    ("abi_op", "ability Abi<T> { ... }"),
    # The close name is listed already, so it is no correction.
    ("pub_fn, pub_fnn", "makes public 'PubT', 'other', 'pub_fn'"),
    # Nothing close: what the module does make public.
    ("zzzzzz", "'PubT', 'other', 'pub_fn'"),
    # A built-in needs no import.
    ("abs", "built in"),
    ("other, IO", "import sup(other);"),
])
def test_the_fix_names_what_to_write(
    tmp_path: Path, listed: str, fix: str,
) -> None:
    diags = [d for d in _check(tmp_path, {
        "sup.vera": _SUP, "main.vera": f"import sup({listed});\n" + _UNUSED})
        if d.error_code == "E192"]
    assert len(diags) == 1
    assert fix in diags[0].fix, diags[0].fix


#: The module the fixes below are applied against: `_SUP`, and kinds of
#: declaration it lacks.
_FIX_SUP = _SUP + (
    f"private fn lone(@Nat -> @Nat){_C}{{ deep(@Nat.0) }}\n"
    f"where {{ fn deep(@Nat -> @Nat){_C}{{ @Nat.0 }} }}\n"
    "type Pair<A, B> = Tuple<A, B>;\n"
    "type Held = Array<PubT>;\n"
    "type Small = { @Nat | other(@Nat.0) < 9 };\n"
    "effect Cel<T> { op grab(Unit -> T); }\n"
    "effect Made { op make(Unit -> PubT); }\n"
    "ability Named<A> { op name_op(A -> Int); }\n"
)

#: Each kind of name E150 and E192 are raised on, as an import lists it.
FIXABLE = [
    "priv_fn", "other, priv_fn", "PrivT", "hlp", "other, hlp", "deep",
    "PubC", "other, PubC", "PrivC",
    "Ali", "other, Ali", "Pair", "Held", "Held, PubT", "Small",
    "Eff", "Cel", "Made", "ping", "grab", "Abi", "Named", "abi_op", "name_op",
    "pub_fnn", "PubTt", "zzzzzz", "other, zzzzzz", "abs", "other, IO",
]


def _follow(fix: str, sup: str, main: str) -> tuple[str, str]:
    """*sup* and *main* with what *fix* says first written into them."""
    header, body = main.split("\n", 1)
    for name in re.findall(r"^Mark '(\w+)' as public", fix):
        return re.sub(rf"private (fn|data) {name}\b",
                      rf"public \1 {name}", sup), main
    if fix.startswith("Lift 'deep' out"):
        block = f"where {{ fn deep(@Nat -> @Nat){_C}{{ @Nat.0 }} }}\n"
        assert block in sup
        return sup.replace(block, "public " + block[8:-3] + "\n"), main
    for name in re.findall(r"declare it 'public data (\w+)'", fix):
        sup = sup.replace(f"private data {name}", f"public data {name}")
    line = re.search(r"'(import [^']*;)'", fix)
    assert line or "remove this import" in fix, fix
    header = line.group(1) if line else ""
    for copy in re.findall(r"your own copy in this file, '([^']*)'", fix):
        head, elided, _ = copy.partition("{ ... }")
        if elided:
            # The reader writes the declaration's body out.
            copy = next(ln for ln in sup.splitlines() if ln.startswith(head))
        body = f"{copy}\n{body}"
    names = re.search(r"It names (.*), which this file has to import", fix)
    for name in re.findall(r"'(\w+)'", names.group(1)) if names else ():
        header += f"\nimport sup({name});"
    return sup, f"{header}\n{body}"


@pytest.mark.parametrize("listed", FIXABLE)
def test_repro_2050_following_the_fix_leaves_no_error(
    tmp_path: Path, listed: str,
) -> None:
    main = f"import sup({listed});\n" + _UNUSED
    diags = _check(tmp_path, {"sup.vera": _FIX_SUP, "main.vera": main})
    assert [d.error_code in ("E150", "E192") for d in diags] == [True]
    sup, main = _follow(diags[0].fix, _FIX_SUP, main)
    after = _check(tmp_path, {"sup.vera": sup, "main.vera": main})
    assert after == [], (diags[0].fix, main, [d.format() for d in after])


@pytest.mark.parametrize(("listed", "without"), [
    ("priv_fn", "remove this import of 'sup'"),
    ("other, priv_fn", "write the import as 'import sup(other);'"),
    ("PrivT", "remove this import of 'sup'"),
    ("deep", "remove this import of 'sup'"),
])
def test_repro_2050_e150_offers_an_import_without_the_name(
    tmp_path: Path, listed: str, without: str,
) -> None:
    """The grammar writes no empty list (§8.3.3), so a list of the one
    refused name goes with its import."""
    diags = _check(tmp_path, {
        "sup.vera": _FIX_SUP,
        "main.vera": f"import sup({listed});\n" + _UNUSED})
    assert diags[0].fix.endswith(f", or {without}.")


@pytest.mark.parametrize(("listed", "head"), [
    ("Cel", "effect Cel<T> { ... }"),
    ("grab", "effect Cel<T> { ... }"),
    ("Named", "ability Named<A> { ... }"),
    ("name_op", "ability Named<A> { ... }"),
    ("Pair", "type Pair<A, B> = Tuple<A, B>;"),
])
def test_repro_2050_a_copy_has_the_declared_head(
    tmp_path: Path, listed: str, head: str,
) -> None:
    diags = _check(tmp_path, {
        "sup.vera": _FIX_SUP,
        "main.vera": f"import sup({listed});\n" + _UNUSED})
    assert diags[0].fix == (
        f"Declare your own copy in this file, '{head}', and remove this "
        f"import of 'sup'.")


@pytest.mark.parametrize(("decl", "listed", "code", "refused"), [
    ("public data Option<T> { Nope(T) }", "Nope", "E158", "Option"),
    ("private data Option<T> { Nope(T) }", "Nope", "E158", "Option"),
    ("data Loose { Nope }", "Nope", "E188", "Loose"),
    ("public data VeraBox { Nope }", "Nope", "E154", "VeraBox"),
    ("type T = Int;\npublic data T { Nope }", "Nope", "E184", "T"),
    ("type Option = Int;", "Option", "E158", "Option"),
    ("type Twice<A, A> = Array<A>;", "Twice", "E184", "Twice"),
    ("effect IO { op ping(Unit -> Unit); }", "IO", "E152", "IO"),
    ("effect IO { op ping(Unit -> Unit); }", "ping", "E152", "IO"),
    ("effect Lib { op vera_x(Unit -> Unit); }", "Lib", "E154", "Lib"),
    ("ability Eq<T> { op eq(T, T -> Bool); }", "Eq", "E185", "Eq"),
    ("ability Eq<T> { op eq(T, T -> Bool); }", "eq", "E185", "Eq"),
    ("ability Own<T> { op eq(T, T -> Bool); }", "Own", "E185", "Own"),
    (f"public fn f(@Nat -> @Nat){_C}{{ @Nat.0 }}\n"
     f"where {{ fn abs(@Nat -> @Nat){_C}{{ @Nat.0 }} }}",
     "abs", "E151", "abs"),
])
def test_repro_2050_a_refused_declaration_is_the_error_to_fix(
    tmp_path: Path, decl: str, listed: str, code: str, refused: str,
) -> None:
    """The module's own check refuses the declaration, so neither a copy nor
    an import of it is offered, and nothing is said of its visibility."""
    diags = _check(tmp_path, {
        "bad.vera": f"module bad;\n{decl}\n",
        "main.vera": f"import bad({listed});\n" + _UNUSED})
    assert code in [d.error_code for d in diags]
    [imported] = [d for d in diags
                  if Path(d.location.file or "?").name == "main.vera"]
    assert imported.error_code in ("E150", "E192")
    assert imported.fix == (
        f"Module 'bad' has an error in its declaration of '{refused}' "
        f"({code}).  Correct that first.")


@pytest.mark.parametrize(("own", "listed", "name"), [
    ("type Ali = Bool;", "Ali", "Ali"),
    ("private data Ali { Mine }", "Ali", "Ali"),
    ("effect Eff { op pong(Unit -> Unit); }", "Eff", "Eff"),
    ("effect Eff { op pong(Unit -> Unit); }", "ping", "Eff"),
    ("ability Abi<T> { op my_op(T -> Int); }", "Abi", "Abi"),
])
def test_repro_2050_no_copy_is_offered_of_what_the_file_declares(
    tmp_path: Path, own: str, listed: str, name: str,
) -> None:
    """A second declaration of the name would be E184."""
    diags = _check(tmp_path, {
        "sup.vera": _SUP,
        "main.vera": f"import sup({listed});\n{own}\n" + _UNUSED})
    assert _where(diags) == [("E192", "main.vera", 1)]
    assert diags[0].fix == (
        f"This file declares its own '{name}': remove this import of 'sup'.")


# =====================================================================
# What a refused name resolves to, and every reader of it
# =====================================================================

class Refused(NamedTuple):
    """One kind of name E192 refuses, as a function `f` uses it."""

    name: str
    #: `f`'s own parameter, effect row and body.
    param: str = "Unit"
    row: str = "pure"
    body: str = "1"
    #: What a caller passes it.
    arg: str = "()"
    #: The type variables `f` is written over, with their constraint.
    over: str = ""


#: A name of a type resolves to a placeholder every type admits, so a caller
#: may pass it anything.
REFUSED: dict[str, Refused] = {
    "function": Refused("gone", body="gone(1)"),
    "data type": Refused("Gone", param="Gone", arg="1"),
    "constructor": Refused("PubC", body="match PubC(1) { PubC(@Int) -> 1 }"),
    "alias": Refused("Ali", param="Ali", arg="1"),
    "effect": Refused("Eff", row="<Eff>"),
    "effect beside a declared one": Refused("Eff", row="<Eff, IO>"),
    "effect performed": Refused("Eff", row="<Eff>", body="Eff.ping(()); 1"),
    "effect operation": Refused("ping", body="ping(()); 1"),
    "ability": Refused(
        "Abi", param="A", arg="1", body="1", over="A where Abi<A>"),
    "ability operation": Refused("abi_op", body="abi_op(1)"),
}


def _sig(name: str, param: str, row: str, body: str, *, over: str = "",
         vis: str = "public", requires: str = "true",
         ensures: str = "true") -> str:
    forall = f"forall<{over}> " if over else ""
    return (f"{vis} {forall}fn {name}(@{param} -> @Int)\n"
            f"  requires({requires}) ensures({ensures}) effects({row})\n"
            f"{{ {body} }}\n")


def _user(k: Refused, vis: str = "private") -> str:
    return _sig("f", k.param, k.row, k.body, over=k.over, vis=vis)


def _with(row: str, *more: str) -> str:
    """*row* with the entries *more*, which it may already have."""
    entries = [] if row == "pure" else row.strip("<>").split(", ")
    entries += [e for e in more if e not in entries]
    return f"<{', '.join(entries)}>" if entries else "pure"


def _known(k: Refused) -> str:
    """*k*'s row without the refused name: all a caller has to permit."""
    return "<IO>" if "IO" in k.row else "pure"


def _caller(k: Refused, row: str, body: str | None = None) -> str:
    return _sig("go", "Unit", row, body or f"f({k.arg})")


_STATE = ("handle[State<Int>](@Int = 0) { get(@Unit) -> { resume(@Int.0) }, "
          "put(@Int) -> { resume(()) } } in { ")


def _closure(k: Refused, row: str) -> str:
    """A closure whose type and literal both use the name, applied under
    *row*.  A constraint is written on a function alone, so the function
    around the closure has the ability's."""
    alias, applied = ("Fx<A>", "Fx<A>") if k.over else ("Fx", "Fx")
    literal = (f"fn(@{k.param} -> @Int) effects({k.row}) "
               f"{{ {k.body} }}")
    held = k.param if k.over else "Unit"
    arg = f"@{k.param}.0" if k.over else k.arg
    return (f"type {alias} = fn({k.param} -> Int) effects({k.row});\n"
            + _sig("go", held, row,
                   f"let @{applied} = {literal}; "
                   f"apply_fn(@{applied}.0, {arg})", over=k.over))


def _parameter(k: Refused, row: str) -> str:
    """A parameter whose function type uses the name, applied, and given a
    function that performs nothing."""
    alias = "Fx<A>" if k.over else "Fx"
    if k.over:
        held = _sig("held", "Fx<A>, @A", row, "apply_fn(@Fx<A>.0, @A.0)",
                    over=k.over, vis="private")
        given = "Int"
    else:
        held = _sig("held", "Fx", row, f"apply_fn(@Fx.0, {k.arg})",
                    vis="private")
        given = k.param
    call = (f"held(fn(@{given} -> @Int) effects(pure) {{ 2 }}"
            f"{', 1' if k.over else ''})")
    return (f"type {alias} = fn({k.param} -> Int) effects({k.row});\n"
            + held + _sig("go", "Unit", row, call))


#: Each reader of what the name resolved to, as the text of the file that
#: imports the name.  A caller permits the declared effects of `f` alone
#: unless the reader says otherwise.
READERS: dict[str, Callable[[Refused], str]] = {
    "its own declaration": lambda k: _user(k, "public"),
    "a caller permitting nothing more":
        lambda k: _user(k) + _caller(k, _known(k)),
    "a caller of another row":
        lambda k: _user(k) + _caller(k, _with(_known(k), "IO", "Random")),
    "a caller of the same row": lambda k: _user(k) + _caller(k, k.row),
    "a handler of another effect": lambda k: _user(k) + _caller(
        k, _known(k), f"{_STATE}f({k.arg}) }}"),
    "a handler of the name": lambda k: _user(k) + _caller(
        k, _known(k),
        f"handle[{k.name if k.name[0].isupper() else 'Eff'}] "
        f"{{ ping(@Unit) -> {{ resume(()) }} }} in {{ f({k.arg}) }}"),
    "a closure's row": lambda k: _closure(k, _known(k)),
    "a closure that calls the function": lambda k: (
        _user(k) + f"type Fx = fn(Unit -> Int) effects({_known(k)});\n"
        + _caller(k, _known(k),
                  f"let @Fx = fn(@Unit -> @Int) effects({_known(k)}) "
                  f"{{ f({k.arg}) }}; apply_fn(@Fx.0, ())")),
    "a function type's row": lambda k: _parameter(k, _known(k)),
    "a where helper": lambda k: (
        _caller(k, _known(k))
        + f"where {{ {_user(k).removeprefix('private ')}}}\n"),
    "a generic function's instance": lambda k: (
        _sig("f", f"T, @{k.param}", k.row, k.body, vis="private",
             over="T" if not k.over else k.over.replace("A ", "T, A ", 1))
        + _caller(k, _known(k), f"f(true, {k.arg})")),
    "a contract that calls the function": lambda k: _user(k) + _sig(
        "go", "Unit", "pure", "1", requires=f"f({k.arg}) > 0"),
    "an async argument": lambda k: _user(k) + _caller(
        k, _with(_known(k), "Async"), f"await(async(f({k.arg})))"),
    "a join of two functions": lambda k: (
        f"type Fx = fn(Unit -> Int) effects({_known(k)});\n" + _user(k)
        + _caller(k, _known(k),
                  f"let @Fx = if true then {{ fn(@Unit -> @Int) "
                  f"effects({k.row}) {{ f({k.arg}) }} }} else {{ "
                  f"fn(@Unit -> @Int) effects(pure) {{ 2 }} }}; "
                  f"apply_fn(@Fx.0, ())")),
    "a quantifier's predicate": lambda k: _user(k) + _caller(
        k, _known(k),
        f"if forall(@Nat, 3, fn(@Nat -> @Bool) effects({k.row}) "
        f"{{ f({k.arg}) > 0 }}) then {{ 1 }} else {{ 0 }}"),
}

#: The reader that is in another file: it imports the function `f`, and not
#: the name `f` was written with.
_IMPORTER = "an importer of the function"

#: What the `IO` beside the name owes on its own: E187 in a contract, and
#: W002 in an `async` argument.
_OWES = {"a contract that calls the function": ["E187"],
         "an async argument": ["W002"]}

READ_CELLS = [(kind, reader) for kind in REFUSED
              for reader in (*READERS, _IMPORTER)
              # A name that is no effect has no handler.
              if reader != "a handler of the name" or "Eff" in
              REFUSED[kind].name]


def _read(kind: str, reader: str, imports: str) -> dict[str, str]:
    k = REFUSED[kind]
    if reader != _IMPORTER:
        return {"sup.vera": _SUP, "main.vera": imports + READERS[reader](k)}
    return {"sup.vera": _SUP, "mid.vera": imports + _user(k, "public"),
            "main.vera": "import mid(f);\n" + _caller(k, _known(k))}


@pytest.mark.parametrize(("kind", "reader"), READ_CELLS,
                         ids=["-".join(cell) for cell in READ_CELLS])
def test_a_reader_of_a_refused_name_adds_no_error(
    tmp_path: Path, kind: str, reader: str,
) -> None:
    """The import's E192, once, from the check and from `vera verify`: no
    program that holds the name is accepted, and none draws a second
    error for it."""
    files = _read(kind, reader, f"import sup({REFUSED[kind].name});\n")
    path = pipeline.write_tree(tmp_path, files)
    checked = pipeline.check(path)
    found = [d.error_code for d in checked.diagnostics]
    owed = _OWES.get(reader, []) if "IO" in REFUSED[kind].row else []
    assert found == ["E192", *owed], [
        d.format() for d in checked.diagnostics]
    assert not checked.ok
    run = pipeline.cli("verify", "--json", str(path))
    said = json.loads(run.stdout)
    assert said["ok"] is False
    assert [d["error_code"]
            for d in said["diagnostics"] + said["warnings"]] == found


#: The same readers of an effect no import lists: each row that names it is
#: an E338, and so is the handler's E330.
UNDECLARED = {
    "alone": Refused("NoEff", row="<NoEff>"),
    "beside a declared one": Refused("NoEff", row="<NoEff, IO>"),
}


@pytest.mark.parametrize("reader", [*READERS, _IMPORTER])
@pytest.mark.parametrize("kind", UNDECLARED)
def test_a_reader_of_an_undeclared_effect_adds_no_error(
    tmp_path: Path, kind: str, reader: str,
) -> None:
    """One error for each place that writes the name, and none for a call
    of what is written with it."""
    k = UNDECLARED[kind]
    if reader == _IMPORTER:
        files = {"mid.vera": _user(k, "public"),
                 "main.vera": "import mid(f);\n" + _caller(k, _known(k))}
    else:
        text = READERS[reader](k).replace("handle[Eff]", "handle[NoEff]")
        files = {"main.vera": text}
    written = sum(text.count("<NoEff") for text in files.values())
    expected = ["E338"] * written
    if reader == "a handler of the name":
        expected.append("E330")
    if "IO" in k.row:
        expected += _OWES.get(reader, [])
    diags = _check(tmp_path, files)
    assert sorted(d.error_code or "" for d in diags) == sorted(expected), [
        d.format() for d in diags]


def test_repro_2150_a_pure_caller_of_a_refused_effect(tmp_path: Path) -> None:
    diags = _check(tmp_path, {
        "sup.vera": _SUP,
        "main.vera": "import sup(Eff);\n" + _fn("1", row="<Eff>")
                     + _caller(REFUSED["effect"], "pure", "go(())").replace(
                         "fn go", "fn top")})
    assert _where(diags) == [("E192", "main.vera", 1)]


def test_repro_2150_a_caller_of_another_row(tmp_path: Path) -> None:
    diags = _check(tmp_path, {
        "sup.vera": _SUP,
        "main.vera": "import sup(Eff);\n" + _fn("1", row="<Eff>")
                     + _caller(REFUSED["effect"], "<IO>", "go(())").replace(
                         "fn go", "fn top")})
    assert _where(diags) == [("E192", "main.vera", 1)]


def test_repro_2150_the_declared_effects_of_the_row_are_still_held(
    tmp_path: Path,
) -> None:
    """The entry that names nothing is passed over, and no other: the `IO`
    beside it is E125 and E122 at a pure caller, and the message prints the
    row as it is written."""
    k = REFUSED["effect beside a declared one"]
    diags = _check(tmp_path, {
        "sup.vera": _SUP,
        "main.vera": "import sup(Eff);\n" + _user(k) + _caller(k, "pure")})
    assert [d.error_code for d in diags] == ["E192", "E125", "E122"]
    assert "requires effects(<Eff, IO>)" in diags[1].description
    assert diags[2].description.endswith("performs effect operations: IO.")


@pytest.mark.parametrize("below", [False, True])
@pytest.mark.parametrize("holder", ["entry", "module"])
def test_repro_2150_a_declared_effect_is_held_to_the_callers_row(
    tmp_path: Path, holder: str, below: bool,
) -> None:
    """An effect the file declares names something, above the function or
    below it, so its callers owe it, in the file and in an importer."""
    k = REFUSED["effect"]
    effect = "effect Eff { op ping(Unit -> Unit); }\n"
    caller = _caller(k, "pure")
    text = _user(k, "public")
    text = text + effect if below else effect + text
    files = ({"main.vera": text + caller} if holder == "entry" else
             {"mid.vera": text, "main.vera": "import mid(f);\n" + caller})
    diags = _check(tmp_path, files)
    assert [d.error_code for d in diags] == ["E340", "E125", "E122"]


def test_repro_2150_a_qualified_effect_name_is_reported_once(
    tmp_path: Path,
) -> None:
    """No effect has a qualified name, so this entry names nothing too."""
    k = Refused("Sup.Eff", row="<Sup.Eff>")
    diags = _check(tmp_path, {
        "main.vera": _user(k) + _caller(k, "pure")})
    assert [d.error_code for d in diags] == ["E338"]


def test_repro_2150_the_row_is_rendered_as_it_is_written(
    tmp_path: Path,
) -> None:
    """A caller that lists the refused effect owes the `IO`, and both rows
    are printed whole."""
    k = REFUSED["effect beside a declared one"]
    diags = _check(tmp_path, {
        "sup.vera": _SUP,
        "main.vera": "import sup(Eff);\n" + _user(k) + _caller(k, "<Eff>")})
    assert [d.error_code for d in diags] == ["E192", "E125"]
    assert ("requires effects(<Eff, IO>) but call site only allows "
            "effects(<Eff>)") in diags[1].description



def test_repro_2150_the_editor_and_the_formatter_print_the_row() -> None:
    """A hover shows the row the checker resolved, and `vera fmt` the row
    the file has, with the entry that names nothing in both."""
    from lsprotocol import types as lsp

    from vera.formatter import format_source
    from vera.lsp.features import analyze, hover_at
    from vera.obligations.session import VerificationSession

    row = "effects(<IO, NoEff>)"
    text = (f"type Fx = fn(Unit -> Int) {row};\n"
            f"public fn go(@Fx -> @Fx)\n"
            f"  requires(true) ensures(true) effects(pure)\n"
            f"{{ @Fx.0 }}\n")
    analysis = analyze(VerificationSession(), "file:///t.vera", text)
    shown = hover_at(analysis, lsp.Position(line=3, character=3))
    assert shown is not None
    assert row in shown.contents.value
    assert row in format_source(text)


# =====================================================================
# What settles a name two imports supply (spec §8.5.2.2, §8.5.5)
# =====================================================================

def test_an_imported_declaration_is_not_the_files_own(tmp_path: Path) -> None:
    """`two` supplies a data type `Box`, which this file does not declare, so
    the fix for `one`'s alias `Box` does not call it the file's own."""
    said = pipeline.check(pipeline.write_tree(tmp_path, {
        "one.vera": "module one;\ntype Box = Int;\n",
        "two.vera": "module two;\npublic data Box { Bx }\n",
        "main.vera": "import one(Box);\nimport two(Box);\n"
                     f"public fn main(@Unit -> @Int){_C}{{ 1 }}\n",
    })).diagnostics
    assert [d.error_code for d in said] == ["E192"]
    assert said[0].fix == (
        "Declare your own copy in this file, 'type Box = Int;', and remove "
        "this import of 'one'.")


_CLASH = (    "public data T1 { T1(Int), K1 }\n"
    f"public fn f1(@Int -> @Int){_C}{{ @Int.0 }}\n"
)
_ALL = ["E155", "E156", "E157 K1", "E157 T1"]

#: Each kind of local declaration, and the clashes of `_CLASH`'s names it
#: leaves.  A `data` and a `type` share one namespace, a constructor has its
#: own, and no other declaration names a function, a type or a constructor
#: of the file.
SETTLES: dict[str, tuple[str, list[str]]] = {
    "nothing": ("", _ALL),
    "type": ("type T1 = Int;", ["E155", "E157 K1", "E157 T1"]),
    "generic type": (
        "type T1<A> = Array<A>;", ["E155", "E157 K1", "E157 T1"]),
    "data": ("private data T1 { Mine }", ["E155", "E157 K1", "E157 T1"]),
    "constructor": ("private data Own { T1 }", ["E155", "E156", "E157 K1"]),
    "data and constructor": (
        "private data T1 { K1 }", ["E155", "E157 T1"]),
    "effect": ("effect T1 { op go_op(Unit -> Unit); }", _ALL),
    "effect operation": ("effect Own { op f1(Unit -> Unit); }", _ALL),
    "ability": ("ability T1<A> { op go_op(A -> Int); }", _ALL),
    "ability operation": ("ability Own<A> { op f1(A -> Int); }", _ALL),
    "function": (f"private fn f1(@Int -> @Int){_C}{{ @Int.0 }}",
                 ["E156", "E157 K1", "E157 T1"]),
    "where helper": (
        f"private fn own(@Int -> @Int){_C}{{ f1(@Int.0) }}\n"
        f"where {{ fn f1(@Int -> @Int){_C}{{ @Int.0 }} }}", _ALL),
}


@pytest.mark.parametrize("holder", ["entry", "module"])
@pytest.mark.parametrize("kind", SETTLES)
def test_what_a_local_declaration_settles(
    tmp_path: Path, kind: str, holder: str,
) -> None:
    own, left = SETTLES[kind]
    text = f"import two;\nimport three;\n{own}\n" + _UNUSED
    files = {"two.vera": "module two;\n" + _CLASH,
             "three.vera": "module three;\n" + _CLASH, "main.vera": text}
    if holder == "module":
        files |= {"mid.vera": text, "main.vera":
                  "import mid;\n" + _fn("1").replace("go", "top")}
    diags = _check(tmp_path, files)
    found = [
        f"E157 {d.description.split(chr(39))[1]}"
        if d.error_code == "E157" else d.error_code for d in diags]
    assert found == left, [d.format() for d in diags]


def test_repro_2050_a_type_alias_settles_a_clashing_type(
    tmp_path: Path,
) -> None:
    """The alias is what the name means, through to the value."""
    path = pipeline.write_tree(tmp_path, {
        "a.vera": "module a;\npublic data T1 { A1 }\n",
        "b.vera": "module b;\npublic data T1 { B1 }\n",
        "main.vera":
            "import a;\nimport b;\ntype T1 = Int;\n"
            f"private fn ff(@T1 -> @Int){_C}{{ @T1.0 + 1 }}\n"
            f"public fn main(@Unit -> @Int){_C}{{ ff(3) }}\n"})
    assert list(pipeline.check(path).diagnostics) == []
    assert pipeline.run(path).value == 4
