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
"""

from __future__ import annotations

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
    "vera/checker/modules.py",
    "vera/checker/resolution.py",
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
