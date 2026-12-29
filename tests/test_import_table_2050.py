"""The binder's import table (#2050): each name of each import list, resolved
once to the declaration it names or the reason it names none.

The verdicts a program draws from it are `tests/test_import_lists_2050.py`'s;
these cells hold the table itself, which every reader reads.
"""

from __future__ import annotations

import pytest

from tests import pipeline
from vera import ast
from vera.binding import ENTRY, DeclId, ImportTable, Listed, import_tables

_C = "\n  requires(true) ensures(true) effects(pure)\n"

_SUP = (
    "module sup;\n"
    f"public fn pub_fn(@Nat -> @Nat){_C}{{ hlp(@Nat.0) }}\n"
    f"where {{ fn hlp(@Nat -> @Nat){_C}{{ @Nat.0 }} }}\n"
    f"private fn priv_fn(@Nat -> @Nat){_C}{{ @Nat.0 }}\n"
    "public data PubT { PubC(Int), PubD }\n"
    "private data PrivT { PrivC(Int) }\n"
    "public data Box { Box(Int) }\n"
    "type Ali = Int;\n"
    "effect Eff { op ping(Unit -> Unit); }\n"
    "ability Abi<T> { op abi_op(T -> Int); }\n"
)


def _table(imports: str, **modules: str) -> ImportTable:
    programs = {
        (name,): pipeline.parse(text).program
        for name, text in (modules or {"sup": _SUP}).items()
    }
    return import_tables(pipeline.parse(imports).program, programs)[ENTRY]


@pytest.mark.parametrize(("name", "outcome", "kind", "owners", "brings"), [
    ("pub_fn", Listed.BOUND, "function", (), ()),
    ("priv_fn", Listed.PRIVATE, "function", (), ()),
    ("hlp", Listed.HELPER, "where helper", ("pub_fn",), ()),
    ("pub_fnn", Listed.ABSENT, "", (), ()),
    ("PubT", Listed.BOUND, "data type", (), ("PubC", "PubD")),
    ("PrivT", Listed.PRIVATE, "data type", (), ("PrivC",)),
    # The type's name, not its constructor's.
    ("Box", Listed.BOUND, "data type", (), ("Box",)),
    ("PubC", Listed.NOT_IMPORTABLE, "constructor", ("PubT",), ()),
    ("PrivC", Listed.NOT_IMPORTABLE, "constructor", ("PrivT",), ()),
    ("Ali", Listed.NOT_IMPORTABLE, "type alias", (), ()),
    ("Eff", Listed.NOT_IMPORTABLE, "effect", (), ("ping",)),
    ("ping", Listed.NOT_IMPORTABLE, "operation of the effect", ("Eff",), ()),
    ("Abi", Listed.NOT_IMPORTABLE, "ability", (), ("abi_op",)),
    ("abi_op", Listed.NOT_IMPORTABLE, "operation of the ability",
     ("Abi",), ()),
    ("PubTt", Listed.ABSENT, "", (), ()),
    ("vera_x", Listed.RESERVED, "", (), ()),
    ("VeraX", Listed.RESERVED, "", (), ()),
])
def test_each_listed_name_has_one_outcome(
    name: str, outcome: Listed, kind: str, owners: tuple[str, ...],
    brings: tuple[str, ...],
) -> None:
    table = _table(f"import sup({name});\n")
    listed = table.modules[("sup",)].names[name]
    assert (listed.outcome, listed.kind, listed.owners, listed.brings) == (
        outcome, kind, owners, brings)
    # A name that names no importable declaration supplies nothing.
    supplied = {*table.functions, *table.data_types}
    assert supplied == ({name} if outcome is Listed.BOUND else set())


@pytest.mark.parametrize(("name", "declared_by", "instead"), [
    ("hlp", "hlp", ("pub_fn",)),
    ("PubC", "PubT", ("PubT",)),
    ("PrivC", "PrivT", ()),
    ("Ali", "Ali", ()),
    ("Eff", "Eff", ()),
    ("ping", "Eff", ()),
    ("abi_op", "Abi", ()),
])
def test_a_refused_name_has_its_declaration_and_what_to_import_instead(
    name: str, declared_by: str, instead: tuple[str, ...],
) -> None:
    listed = _table(f"import sup({name});\n").modules[("sup",)].names[name]
    assert getattr(listed.decl, "name", None) == declared_by
    assert listed.instead == instead


def test_a_nested_helper_is_reached_by_no_public_function() -> None:
    """`deep` is `mid`'s, so importing `top` does not name what reaches it."""
    sup = _table("import sup(deep);\n", sup=(
        f"public fn top(@Nat -> @Nat){_C}{{ mid(@Nat.0) }}\n"
        f"where {{ fn mid(@Nat -> @Nat){_C}{{ deep(@Nat.0) }}\n"
        f"where {{ fn deep(@Nat -> @Nat){_C}{{ @Nat.0 }} }} }}\n",
    )[0]).modules[("sup",)]
    deep = sup.names["deep"]
    assert isinstance(deep.decl, ast.FnDecl) and deep.decl.name == "deep"
    assert (deep.owners, deep.instead) == (("mid",), ())


def test_a_type_supplies_its_constructors() -> None:
    table = _table("import sup(PubT);\n")
    assert dict(table.data_types) == {
        "PubT": (DeclId(("sup",), "PubT", kind="data"),)}
    assert dict(table.constructors) == {
        c: (DeclId(("sup",), c, ("PubT",), kind="ctor"),)
        for c in ("PubC", "PubD")}


def test_the_statements_of_one_module_are_one_import() -> None:
    """Spec §8.5.5: the lists of one path are unioned, a name listed twice
    admits nothing more, and a whole-module import admits everything."""
    text = "import sup(pub_fn);\nimport sup(PubT, pub_fn, nope);\n"
    program = pipeline.parse(text).program
    table = import_tables(program, {("sup",): pipeline.parse(_SUP).program})[ENTRY]
    sup = table.modules[("sup",)]
    assert not sup.wildcard
    assert list(sup.names) == ["pub_fn", "PubT", "nope"]
    assert sup.bound_names == ("PubT", "pub_fn")
    assert table.functions["pub_fn"] == (DeclId(("sup",), "pub_fn"),)
    # Each name is at the statement that first lists it.
    assert sup.names["pub_fn"].site is program.imports[0]
    assert sup.names["nope"].site is program.imports[1]
    assert sup.admits("PubT") and not sup.admits("Box")


def test_a_whole_module_import_keeps_a_listed_name_s_outcome() -> None:
    sup = _table("import sup;\nimport sup(nope);\n").modules[("sup",)]
    assert sup.wildcard and sup.admits("anything")
    assert sup.names["nope"].outcome is Listed.ABSENT
    assert set(sup.functions) == {"pub_fn"}
    assert set(sup.data_types) == {"PubT", "Box"}


def test_every_supplier_is_listed_in_statement_order() -> None:
    """Public only, filtered by the lists; an unresolved import supplies
    nothing and says so."""
    shape = "public data Shape { S }\nprivate data Hidden { H }\n"
    table = _table(
        "import mb;\nimport ma(Shape, Hidden);\nimport mc(f);\n"
        "import gone(X);\n",
        ma=shape, mb=shape, mc="public data Unlisted { U }\n")
    assert {name: [i.owner for i in ids]
            for name, ids in table.data_types.items()} == {
                "Shape": [("mb",), ("ma",)]}
    assert [i.owner for i in table.constructors["S"]] == [("mb",), ("ma",)]
    gone = table.modules[("gone",)]
    assert not gone.resolved
    assert gone.names["X"].outcome is Listed.UNRESOLVED
    assert not gone.names["X"].refused


def test_the_first_declaration_of_a_name_is_the_one_it_names() -> None:
    """Spec §8.5.5: the surplus declaration is E184's, so a private function
    before a public one of its name leaves the name private."""
    fn = f"fn twice(@Int -> @Int){_C}{{ @Int.0 }}\n"
    sup = _table("import sup(twice);\n",
                 sup=f"private {fn}public {fn}").modules[("sup",)]
    assert sup.names["twice"].outcome is Listed.PRIVATE
    assert isinstance(sup.names["twice"].decl, ast.FnDecl)
    assert not sup.functions
