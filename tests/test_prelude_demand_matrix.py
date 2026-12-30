"""The class instrument for the prelude's demand: a program `vera check`
accepts loses no function to a library block that was not taken.

Most of the library's files are compiled only into a program that uses them
(`vera/prelude.py`).  The question "does this program use the block" was
answered by two rules.  The entry file took a block by writing one of its
names.  An imported module took it by writing one that was not also the name
of a type it imports, or of a constructor of one, on the ground that such a
name means the imported declaration.  It does not: an import never replaces
a built-in (spec §8.5.2), and the checker reads the name as the prelude's.
So a module that imported `data D { JString(Int) }` and wrote
`JString("x")` passed `vera check`, the block was left out, and code
generation dropped the function (E602, then E620, E907 at `vera run`).

The class is every accepted program that loses a function that way.  Its
axes:

- the block: every file of `LIBRARY_FILES` outside `EVERY_PROGRAM` that
  declares a name a program can write;
- the kind of name that uses it: a type, a constructor, a function;
- who writes the name: the entry file, a module it imports, a module that
  module imports;
- the shadow: the writer declares a data type with a constructor of that
  name, imports one, or does neither.

A shadow is a constructor, so a type's shadow is a constructor of the
type's name (the two namespaces are separate), and a function's is a
constructor of the name of its block's first type.  A block that declares
no type a program can write has no shadow for its functions.

`test_cell` compiles and runs a program for one name of each kind in each
block, and holds it to a written value.  `test_every_name_takes_its_block`
asks the demand alone about every name, which is fast enough to need no
representative.
"""

from __future__ import annotations

import itertools
from pathlib import Path

import pytest

from tests.test_check_implies_compile import pipeline, run_main
from vera import ast, prelude
from vera.heads import FnHead
from vera.parser import parse_to_ast

pytestmark = pytest.mark.matrix(decides=["vera/prelude.py"])

_CONTRACT = "  requires(true)\n  ensures(true)\n  effects(pure)\n"

KINDS = ("type", "constructor", "function")
WRITERS = ("entry", "module", "module's module")
SHADOWS = ("declares", "imports", "neither")


def _nameable(block: str, kind: str) -> list[str]:
    """The names of *kind* the library file *block* declares that a program
    can write (E154 refuses the library's own namespace)."""
    heads = prelude._library_file(block).heads
    data = [h for h in heads if isinstance(h, ast.DataDecl)]
    names = {
        "type": [d.name for d in data],
        "constructor": [c.name for d in data for c in d.constructors],
        "function": [h.name for h in heads if isinstance(h, FnHead)],
    }[kind]
    return [n for n in names if not prelude.in_library_namespace(n)]


#: Every block a program takes only by using it, with a name to use it by.
BLOCKS = tuple(
    name for name in prelude.LIBRARY_FILES
    if name not in prelude.EVERY_PROGRAM
    and any(_nameable(name, kind) for kind in KINDS))

#: An `Int` expression that uses the block through the one name, and its
#: value: of each block, one constructor and one function.  No value is 0,
#: which the arms that must not be taken give.
_USES: dict[str, tuple[str, int]] = {
    "JString": ('match JString("abcd") { JString(@String) -> '
                "string_length(@String.0), _ -> 0 }", 4),
    "HtmlText": ('match HtmlText("abcde") { HtmlText(@String) -> '
                 "string_length(@String.0), _ -> 0 }", 5),
    "MdText": ('match MdText("abcdef") { MdText(@String) -> '
               "string_length(@String.0), _ -> 0 }", 6),
    "MdThematicBreak": (
        "match MdThematicBreak { MdThematicBreak -> 5, _ -> 0 }", 5),
    "Request": ('match Request("GET", "/p", map_new(), "abc") { '
                "Request(@String, @String, @Map<String, String>, @String) -> "
                "string_length(@String.0) }", 3),
    "Response": ('match Response(201, map_new(), "ok") { '
                 "Response(@Int, @Map<String, String>, @String) -> @Int.0 }",
                 201),
    "json_parse": ('match json_parse("[1]") { Ok(_) -> 11, Err(_) -> 0 }',
                   11),
    "html_parse": ('match html_parse("<p>x</p>") { Ok(_) -> 12, '
                   "Err(_) -> 0 }", 12),
    "md_parse": ('if md_has_heading(md_parse("# a"), 1) then { 13 } '
                 "else { 0 }", 13),
    "decimal_from_int": (
        "string_length(decimal_to_string(decimal_from_int(1234567)))", 7),
    "log2": ("if log2(8.0) == 3.0 then { 14 } else { 0 }", 14),
    "string_words": ('array_length(string_words("a b c"))', 3),
    "regex_match": ('match regex_match("abc", "b") { Ok(@Bool) -> '
                    "if @Bool.0 then { 15 } else { 0 }, Err(_) -> 0 }", 15),
}

#: What a program that uses a constructor of its own by the name gets.
_OWN = 7


def _use(kind: str, name: str) -> tuple[str, str, int]:
    """A declaration, an `Int` expression and its value, which use *name*."""
    if kind == "type":
        return (f"private fn held(@Option<{name}> -> @Int)\n" + _CONTRACT
                + "{\n  match @Option<" + name + ">.0 {\n"
                "    Some(_) -> 0,\n    None -> 16\n  }\n}\n\n",
                "held(None)", 16)
    expr, value = _USES[name]
    return "", expr, value


def _files(
    decl: str, expr: str, writer: str, shadow: str, taken: str | None,
) -> dict[str, str]:
    """The program in which *writer* writes *decl* and *expr*, with a
    constructor *taken* in the scope *shadow* says."""
    data = f"public data D {{\n  {taken}(Int),\n  Other\n}}\n\n"
    head = {"declares": data, "imports": "", "neither": ""}[shadow]
    imports = "import t(D);\n\n" if shadow == "imports" else ""
    f = (head + decl + "public fn f(@Int -> @Int)\n" + _CONTRACT
         + f"{{\n  {expr}\n}}\n\n")

    def main(call: str) -> str:
        return ("public fn main(@Unit -> @Int)\n" + _CONTRACT
                + f"{{\n  {call}\n}}\n")

    files = {"t.vera": "module t;\n\n" + data} if imports else {}
    if writer == "entry":
        return {**files, "main.vera": imports + f + main("f(1)")}
    files["m.vera"] = "module m;\n\n" + imports + f
    if writer == "module":
        return {**files, "main.vera": "import m(f);\n\n" + main("f(1)")}
    return {
        **files,
        "n.vera": "module n;\n\nimport m(f);\n\npublic fn g(@Int -> @Int)\n"
                  + _CONTRACT + "{\n  f(@Int.0)\n}\n",
        "main.vera": "import n(g);\n\n" + main("g(1)")}


def _shadowing(block: str, kind: str, name: str) -> str | None:
    """The constructor name a shadow of *name* takes, or ``None``."""
    if kind == "function":
        return next(iter(_nameable(block, "type")), None)
    return name


def _cells() -> list[tuple[str, str, str, str, str]]:
    out = []
    for block, kind in itertools.product(BLOCKS, KINDS):
        names = _nameable(block, kind)
        if kind != "type":
            names = [n for n in names if n in _USES]
        for name, writer, shadow in itertools.product(
                names, WRITERS, SHADOWS):
            if shadow == "neither" or _shadowing(block, kind, name):
                out.append((block, kind, name, writer, shadow))
    return out


def test_every_block_and_kind_has_a_use() -> None:
    """A block or a kind of name that joins the library is not left out of
    the matrix without a word."""
    used = {(block, kind) for block, kind, *_ in _cells()}
    assert used == {
        (block, kind) for block in BLOCKS for kind in KINDS
        if _nameable(block, kind)}


@pytest.mark.parametrize(
    ("block", "kind", "name", "writer", "shadow"),
    [pytest.param(*cell, id="-".join(cell[1:])) for cell in _cells()])
def test_cell(
    block: str, kind: str, name: str, writer: str, shadow: str,
    tmp_path: Path,
) -> None:
    """The check accepts the program, no function is dropped, and it gives
    its value."""
    decl, expr, value = _use(kind, name)
    if kind == "constructor" and shadow == "declares":
        # The name is the writer's own constructor (spec §8.5.2).
        expr = (f"match {name}({_OWN}) {{ {name}(@Int) -> @Int.0, "
                "Other -> 0 }")
        value = _OWN
    out = pipeline(tmp_path, _files(
        decl, expr, writer, shadow, _shadowing(block, kind, name)))
    assert out.accepted and out.compiles_clean, out.describe()
    assert run_main(out) == ("ok", value)


def test_every_name_takes_its_block() -> None:
    """Every name of every block, in every writer under every shadow, takes
    every declaration of the block."""
    missing = []
    for block, kind in itertools.product(BLOCKS, KINDS):
        whole = {id(t.decl) for t in prelude._library_file(block).declarations}
        for name in _nameable(block, kind):
            decl, expr = {
                "type": (f"private fn held(@{name} -> @Int)\n" + _CONTRACT
                         + "{\n  1\n}\n\n", "1"),
                "constructor": ("", f"{name}(1)"),
                "function": ("", f"{name}(1)"),
            }[kind]
            for writer, shadow in itertools.product(WRITERS, SHADOWS):
                taken = _shadowing(block, kind, name)
                if taken is None and shadow != "neither":
                    continue
                programs = {
                    (Path(file).stem,): parse_to_ast(text)
                    for file, text in _files(
                        decl, expr, writer, shadow, taken).items()}
                entry = programs.pop(("main",))
                got, _text = prelude.prelude_declarations(entry, programs)
                if not whole <= {id(t.decl) for t in got}:
                    missing.append((block, name, writer, shadow))
    assert not missing, missing


@pytest.mark.parametrize("writer", WRITERS)
def test_repro_a_block_taken_and_not_used_changes_nothing(
    writer: str, tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The demand reads names and not what they mean, so a writer's own
    constructor of a block's name takes the block.  The compiled module is
    the one the program has without it."""
    real = prelude._takes
    asked: list[tuple[str, bool]] = []

    def without(name: str, programs: object) -> bool:
        asked.append((name, real(name, programs)))  # type: ignore[arg-type]
        return name in prelude.EVERY_PROGRAM

    for block in BLOCKS:
        for name in _nameable(block, "type")[:1]:
            files = _files("", f"match {name}({_OWN}) {{ {name}(@Int) -> "
                           "@Int.0, Other -> 0 }", writer, "declares", name)
            taken = pipeline(tmp_path / block, files)
            asked.clear()
            with monkeypatch.context() as patch:
                patch.setattr(prelude, "_takes", without)
                left_out = pipeline(tmp_path / block, files)
            assert (block, True) in asked, (block, asked)
            assert taken.compiles_clean and left_out.compiles_clean
            assert taken.result is not None and left_out.result is not None
            assert taken.result.wat == left_out.result.wat, block
            assert run_main(taken) == ("ok", _OWN)


@pytest.mark.parametrize("writer", WRITERS)
def test_repro_the_matrix_can_fail(
    writer: str, tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Not vacuous: with the block left out, the check still accepts the
    program and code generation drops the function that uses it."""
    monkeypatch.setattr(prelude, "_mentions", lambda program, names: False)
    _decl, expr, _value = _use("constructor", "JString")
    out = pipeline(tmp_path, _files("", expr, writer, "neither", None))
    assert out.accepted, out.describe()
    assert "E602" in out.signature, out.describe()


# =====================================================================
# The reported programs
# =====================================================================

def _reported(tmp_path: Path, data: str | None, expr: str) -> object:
    """`main` calls `use`'s `s`, whose body is *expr*; `use` imports a type
    declared *data*, and names it nowhere."""
    files = {
        "use.vera": "module use;\n\n"
                    + ("import tz(D);\n\n" if data else "")
                    + "public fn s(@Int -> @Int)\n" + _CONTRACT
                    + f"{{\n  {expr}\n}}\n",
        "main.vera": "import use(s);\n\npublic fn main(@Unit -> @Int)\n"
                     + _CONTRACT + "{\n  s(1)\n}\n"}
    if data:
        files["tz.vera"] = f"module tz;\n\npublic data D {{ {data} }}\n"
    out = pipeline(tmp_path, files)
    assert out.accepted, out.describe()
    assert out.compiles_clean, out.describe()
    return run_main(out)


def test_repro_a_markdown_constructor_beside_an_imported_one(
        tmp_path: Path) -> None:
    assert _reported(tmp_path, "MdText(Int), MdThematicBreak",
                     _USES["MdText"][0]) == ("ok", 6)


def test_repro_a_nullary_markdown_constructor_beside_an_imported_one(
        tmp_path: Path) -> None:
    assert _reported(
        tmp_path, "MdText(Int), MdThematicBreak",
        "match MdThematicBreak() { MdThematicBreak -> 5, _ -> 0 }",
    ) == ("ok", 5)


def test_repro_a_json_constructor_beside_an_imported_one(
        tmp_path: Path) -> None:
    assert _reported(tmp_path, "JString(Int), JNull",
                     _USES["JString"][0]) == ("ok", 4)


def test_repro_a_module_alone_uses_markdown(tmp_path: Path) -> None:
    """Nothing is shadowed: the module's mention is the only one there is."""
    assert _reported(tmp_path, None, _USES["MdText"][0]) == ("ok", 6)
