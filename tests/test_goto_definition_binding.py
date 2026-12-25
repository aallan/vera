"""Go to definition answers what the compiler's binding says (#1694, #222).

A function's, a type's or a constructor's name under the cursor goes to the
name in the declaration it denotes.  The resolver pass (`vera/binding.py`)
decides which declaration that is, once, for the checker, the verifier and
code generation, and `vera.lsp.features.definition_at` reads the same
answer, so the class at stake is every name the editor could be sent to a
declaration the compiler does not mean.

- The matrix crosses each kind of thing a name can mean (`KINDS`) with each
  place a use of it can stand (`PLACES`).  A cell whose answer is None holds
  a second call at the same place that has an answer, so a server that
  answers nothing there fails the cell.
- The differentials take every use in every corpus program.  A call's
  expected answer is read from `Binding.calls`, a type's or a constructor's
  from the name the link step gives it, and every position from the text.
"""

from __future__ import annotations

import dataclasses
import re
from collections import Counter
from collections.abc import Iterator
from enum import Enum
from pathlib import Path
from types import SimpleNamespace
from typing import Any

import pytest

pytest.importorskip("lsprotocol")

from lsprotocol import types as lsp

from tests import corpus_helpers
from vera import ast
from vera.binding import BUILTIN, ENTRY, PRELUDE, DeclId, link, linked_twins
from vera.lsp.features import Analysis, analyze, definition_at
from vera.obligations.cache import walk_nodes
from vera.parser import parse, read_source
from vera.transform import transform

pytestmark = pytest.mark.matrix(decides=[
    "vera/ast.py",
    "vera/binding.py",
    "vera/lsp/features.py",
    "vera/transform.py",
])

ROOT = Path(__file__).resolve().parent.parent

_C = "  requires(true) ensures(true) effects(pure)\n"


class _NoSolver:
    """A session that verifies nothing: go to definition reads the check."""

    def verify_source(self, source: str, file: str | None = None) -> Any:
        return SimpleNamespace(
            check_diagnostics=[], verify_diagnostics=[], obligations=[])


def _analyze(path: Path, text: str) -> Analysis:
    return analyze(_NoSolver(), path.as_uri(), text)  # type: ignore[arg-type]


# =====================================================================
# Sources with their positions marked in them
# =====================================================================

_MARK = re.compile(r"<<(use|decl|ctl|ctldecl):(\w+)>>")


def _unmark(text: str) -> tuple[str, dict[str, lsp.Range]]:
    """*text* without its ``<<role:name>>`` marks, and the range of the name
    each role marks."""
    spans: dict[str, lsp.Range] = {}
    lines = []
    for number, line in enumerate(text.split("\n")):
        plain = ""
        last = 0
        for m in _MARK.finditer(line):
            plain += line[last:m.start()]
            start = _utf16(plain)
            assert m.group(1) not in spans, f"two {m.group(1)} marks"
            spans[m.group(1)] = lsp.Range(
                start=lsp.Position(line=number, character=start),
                end=lsp.Position(
                    line=number, character=start + len(m.group(2))))
            plain += m.group(2)
            last = m.end()
        lines.append(plain + line[last:])
    return "\n".join(lines), spans


def _utf16(text: str) -> int:
    return len(text.encode("utf-16-le")) // 2


def _workspace(
    tmp_path: Path, files: dict[str, str],
) -> tuple[Analysis, dict[str, tuple[str, lsp.Range]]]:
    """*files* written out and `main.vera` analysed; each mark's file URI
    and range by its role."""
    marks: dict[str, tuple[str, lsp.Range]] = {}
    main = ""
    for name, marked in files.items():
        text, spans = _unmark(marked)
        path = tmp_path / name
        path.write_text(text, encoding="utf-8")
        for role, where in spans.items():
            assert role not in marks, f"two {role} marks"
            marks[role] = (path.as_uri(), where)
        if name == "main.vera":
            main = text
    return _analyze(tmp_path / "main.vera", main), marks


def _ask(analysis: Analysis, where: lsp.Range) -> lsp.Location | None:
    """The answer at every column of the name at *where*, which is one."""
    line = where.start.line
    answers = [
        definition_at(analysis, lsp.Position(line=line, character=at))
        for at in range(where.start.character, where.end.character)
    ]
    assert all(a == answers[0] for a in answers), answers
    return answers[0]


def _errors(analysis: Analysis) -> set[str]:
    return {d.error_code or "" for d in analysis.diagnostics
            if d.severity == "error"}


# =====================================================================
# The matrix: what a name means, by where it is used
# =====================================================================

def _fn(name: str, body: str = "@Int.0", head: str = "private") -> str:
    return f"{head} fn {name}(@Int -> @Int)\n{_C}{{ {body} }}\n"


def _public(name: str) -> str:
    return _fn(name, head="public")


_BOX = "data <<decl:Box>> { MkBox(Int) }\n"
_BOX_CTOR = "data Box { <<decl:MkBox>>(Int) }\n"

#: Each kind: the `Int` expression that uses the name, the imports, the
#: declarations beside `main`, `main`'s own `where` helpers, the module
#: files, and the errors the check reports.  The answer is the `decl` mark,
#: and None where the kind has none.
KINDS: dict[str, dict[str, Any]] = {
    "local": {"use": "<<use:inc>>(1)", "decls": _fn("<<decl:inc>>")},
    "where_helper": {
        "use": "<<use:inc>>(1)", "helper": "<<decl:inc>>"},
    "helper_shadows_function": {
        "use": "<<use:inc>>(1)", "helper": "<<decl:inc>>",
        "decls": _fn("inc")},
    "function_shadows_import": {
        "use": "<<use:inc>>(1)", "imports": "import liba;\n",
        "decls": _fn("<<decl:inc>>"),
        "files": {"liba.vera": "module liba;\n" + _public("inc")}},
    "imported_bare": {
        "use": "<<use:inc>>(1)", "imports": "import liba(inc);\n",
        "files": {"liba.vera": "module liba;\n" + _public("<<decl:inc>>")}},
    "imported_qualified": {
        "use": "liba::<<use:inc>>(1)", "imports": "import liba;\n",
        "decls": _fn("inc"),
        "files": {"liba.vera": "module liba;\n" + _public("<<decl:inc>>")}},
    "piped": {"use": "(1 |> <<use:inc>>())", "decls": _fn("<<decl:inc>>")},
    "generic": {
        "use": "<<use:same>>(1)",
        "decls": f"private forall<T> fn <<decl:same>>(@T -> @T)\n{_C}"
                 "{ @T.0 }\n"},
    "generic_imported": {
        "use": "<<use:same>>(1)", "imports": "import liba(same);\n",
        "files": {"liba.vera": "module liba;\npublic forall<T> fn "
                  f"<<decl:same>>(@T -> @T)\n{_C}{{ @T.0 }}\n"}},
    "constructor": {
        "use": "match <<use:MkBox>>(1) { MkBox(@Int) -> @Int.0 }",
        "decls": "private " + _BOX_CTOR},
    "constructor_nullary": {
        "use": "match <<use:Red>> { Red -> 1 }",
        "decls": "private data Hue { <<decl:Red>> }\n"},
    "constructor_pattern": {
        "use": "match MkBox(1) { <<use:MkBox>>(@Int) -> @Int.0 }",
        "decls": "private " + _BOX_CTOR},
    "constructor_nullary_pattern": {
        "use": "match Red { <<use:Red>> -> 1 }",
        "decls": "private data Hue { <<decl:Red>> }\n"},
    "constructor_destructured": {
        "use": "{ let <<use:MkBox>><@Int> = MkBox(1); @Int.0 }",
        "decls": "private " + _BOX_CTOR},
    "constructor_imported": {
        "use": "match <<use:MkBox>>(1) { MkBox(@Int) -> @Int.0 }",
        "imports": "import liba(Box);\n",
        "files": {"liba.vera": "module liba;\npublic " + _BOX_CTOR}},
    "type": {
        "use": "{ let @<<use:Box>> = MkBox(1); 1 }",
        "decls": "private " + _BOX},
    "type_imported": {
        "use": "{ let @<<use:Box>> = MkBox(1); 1 }",
        "imports": "import liba(Box);\n",
        "files": {"liba.vera": "module liba;\npublic " + _BOX}},
    "type_alias": {
        "use": "{ let @<<use:Num>> = 1; 1 }",
        "decls": "type <<decl:Num>> = Int;\n"},
    # The kinds with no answer.
    "built_in": {"use": '<<use:string_length>>("ab")'},
    "built_in_type": {"use": "{ let @<<use:Int>> = 1; 1 }"},
    "prelude": {"use": "<<use:option_unwrap_or>>(Some(1), 0)"},
    "prelude_constructor": {
        "use": "option_unwrap_or(<<use:Some>>(1), 0)"},
    "operation": {
        "use": "Tick.<<use:tick>>(1)", "errors": None,
        "decls": "effect Tick { op tick(Int -> Int); }\n"},
    "operation_bare": {
        "use": "<<use:tick>>(1)", "errors": None,
        "decls": "effect Tick { op tick(Int -> Int); }\n"},
    "ambiguous_import": {
        "use": "<<use:inc>>(1)", "errors": "E155",
        "imports": "import liba;\nimport libb;\n",
        "files": {"liba.vera": "module liba;\n" + _public("inc"),
                  "libb.vera": "module libb;\n" + _public("inc")}},
    "private_in_module": {
        "use": "<<use:inc>>(1)", "errors": None, "imports": "import liba;\n",
        "files": {"liba.vera": "module liba;\n" + _fn("inc")}},
    "undeclared": {"use": "<<use:inc>>(1)", "errors": "E200"},
}

_CTL = "<<ctl:control>>(1)"

#: Each place: `main`'s contract, body, and a helper's body, over the
#: expression ``{e}``.
PLACES: dict[str, dict[str, str]] = {
    "body": {"body": "{e}"},
    "contract": {"requires": "{e} >= 0", "body": "0"},
    "where_block": {"body": "nested(1)", "nested": "{e}"},
    "closure": {
        "body": "array_length(array_map([1], "
                "fn(@Int -> @Int) effects(pure) {{ {e} }}))"},
    "match_arm": {"body": "match Some(1) {{ Some(@Int) -> {e}, None -> 0 }}"},
}


def _program(kind: dict[str, Any], place: dict[str, str]) -> dict[str, str]:
    both = f"({kind['use']}) + {_CTL}"
    at = {part: text.format(e=both) for part, text in place.items()}
    helpers = [
        f"  fn {name}(@Int -> @Int)\n  {_C}  {{ {body} }}\n"
        for name, body in (
            (kind.get("helper"), "@Int.0"), ("nested", at.get("nested")))
        if name and body
    ]
    where = "where {\n" + "".join(helpers) + "}\n" if helpers else ""
    main = (
        f"{kind.get('imports', '')}"
        f"{_fn('<<ctldecl:control>>')}"
        f"{kind.get('decls', '')}"
        f"public fn main(@Int -> @Int)\n"
        f"  requires({at.get('requires', 'true')})\n"
        f"  ensures(true) effects(pure)\n"
        f"{{\n  {at['body']}\n}}\n{where}")
    return {**kind.get("files", {}), "main.vera": main}


def _loc(mark: tuple[str, lsp.Range] | None) -> lsp.Location | None:
    return None if mark is None else lsp.Location(uri=mark[0], range=mark[1])


@pytest.mark.parametrize("place", PLACES)
@pytest.mark.parametrize("kind", KINDS)
def test_a_name_goes_to_the_declaration_it_denotes(
    kind: str, place: str, tmp_path: Path,
) -> None:
    spec = KINDS[kind]
    a, marks = _workspace(tmp_path, _program(spec, PLACES[place]))
    # The premise: the check reads the program as the kind says it does.
    want = spec.get("errors", "")
    if want is not None:
        assert _errors(a) == ({want} if want else set()), a.diagnostics
    else:
        assert _errors(a), "the kind's error is gone"
    # The control: a call at this place has an answer.
    assert _ask(a, marks["ctl"][1]) == _loc(marks["ctldecl"])
    assert _ask(a, marks["use"][1]) == _loc(marks.get("decl"))


def test_repro_an_ambiguous_import_goes_nowhere(tmp_path: Path) -> None:
    """Two imports supply `inc`: the check refuses the program (E155) and
    binds the call to neither, so neither module is its definition.  With
    one import filtered the same call names the other module's."""
    lib = _public("inc")
    call = "public fn main(@Int -> @Int)\n" + _C + "{ <<use:inc>>(1) }\n"
    files = {
        "liba.vera": "module liba;\n" + lib + _public("other"),
        "libb.vera": "module libb;\n" + _public("<<decl:inc>>"),
        "main.vera": "import liba(other);\nimport libb;\n" + call,
    }
    a, marks = _workspace(tmp_path, files)
    assert _errors(a) == set()
    assert _ask(a, marks["use"][1]) == _loc(marks["decl"])

    files["main.vera"] = "import liba;\nimport libb;\n" + call
    a, marks = _workspace(tmp_path, files)
    assert _errors(a) == {"E155"}
    assert _ask(a, marks["use"][1]) is None


# =====================================================================
# Positions
# =====================================================================

def test_only_the_name_answers(tmp_path: Path) -> None:
    """The module path, the parenthesis, an argument and a declaration's own
    name are not a use of the name."""
    a, marks = _workspace(tmp_path, {
        "liba.vera": "module liba;\n" + _public("<<decl:inc>>"),
        "main.vera": "import liba;\npublic fn main(@Int -> @Int)\n" + _C
                     + "{ liba::<<use:inc>>(1) }\n"})
    where = marks["use"][1]
    line = where.start.line
    answers = [
        definition_at(a, lsp.Position(line=line, character=c)) is not None
        for c in range(len("{ liba::inc(1) }"))
    ]
    assert answers == [
        where.start.character <= c < where.end.character
        for c in range(len(answers))]
    assert definition_at(a, lsp.Position(line=1, character=11)) is None


def test_columns_are_the_buffers_on_both_sides(tmp_path: Path) -> None:
    """A character of two UTF-16 units ahead of each name, a byte-order mark
    in the module's file, and a declaration on its first line."""
    lib = ("\ufeffmodule liba; {- \U0001d4b3 -} public fn <<decl:inc>>"
           "(@Int -> @Int)\n" + _C + "{ @Int.0 }\n")
    a, marks = _workspace(tmp_path, {
        "liba.vera": lib,
        "main.vera": "import liba;\npublic fn main(@Int -> @Int)\n" + _C
                     + "{ {- \U0001d4b3 -} liba :: {- \U0001d4b3 -} "
                       "<<use:inc>>(1) }\n"})
    assert _errors(a) == set()
    assert _ask(a, marks["use"][1]) == _loc(marks["decl"])


def test_a_call_inside_a_string_answers(tmp_path: Path) -> None:
    a, marks = _workspace(tmp_path, {
        "main.vera": _fn("<<decl:inc>>")
        + "public fn main(@Int -> @String)\n" + _C
        + '{\n  "n = \\(<<use:inc>>(@Int.0))"\n}\n'})
    assert _errors(a) == set()
    assert _ask(a, marks["use"][1]) == _loc(marks["decl"])


def test_calls_outside_every_function_answer(tmp_path: Path) -> None:
    """A refinement an alias carries is written in no function."""
    a, marks = _workspace(tmp_path, {
        "main.vera": "type Pos = { @Int | <<use:inc>>(@Int.0) > 0 };\n"
        + _fn("<<decl:inc>>")})
    assert _ask(a, marks["use"][1]) == _loc(marks["decl"])


def test_a_type_parameter_is_not_the_type_it_is_spelt_as(
    tmp_path: Path,
) -> None:
    """`Box` is the function's type parameter inside `f` and in its `where`
    helper, and the data type outside it, as the link step reads it."""
    a, marks = _workspace(tmp_path, {
        "main.vera": "private data <<decl:Box>> { MkBox(Int) }\n"
        "private forall<Box> fn f(@<<use:Box>> -> @Int)\n" + _C + "{ 0 }\n"
        "where {\n  fn h(@<<ctl:Box>> -> @Int)\n  " + _C + "  { 0 }\n}\n"})
    assert _ask(a, marks["use"][1]) is None
    assert _ask(a, marks["ctl"][1]) is None
    a, marks = _workspace(tmp_path, {
        "main.vera": "private data <<decl:Box>> { MkBox(Int) }\n"
        "private fn f(@<<use:Box>> -> @Int)\n" + _C + "{ 0 }\n"})
    assert _ask(a, marks["use"][1]) == _loc(marks["decl"])


def test_a_refused_second_declaration_is_not_the_answer(
    tmp_path: Path,
) -> None:
    """Two declarations of one name (E184): the first is the one the check
    keeps, for a function, a type and an alias."""
    main = "public fn main(@Int -> @Int)\n" + _C
    for first, second, use in (
        (_fn("<<decl:inc>>"), _fn("inc"), "<<use:inc>>(1)"),
        ("private data <<decl:Inc>> { MkA(Int) }\n",
         "private data Inc { MkB(Int) }\n", "{ let @<<use:Inc>> = 1; 1 }"),
        ("type <<decl:Inc>> = Int;\n", "type Inc = Bool;\n",
         "{ let @<<use:Inc>> = 1; 1 }"),
    ):
        a, marks = _workspace(tmp_path, {
            "main.vera": f"{first}{second}{main}{{ {use} }}\n"})
        assert "E184" in _errors(a), a.diagnostics
        assert _ask(a, marks["use"][1]) == _loc(marks["decl"])


def test_a_document_with_no_binding_answers_nothing(tmp_path: Path) -> None:
    a = _analyze(tmp_path / "main.vera", "public fn broken(")
    assert a.program is None
    assert definition_at(a, lsp.Position(line=0, character=11)) is None


# =====================================================================
# The differentials, over the corpus
# =====================================================================

def _corpus() -> list[Path]:
    return corpus_helpers.parseable([
        *sorted((ROOT / "examples").rglob("*.vera")),
        *sorted((ROOT / "tests" / "conformance").rglob("*.vera"))])


def _offset(source: str, line: int, column: int) -> int:
    """The offset of a 1-based compiler position in *source*."""
    at = 0
    for _ in range(line - 1):
        at = source.index("\n", at) + 1
    return at + column - 1


def _range_at(source: str, start: int, name: str) -> lsp.Range:
    assert source.startswith(name, start), (
        name, source[start:start + len(name)])
    line = source.count("\n", 0, start)
    begin = source.rfind("\n", 0, start) + 1
    first = _utf16(source[begin:start])
    return lsp.Range(
        start=lsp.Position(line=line, character=first),
        end=lsp.Position(line=line, character=first + len(name)))


_GAP = r"(?:\s|--[^\n]*\n|\{-.*?-\})*"


def _name_in(source: str, node: Any, lead: str, name: str) -> lsp.Range:
    """The range of *name* in *source*, found in the text after *lead* from
    where *node* is written, and by no position the server reads."""
    span = getattr(node, "stage_span", None) or node.span
    start = _offset(source, span.line, span.column)
    found = re.compile(lead + _GAP, re.S).match(source, start)
    assert found is not None, (lead, source[start:start + 80])
    return _range_at(source, found.end(), name)


_FN_LEAD = rf"(?:forall{_GAP}<[^{{(]*?>{_GAP})?fn"


def _declared_fn(program: ast.Program, ident: DeclId) -> ast.FnDecl:
    """The function *ident* names, by its chain of parents."""
    level = [t.decl for t in program.declarations
             if isinstance(t.decl, ast.FnDecl)]
    for name in (*ident.scope, ident.name):
        found = next(d for d in level if d.name == name)
        level = list(found.where_fns or ())
    return found


def test_every_corpus_name_goes_where_the_compiler_reads_it() -> None:
    """One sweep, since checking the corpus is what it costs."""
    calls: Counter[str] = Counter()
    names: Counter[str] = Counter()
    for path in _corpus():
        source = read_source(path)
        a = _analyze(path, source)
        if a.program is not None:
            _calls_go_where_the_binding_says(path, a, source, calls)
            _names_go_where_they_are_linked(path, a, source, names)
    # Each kind of answer is in the corpus, or the sweep proves less.
    assert set(calls) == {
        "unbound", "builtin", "prelude", "entry", "helper", "module"}, calls
    assert set(names) == {"none", "ctor", "data", "alias"}, names


def _calls_go_where_the_binding_says(
    path: Path, a: Analysis, source: str, seen: Counter[str],
) -> None:
    assert a.program is not None and a.artifacts is not None
    binding = a.artifacts.binding
    assert binding is not None
    modules = {m.path: m for m in a.modules}
    for call in walk_nodes(a.program):
        if not isinstance(call, (ast.FnCall, ast.ModuleCall)):
            continue
        lead = ("" if isinstance(call, ast.FnCall)
                else (_GAP + r"\." + _GAP).join(call.path) + _GAP + "::")
        use = _name_in(source, call, lead, call.name)
        ident = binding.calls.get(id(call))
        want = None
        if ident is None:
            seen["unbound"] += 1
        elif ident.owner in (BUILTIN, PRELUDE):
            seen["builtin" if ident.owner == BUILTIN else "prelude"] += 1
        elif ident.owner == ENTRY:
            seen["helper" if ident.scope else "entry"] += 1
            decl = _declared_fn(a.program, ident)
            want = lsp.Location(
                uri=path.as_uri(),
                range=_name_in(source, decl, _FN_LEAD, ident.name))
        else:
            seen["module"] += 1
            mod = modules[ident.owner]
            decl = _declared_fn(mod.program, ident)
            want = lsp.Location(
                uri=mod.file_path.as_uri(),
                range=_name_in(mod.source, decl, _FN_LEAD, ident.name))
        got = definition_at(a, use.start)
        assert got == want, (path.name, call.name, use, ident)


def _names_go_where_they_are_linked(
    path: Path, a: Analysis, source: str, seen: Counter[str],
) -> None:
    """The link step renames each written type and constructor to its
    declaration's own name, so the name it gives says which one it read."""
    written = (ast.NamedType, ast.ConstructorCall, ast.NullaryConstructor,
               ast.ConstructorPattern, ast.NullaryPattern, ast.LetDestruct)
    assert a.program is not None and a.artifacts is not None
    binding = a.artifacts.binding
    assert binding is not None
    linked, _ = link(a.program, a.modules, binding)
    twins = linked_twins(a.program, linked)
    by_link = {i.link_name: i for i in binding.type_decls}
    files = {ENTRY: (path, source),
             **{m.path: (m.file_path, m.source) for m in a.modules}}
    # A type argument inside a slot reference is part of the slot, which
    # goes to its parameter.
    in_slots = {
        id(part) for slot in walk_nodes(a.program)
        if isinstance(slot, ast.SlotRef) for part in walk_nodes(slot)}
    for node in walk_nodes(a.program):
        if not isinstance(node, written) or id(node) in in_slots:
            continue
        use = _site(source, node)
        twin = twins.get(id(node), node)
        ident = by_link.get(_written_name(twin))
        want = None
        if ident is not None:
            where, text = files[ident.owner]
            want = lsp.Location(uri=where.as_uri(), range=_site(
                text, binding.type_decls[ident]))
        seen["none" if ident is None else ident.kind] += 1
        got = definition_at(a, use.start)
        assert got == want, (path.name, _written_name(node), use, ident)


def _written_name(node: Any) -> str:
    return str(node.constructor if isinstance(node, ast.LetDestruct)
               else node.name)


def _site(source: str, node: Any) -> lsp.Range:
    """Where *node*'s name is, with the text there checked to be it."""
    span = node.name_span
    return _range_at(source, _offset(source, span.line, span.column),
                     _written_name(node))


def test_every_name_in_the_tree_is_plain_text() -> None:
    """The parser's tokens stop at the transform: a node holds a `str`."""
    def texts(value: object) -> Iterator[str]:
        if isinstance(value, str) and not isinstance(value, Enum):
            yield value
        elif isinstance(value, tuple):
            for item in value:
                yield from texts(item)

    for path in _corpus():
        for node in walk_nodes(transform(parse(read_source(path)))):
            for f in dataclasses.fields(node):
                for text in texts(getattr(node, f.name)):
                    assert type(text) is str, (path.name, type(node), f.name)
