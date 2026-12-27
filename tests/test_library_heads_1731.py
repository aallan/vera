"""A command reads what the whole library declares without its bodies, and
the bodies of the files its program takes (#1731).

Before, every command parsed every library file whole, before it read a line
of its program, because the checker's environment reads one data type off
the library.  :mod:`vera.heads` reads a file's declarations and skips the
bodies, and :class:`vera.prelude._LibraryFile` holds both readings of a file.

* The differential (:func:`test_every_head_is_the_full_parse_s`): each
  declaration of each library file read the short way equals the same
  declaration of the file parsed whole, field by field and position by
  position.  The other side parses every library file whole, so a fault in a
  body the short reading passed over fails here.
  :func:`test_repro_the_differential_sees_each_field` proves it can fail.
* The count (:func:`test_repro_a_command_parses_the_bodies_it_takes`): what
  two commands in one process parse, in files and never in time.
* The order (:func:`test_repro_no_program_changes_the_next_one_s_positions`):
  a file's parse is held by the file alone, so its lines may not depend on
  which other files the program that first asked took.
"""

from __future__ import annotations

import ast as python_ast
import json
import subprocess
import sys
import time
from collections.abc import Iterator
from dataclasses import fields
from pathlib import Path

import pytest

from tests import pipeline
from vera import ast, prelude
from vera.errors import ParseError
from vera.heads import FnHead, read_heads

ROOT = Path(__file__).resolve().parent.parent

#: The fields of a function's declaration that a head leaves out: its body,
#: its `where` block, the spans that cover them, and the annotation labels,
#: which nothing reads off a library function.
_LEFT_OUT = {"body", "where_fns", "where_span", "span", "node_id",
             "param_annotations", "return_annotation"}


# ---------------------------------------------------------------------------
# The differential
# ---------------------------------------------------------------------------


def _exact(value: object) -> object:
    """*value* with every field of every node in it, the positions too: two
    nodes are equal whatever their spans."""
    if isinstance(value, tuple):
        return tuple(map(_exact, value))
    if isinstance(value, ast.Node):
        return (type(value).__name__, *(
            (f.name, _exact(getattr(value, f.name)))
            for f in fields(value) if f.name != "node_id"))
    return repr(value)


def _facts(decl: object) -> dict[str, object]:
    """The facts of one declaration by field: a head's own fields, read off
    a head or off a function parsed whole."""
    of = FnHead if isinstance(decl, (FnHead, ast.FnDecl)) else type(decl)
    return {f.name: _exact(getattr(decl, f.name))
            for f in fields(of)
            if f.name not in ("file", "node_id")}


def _differences(short: str, whole: str) -> set[tuple[str, str]]:
    """Each declaration and field on which the heads of *short* and the full
    parse of *whole* disagree."""
    heads = read_heads(short, "probe")
    decls = [tld.decl for tld in pipeline.parse(whole).program.declarations]
    assert [h.name for h in heads] == [d.name for d in decls]
    out: set[tuple[str, str]] = set()
    for head, decl in zip(heads, decls, strict=True):
        assert isinstance(head, FnHead) == isinstance(decl, ast.FnDecl)
        read, full = _facts(head), _facts(decl)
        assert read.keys() == full.keys()
        out |= {(decl.name, name)
                for name in read if read[name] != full[name]}
    return out


@pytest.mark.parametrize("name", prelude.LIBRARY_FILES)
def test_every_head_is_the_full_parse_s(name: str) -> None:
    text = prelude._LibraryFile(name)._placed()
    assert _differences(text, text) == set()


def test_a_head_s_fields_are_the_declaration_s() -> None:
    """A field added to a function's declaration is a head's too, or is
    left out by name here: no reader meets a head that lacks it unsaid."""
    declared = {f.name for f in fields(ast.FnDecl)}
    assert {f.name for f in fields(FnHead)} - {"file"} == declared - _LEFT_OUT


@pytest.mark.parametrize(("file", "written", "edited", "at"), [
    pytest.param("math", "requires(true)", "requires(!true)", "contracts",
                 id="requires"),
    pytest.param("math", "effects(pure)", "effects(<IO>)", "effect",
                 id="effect"),
    pytest.param("option", "forall<VeraT> fn", "forall<VeraT where Eq<VeraT>> fn",
                 "forall_constraints", id="constraint"),
    pytest.param("decimal", "VeraDecimal(Bool, Array<Nat>, Int)",
                 "VeraDecimal(Bool, Array<Nat>, Nat)", "constructors",
                 id="constructor"),
    pytest.param("decimal", "type VeraDecimalExponent = Int;",
                 "type VeraDecimalExponent = Nat;", "type_expr", id="alias"),
])
def test_repro_the_differential_sees_each_field(
        file: str, written: str, edited: str, at: str) -> None:
    """One fact changed on one side is a difference in that field of one
    declaration, so the differential reads the field."""
    text = prelude.library_source(file)
    assert written in text
    found = _differences(text.replace(written, edited, 1), text)
    assert at in {field for _, field in found}
    assert len({name for name, _ in found}) == 1


def test_the_differential_sees_a_position() -> None:
    """The same declarations one line lower differ in every position."""
    text = prelude.library_source("option")
    found = _differences("\n" + text, text)
    assert ("option_map", "name_span") in found
    assert ("option_map", "params") in found


# ---------------------------------------------------------------------------
# The skip
# ---------------------------------------------------------------------------


_HEAD = "requires(true) ensures(true) effects(pure)"
_AFTER = f"private fn after(@Int -> @Bool) {_HEAD} {{ true }}\n"

#: Bodies whose text holds a brace that opens or closes nothing, or opens
#: more than one block.
_BODIES = {
    "string": 'string_length("}")',
    "string_open": 'string_length("{")',
    "string_escape": 'string_length("\\"}")',
    "interpolation": 'string_length("a\\(if true then { 1 } else { 2 })b")',
    "line_comment": "1 -- } and \" too\n",
    "annotation": '1 /* } " */',
    "block_comment": '1 {- } {- " -} } -}',
    "nested": "if true then { { 1 } } else { match 1 { 1 -> 2, _ -> 3 } }",
    "closure": "array_length(array_map([1], fn(@Int -> @Int) effects(pure)"
               " { @Int.0 }))",
}
_WHERES = {
    "none": "",
    "one": f"where {{ fn h(@Int -> @Int) {_HEAD} {{ @Int.0 }} }}",
    "comment_first": "-- where { }\nwhere -- {\n"
                     f"{{ fn h(@Int -> @Int) {_HEAD} {{ @Int.0 }} }}",
    "nested": f"where {{ fn h(@Int -> @Int) {_HEAD} {{ g() }}"
              f" where {{ fn g(-> @Int) {_HEAD} {{ 1 }} }} }}",
}


@pytest.mark.parametrize("where", _WHERES)
@pytest.mark.parametrize("body", _BODIES)
def test_the_skip_ends_where_the_body_does(body: str, where: str) -> None:
    text = (f"private fn f(@Int -> @Int) {_HEAD} {{ {_BODIES[body]} }}\n"
            f"{_WHERES[where]}\n{_AFTER}")
    assert _differences(text, text) == set()
    assert [h.name for h in read_heads(text, "probe")] == ["f", "after"]


@pytest.mark.parametrize("prefix", ["", "private ", "public ", "forall<T> ",
                                    "private forall<T where Eq<T>> "])
def test_a_closure_in_a_contract_is_read(prefix: str) -> None:
    """A closure's body is the grammar's `fn_body` too, and part of the
    clause it is written in."""
    clause = ("array_any([1], fn(@Int -> @Bool) effects(pure)"
              " { @Int.0 > 0 })")
    text = (f"{prefix}fn f(@Int -> @Int) requires({clause}) ensures(true)"
            f" effects(pure) {{ 1 }}\n{_AFTER}")
    assert _differences(text, text) == set()
    head = read_heads(text, "probe")[0]
    assert isinstance(head, FnHead)
    assert "HoleExpr" not in repr(head)


@pytest.mark.parametrize("text", [
    pytest.param(f"private fn f(-> @Int) {_HEAD} {{ 1\n", id="end_of_file"),
    pytest.param(f"private fn f(-> @Int) {_HEAD} {{ {{ 1 }}\n{_AFTER}",
                 id="before_the_next_function"),
    pytest.param(f'private fn f(-> @Int) {_HEAD} {{ 1 -- }}\n', id="comment"),
    pytest.param(f"private fn f(-> @Int) {_HEAD} {{ 1 }} where {{ fn g(\n",
                 id="where"),
])
def test_an_unclosed_block_is_an_error(text: str) -> None:
    with pytest.raises(ValueError, match="opened on line 1 is not closed"):
        read_heads(text, "probe")


@pytest.mark.parametrize("text", [
    pytest.param(f"private fn f(-> @Int) {_HEAD} {{ 1 }} }}\n{_AFTER}",
                 id="closed_twice"),
    pytest.param(f"private fn f(-> @Int) {_HEAD} {{ 1 }} where"
                 f" {{ }} where {{ }}\n", id="where_twice"),
    pytest.param("private fn f(-> @Int) requires(true) effects(pure) { 1 }"
                 " fn", id="head_cut_short"),
])
def test_a_malformed_head_is_a_parse_error(text: str) -> None:
    with pytest.raises(ParseError):
        read_heads(text, "probe")


def test_a_where_that_opens_no_block_is_an_error() -> None:
    with pytest.raises(ValueError, match="opens no block"):
        read_heads(f"fn f(-> @Int) {_HEAD} {{ 1 }} where fn g", "probe")


def test_repro_a_brace_in_a_comment_opens_no_block() -> None:
    """What stands between a `where` and its block is read once: a brace in
    a comment there is not the block's."""
    with pytest.raises(ValueError, match="opens no block"):
        read_heads(
            f"fn f(-> @Int) {_HEAD} {{ 1 }} where -- {{ 2 }}\nfn g", "probe")


def test_repro_a_long_gap_after_a_where_is_read_once() -> None:
    """A `where` with a long run of spaces after it and no block is refused
    at once.  Read with a repetition the match could re-enter, each space
    doubled the work: 28 of them took seconds."""
    source = f"fn f(-> @Int) {_HEAD} {{ 1 }} where{' ' * 28}fn g"
    began = time.perf_counter()
    with pytest.raises(ValueError, match="opens no block"):
        read_heads(source, "probe")
    assert time.perf_counter() - began < 2.0


def test_a_head_has_no_body() -> None:
    for fn in prelude._library_fns():
        assert not hasattr(fn, "body")
        assert not hasattr(fn, "where_fns")


def test_only_the_prelude_reads_heads() -> None:
    """The skip is for the library's own files: a program's file, and one it
    imports, is parsed whole."""
    readers = {
        path.relative_to(ROOT).as_posix()
        for path in (ROOT / "vera").rglob("*.py")
        for node in python_ast.walk(
            python_ast.parse(path.read_text(encoding="utf-8")))
        if (isinstance(node, python_ast.ImportFrom)
            and (node.module == "vera.heads"
                 or node.module == "vera"
                 and any(a.name == "heads" for a in node.names)))
        or (isinstance(node, python_ast.Import)
            and any(a.name == "vera.heads" for a in node.names))}
    assert readers == {"vera/prelude.py"}


# ---------------------------------------------------------------------------
# The count
# ---------------------------------------------------------------------------


#: Runs each command given, in one process, and prints after each the files
#: whose heads and whose bodies had been parsed by then, one entry a parse.
_COUNTED = """\
import contextlib, io, json, sys
from vera import cli, prelude

parsed = {"heads": [], "bodies": []}
names = {prelude._LibraryFile(n)._placed(): n for n in prelude.LIBRARY_FILES}
heads, bodies = prelude.read_heads, prelude._parse_source

def count_heads(source, file):
    parsed["heads"].append(names[source])
    return heads(source, file)

def count_bodies(source):
    parsed["bodies"].append(names[source])
    return bodies(source)

prelude.read_heads, prelude._parse_source = count_heads, count_bodies
seen = []
for command in json.loads(sys.argv[1]):
    sys.argv = ["vera", *command]
    status = 0
    with contextlib.redirect_stdout(io.StringIO()):
        try:
            cli.main()
        except SystemExit as stop:
            status = stop.code or 0
    seen.append([status, {k: sorted(v) for k, v in parsed.items()}])
print(json.dumps(seen))
"""


def _fresh(script: str, *args: str) -> object:
    """What *script* prints, as JSON, in a process of its own."""
    out = subprocess.run(
        [sys.executable, "-c", script, *args],
        capture_output=True, text=True, encoding="utf-8", cwd=ROOT,
        check=False)
    assert out.returncode == 0, out.stderr
    return json.loads(out.stdout)


def _parsed_by(*commands: list[str]) -> list[dict[str, list[str]]]:
    seen = _fresh(_COUNTED, json.dumps(commands))
    assert isinstance(seen, list)
    assert [status for status, _ in seen] == [0] * len(commands), seen
    return [parsed for _, parsed in seen]


_PLAIN = "examples/factorial.vera"


@pytest.mark.parametrize(("first", "then", "takes"), [
    pytest.param("check", ["check", "examples/json.vera"], {"json"},
                 id="check_json"),
    pytest.param("check", ["verify", "examples/html.vera"], {"html"},
                 id="verify_html"),
    pytest.param("verify", ["check", "examples/markdown.vera"], {"markdown"},
                 id="check_markdown"),
    pytest.param("verify", ["verify", _PLAIN], set(), id="verify_again"),
    pytest.param("compile --wat", ["check",
                 "tests/conformance/ch09_math_builtins.vera"], {"math"},
                 id="check_math"),
])
def test_repro_a_command_parses_the_bodies_it_takes(
        first: str, then: list[str], takes: set[str]) -> None:
    """A program that uses no demand-taken file parses the bodies of the
    files every program takes, and the next command in the process those it
    takes besides; no file's heads or bodies are parsed twice.  Before,
    each command parsed the whole library's bodies."""
    every = sorted(prelude.EVERY_PROGRAM)
    one, two = _parsed_by([*first.split(), _PLAIN], then)
    assert one["bodies"] == every
    assert two["bodies"] == sorted({*every, *takes})
    assert one["heads"] == two["heads"] == sorted(prelude.LIBRARY_FILES)


def test_a_command_that_reads_no_program_parses_no_body() -> None:
    (listed,) = _parsed_by(["builtins", "--json"])
    assert listed["bodies"] == []


# ---------------------------------------------------------------------------
# The positions
# ---------------------------------------------------------------------------


def test_no_two_library_files_share_a_line() -> None:
    """Each file's text is at its own lines of the one joined text, whatever
    a program takes: the records of an obligation are keyed by position."""
    joined = prelude._library_text().split("\n")
    last = 0
    for name in prelude.LIBRARY_FILES:
        placed = prelude._LibraryFile(name)._placed()
        text = prelude.library_source(name)
        first = placed.index(text)
        assert placed[:first].strip("\n") == ""
        first_line = first + 1
        assert first_line > last, name
        lines = text.rstrip("\n").split("\n")
        assert joined[first_line - 1:first_line - 1 + len(lines)] == lines
        last = first_line + len(lines) - 1


_JSON_ONLY = """\
public fn main(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  json_array_length(JArray([JNull])) + string_length(json_stringify(JNull))
}
"""

#: Takes `math` too, which comes before `json` in the library's order.
_MATHS_AND_JSON = """\
public fn main(@Unit -> @Float64)
  requires(true)
  ensures(true)
  effects(pure)
{
  log(int_to_float(string_length(json_stringify(JNumber(2.0)))))
}
"""

_RECORDS = """\
import json, sys
from tests import pipeline

out = []
for source in json.loads(sys.argv[1]):
    read = pipeline.verify_library(source)
    out.append([read.compiled.wat,
                [repr(c) for c in read.compiled.emitted_checks],
                [repr(o) for o in read.result.obligations]])
print(json.dumps(out))
"""


def test_repro_no_program_changes_the_next_one_s_positions() -> None:
    """Two programs that take different files, one after the other in one
    process, in both orders: each has the WAT, the emitted checks and the
    obligation records of a fresh process."""
    programs = [_JSON_ONLY, _MATHS_AND_JSON]

    def run(*sources: str) -> list[object]:
        out = _fresh(_RECORDS, json.dumps(sources))
        assert isinstance(out, list)
        return out

    alone = [run(source)[0] for source in programs]
    # Premise: each holds checks and obligations of the library's bodies.
    for _, checks, records in alone:
        assert any("prelude=True" in check for check in checks)
        assert any("vera_json" in record for record in records)
    assert run(*programs) == alone
    assert run(*reversed(programs)) == alone[::-1]


# ---------------------------------------------------------------------------
# A file added to the library
# ---------------------------------------------------------------------------


_ADDED = """\
private fn vera_added(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Int.0
}
"""


@pytest.fixture
def added_file(
        tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Iterator[None]:
    for name in prelude.LIBRARY_FILES:
        (tmp_path / f"{name}.vera").write_text(
            prelude.library_source(name), encoding="utf-8")
    (tmp_path / "added.vera").write_text(_ADDED, encoding="utf-8")
    monkeypatch.setattr(prelude, "LIBRARY_DIR", tmp_path)
    monkeypatch.setattr(
        prelude, "LIBRARY_FILES", (*prelude.LIBRARY_FILES, "added"))
    prelude.clear_parsed_library()
    prelude._file_names.cache_clear()
    yield
    prelude.clear_parsed_library()
    prelude._file_names.cache_clear()
    prelude.library_source.cache_clear()


def test_a_file_added_to_the_list_is_taken_by_what_names_it(
        added_file: None) -> None:
    """The file list is the one edit a new file needs here: a program takes
    it when it names what it declares, and not otherwise."""
    def taken(body: str) -> set[str]:
        program = pipeline.parse(
            f"fn main(-> @Int) {_HEAD} {{ {body} }}").program
        decls, _text = prelude.prelude_declarations(program)
        return {d.decl.name for d in decls}

    assert "vera_added" in taken("vera_added(1)")
    assert "vera_added" not in taken("1")
