"""A library function's `where` helpers (part of #1731).

The standard library is Vera source (``vera/library/*.vera``), and a library
function may declare `where` helpers as any function may (spec section
9.1.2).  A helper is named, hoisted, checked, verified and compiled by the
one mechanism a program's own helper goes through: the resolver pass names
it by its link name (``<parent>$where$<name>``, ``vera.binding``), and code
generation's Pass 0 hoists it (``CodeGenerator._hoist_where_helpers``) for
the entry program, each imported module and the library alike.

The class: everything a `where` helper can be in a program's function, it
can be in a library function, with the same result.  The instrument crosses
each helper shape (plain, recursive, two mutually recursive, one calling
another, one calling another library function, one calling its own parent,
a generic one, one with contracts and `decreases`, one with an effect row,
one taking two unequal values of one type in an order that matters)
with a non-generic and a generic library parent and with each way a program
reaches the parent (from `main`, from a generic function of its own, from a
refinement alias's predicate, from another library function).  Each cell
compiles the program against the library with the parent rewritten to use
the helper, and the same program with the parent and the helper written as
the program's own functions (the oracle: the path a program's helper takes),
runs both natively and in Node, and compares what they print.  It also
asserts that the module holds exactly the library the program reaches, that
the typed program's set and the calls in the module agree, and that a helper
is emitted exactly when its parent is.

The library is edited through the seam the library's own instrument uses
(``tests/test_library_in_module_1731.py``, ``broken_library``):
``vera.prelude.LIBRARY_DIR`` pointed at an edited copy, the prelude's caches
cleared.  The shipped library is not changed.
"""

from __future__ import annotations

import contextlib
import dataclasses
import functools
import json
import re
import shutil
import subprocess
import tempfile
from collections.abc import Iterable, Iterator
from pathlib import Path

import pytest

from tests import pipeline
from tests.kept import kept
from tests.node_helpers import harness_command, needs_node
from tests.test_library_in_module_1731 import (
    _called,
    called_library,
    module_functions,
)
from vera import ast
from vera.binding import source_name
from vera.obligations import ProofObligation

pytestmark = pytest.mark.matrix(decides=[
    "vera/binding.py",
    "vera/codegen/core.py",
    "vera/codegen/modules.py",
])

ROOT = Path(__file__).resolve().parent.parent
LIBRARY = ROOT / "vera" / "library"


# ---------------------------------------------------------------------------
# The seam: the library read from an edited copy
# ---------------------------------------------------------------------------


def _clear_prelude_caches() -> None:
    """Every cache `vera.prelude` keeps of what it read from the library."""
    from vera import prelude

    for value in vars(prelude).values():
        if callable(getattr(value, "cache_clear", None)):
            value.cache_clear()


def _declaration_span(text: str, name: str) -> tuple[int, int]:
    """Where the library function *name*'s declaration is in *text*: from
    its first line to the end of its body, its `where` helpers included."""
    found = re.search(
        rf"^private (?:forall<[^>]*> )?fn {name}\(", text, re.MULTILINE)
    assert found, name
    # The next declaration, or the comment over it, begins in column 0.
    end = re.compile(r"\n\n(?=\S)").search(text, found.start())
    return found.start(), end.start() + 1 if end else len(text)


def _file_declaring(name: str) -> Path:
    for path in sorted(LIBRARY.glob("*.vera")):
        if re.search(rf"^private (?:forall<[^>]*> )?fn {name}\(",
                     path.read_text(encoding="utf-8"), re.MULTILINE):
            return path
    raise AssertionError(f"no library file declares {name}")


@functools.cache
def _site() -> Path:
    return Path(tempfile.mkdtemp(prefix="vera_1731_where_"))


@contextlib.contextmanager
def edited_library(edits: dict[str, str], key: str) -> Iterator[Path]:
    """The library with each function in *edits* replaced by the
    declaration given for it, for the duration of the block; the edited
    copy's directory is yielded (under *key*, unique per cell)."""
    from vera import prelude

    target = _site() / key / "library"
    if target.exists():
        shutil.rmtree(target)
    shutil.copytree(LIBRARY, target)
    for name, declaration in edits.items():
        path = target / _file_declaring(name).name
        text = path.read_text(encoding="utf-8")
        start, end = _declaration_span(text, name)
        path.write_text(text[:start] + declaration + text[end:],
                        encoding="utf-8")
    saved = prelude.LIBRARY_DIR
    _clear_prelude_caches()
    prelude.LIBRARY_DIR = target
    try:
        yield target
    finally:
        prelude.LIBRARY_DIR = saved
        _clear_prelude_caches()


def library_graph(directory: Path) -> dict[str, frozenset[str]]:
    """Each library function of the library in *directory*, and the
    library functions its declaration calls, its `where` helpers' bodies
    included (they are part of the declaration)."""
    decls: dict[str, ast.FnDecl] = {}
    for path in sorted(directory.glob("*.vera")):
        for tld in pipeline.parse(path).program.declarations:
            if isinstance(tld.decl, ast.FnDecl):
                decls[tld.decl.name] = tld.decl
    return {name: frozenset(_called(decl) & decls.keys())
            for name, decl in decls.items()}


def helper_names(directory: Path) -> dict[str, frozenset[str]]:
    """Each library function of the library in *directory* and the names of
    its `where` helpers, at every depth."""
    out: dict[str, frozenset[str]] = {}
    for path in sorted(directory.glob("*.vera")):
        for tld in pipeline.parse(path).program.declarations:
            decl = tld.decl
            if not isinstance(decl, ast.FnDecl):
                continue
            names: set[str] = set()
            pending = list(decl.where_fns or ())
            while pending:
                helper = pending.pop()
                names.add(helper.name)
                pending.extend(helper.where_fns or ())
            out[decl.name] = frozenset(names)
    return out


def reachable(source: str, graph: dict[str, frozenset[str]]) -> set[str]:
    """The library functions *source* reaches over *graph*."""
    found = _called(pipeline.parse(source).program) & graph.keys()
    pending = list(found)
    while pending:
        for callee in graph[pending.pop()]:
            if callee not in found:
                found.add(callee)
                pending.append(callee)
    return found


def _base(symbol: str) -> str:
    return symbol.removeprefix(":").split("$")[0]


def held_library(wasm: bytes, graph: dict[str, frozenset[str]]) -> set[str]:
    """The library functions the module defines, by source name, helpers
    and clones read back to the function they belong to."""
    return {_base(name) for name in module_functions(wasm)} & graph.keys()


def emitted_helpers(wasm: bytes,
                    graph: dict[str, frozenset[str]]) -> set[tuple[str, str]]:
    """Each `where` helper of a library function the module defines, as
    (the library function, the helper's own name)."""
    out: set[tuple[str, str]] = set()
    for name in module_functions(wasm):
        if "$where$" in name and _base(name) in graph:
            helper = source_name(name).split("$where$")[-1]
            out.add((_base(name), helper.split("$")[0]))
    return out


# ---------------------------------------------------------------------------
# The cells: a helper shape, a parent, a way the program reaches the parent
# ---------------------------------------------------------------------------

_HEAD = "  requires(true)\n  ensures(true)\n  effects(pure)\n"

#: A parent's head, with `{measure}` where a `decreases` clause goes.
_PARENT_HEAD = "  requires(true)\n  ensures(true)\n{measure}  effects(pure)\n"


@dataclasses.dataclass(frozen=True)
class Parent:
    """A library function rewritten to use a helper.  *declaration* is its
    text with ``{call}`` where the helper's result goes, ``{where}``
    where its `where` block goes and ``{measure}`` where a `decreases`
    clause goes; *x* is the value the call is about and *ty* its type;
    *other* a call of another library function on ``@ty.0``; *self_call* a
    call of the parent itself that returns a ``ty`` without reaching the
    helper again, and *measure* the parent's `decreases` clause when its
    helper calls it: 2 where the parent calls the helper, which declares 1,
    and 0 for the call the helper makes."""

    name: str
    declaration: str
    x: str
    ty: str
    other: str
    self_call: str
    measure: str
    #: The program's value, calling the parent directly, as `{f}`.
    direct: str
    #: The program's value, calling the parent only through `{g}`, another
    #: library function, whose declaration (*caller*) the cell may rewrite.
    through: str
    caller: str
    caller_declaration: str | None
    value: int


PARENTS: dict[str, Parent] = {
    "plain_parent": Parent(
        name="json_as_string",
        declaration=(
            "private fn json_as_string(@Json -> @Option<String>)\n"
            + _PARENT_HEAD
            + "{{\n  match @Json.0 {{\n    JNull -> None,\n"
            "    JBool(@Bool) -> None,\n    JNumber(@Float64) -> None,\n"
            "    JString(@String) -> Some({call}),\n"
            "    JArray(@Array<Json>) -> None,\n"
            "    JObject(@Map<String, Json>) -> None\n  }}\n}}\n{where}"),
        x="@String.0", ty="String",
        other="option_unwrap_or(Some(@String.0), @String.0)",
        self_call=("match json_as_string(JNull) {{\n      Some(@String) -> "
                   "@String.0,\n      None -> @String.0\n    }}"),
        measure=("  decreases(match @Json.0 { JString(@String) -> 2,"
                 " _ -> 0 })\n"),
        direct=('len_or_zero({f}(JString("abcd"))) * 10'
                " + len_or_zero({f}(JNull))"),
        through=('len_or_zero({g}(fix_obj(()), "s")) * 10'
                 ' + len_or_zero({g}(fix_obj(()), "t"))'),
        caller="json_get_string",
        caller_declaration=None,
        value=40),
    "generic_parent": Parent(
        name="option_unwrap_or",
        declaration=(
            "private forall<VeraT> fn option_unwrap_or(@Option<VeraT>, @VeraT"
            " -> @VeraT)\n" + _PARENT_HEAD
            + "{{\n  match @Option<VeraT>.0 {{\n    None -> @VeraT.0,\n"
            "    Some(@VeraT) -> {call}\n  }}\n}}\n{where}"),
        x="@VeraT.0", ty="VeraT",
        other=("match option_and_then(Some(@VeraT.0), fn(@VeraT -> "
               "@Option<VeraT>) effects(pure) { Some(@VeraT.0) }) {\n"
               "      Some(@VeraT) -> @VeraT.0,\n      None -> @VeraT.0\n    }"),
        self_call="option_unwrap_or(None, @VeraT.0)",
        measure=("  decreases(match @Option<VeraT>.0 { Some(@VeraT) -> 2,"
                 " None -> 0 })\n"),
        direct="{f}(Some(5), 0) * 10 + {f}(None, 7)",
        through='{g}(Ok(5), 0) * 10 + {g}(Err("x"), 7)',
        caller="result_unwrap_or",
        # No library function calls `option_unwrap_or`: the cell gives
        # `result_unwrap_or` a body that does, computing what it computed.
        caller_declaration=(
            "private forall<VeraT, VeraE> fn result_unwrap_or("
            "@Result<VeraT, VeraE>, @VeraT -> @VeraT)\n" + _HEAD
            + "{\n  match @Result<VeraT, VeraE>.0 {\n"
            "    Ok(@VeraT) -> option_unwrap_or(Some(@VeraT.0), @VeraT.0),\n"
            "    Err(@VeraE) -> option_unwrap_or(None, @VeraT.0)\n  }\n}\n"),
        value=57),
}


def _helper(name: str, params: str, ret: str, body: str, *,
            requires: str = "true", ensures: str = "true",
            decreases: str | None = None, effects: str = "pure",
            forall: str | None = None) -> str:
    head = f"forall<{forall}> " if forall else ""
    lines = [f"  {head}fn {name}({params} -> {ret})",
             f"    requires({requires})", f"    ensures({ensures})"]
    if decreases:
        lines.append(f"    decreases({decreases})")
    lines += [f"    effects({effects})", "  {", f"    {body}", "  }"]
    return "\n".join(lines) + "\n"


def _countdown(name: str, other: str, t: str) -> str:
    return (f"if @Nat.0 == 0 then {{\n      @{t}.0\n    }} else {{\n"
            f"      {other}(@{t}.0, @Nat.0 - 1)\n    }}")


#: Each helper shape: the helpers, given the parent, and the call the
#: parent's body makes, on the parent's value ``{x}``.
#: A call written in a different place in each parent is given per parent,
#: by the parent's name, so that each is in the form `vera fmt` writes.
SHAPES: dict[str, tuple[str | dict[str, str], str]] = {
    "plain": ("keep({x})", "{keep}"),
    "recursive": ("walk({x}, 3)", "{walk}"),
    "mutual": ("even_walk({x}, 3)", "{even_walk}\n{odd_walk}"),
    "calls_helper": ("outer_h({x})", "{outer_h}\n{inner_h}"),
    "calls_library": ("via_other({x})", "{via_other}"),
    "calls_parent": ("back({x})", "{back}"),
    "generic": ("same({x})", "{same}"),
    "contracts": ("bounded({x}, 2)", "{bounded}"),
    "effect_row": ({
        "json_as_string": "handle[Exn<Int>] {{ throw(@Int) -> {{ {x} }} }} in "
                          "{{ raise({x}) }}",
        "option_unwrap_or": "handle[Exn<Int>] {{\n      throw(@Int) -> "
                            "{{ {x} }}\n    }} in {{\n      raise({x})\n    }}",
    }, "{raise}"),
    # Two parameters of one type, given unequal values, in an operation
    # whose result depends on their order (De Bruijn: `@T.1` is the first):
    # a call that swapped them, or a body that read one slot for the other,
    # changes the value.  The second argument is "zz" for the `String`
    # parent, and the parent's other `@VeraT`, the default (0 or 7), for the
    # generic one.
    "same_type": ({
        "json_as_string": 'first({x}, "zz")',
        "option_unwrap_or": "first({x}, @VeraT.1)",
    }, "{first}"),
}


def _first_body(t: str) -> str:
    """The body of `first(@t, @t -> @t)`, which is its first argument.
    For a `String` it is computed by an operation that reads both, in an
    order that matters: the first argument's length of the two joined, so
    `first("abcd", "zz")` is "abcd" and the swap "zz".  A type variable
    has no operation, so for `@VeraT` it is the first argument read by its
    slot, `@VeraT.1`."""
    if t == "String":
        return ("string_slice(string_concat(@String.1, @String.0), 0, "
                "string_length(@String.1))")
    return f"@{t}.1"


def _helpers(parent: Parent) -> dict[str, str]:
    t = parent.ty
    return {
        "keep": _helper("keep", f"@{t}", f"@{t}", f"@{t}.0"),
        "walk": _helper("walk", f"@{t}, @Nat", f"@{t}",
                        _countdown("walk", "walk", t), decreases="@Nat.0"),
        "even_walk": _helper("even_walk", f"@{t}, @Nat", f"@{t}",
                             _countdown("even_walk", "odd_walk", t),
                             decreases="@Nat.0"),
        "odd_walk": _helper("odd_walk", f"@{t}, @Nat", f"@{t}",
                            _countdown("odd_walk", "even_walk", t),
                            decreases="@Nat.0"),
        "outer_h": _helper("outer_h", f"@{t}", f"@{t}", f"inner_h(@{t}.0)"),
        "inner_h": _helper("inner_h", f"@{t}", f"@{t}", f"@{t}.0"),
        "via_other": _helper("via_other", f"@{t}", f"@{t}", parent.other),
        "back": _helper("back", f"@{t}", f"@{t}",
                        parent.self_call.replace("{{", "{").replace("}}", "}"),
                        decreases="1"),
        "same": _helper("same", "@VeraU", "@VeraU", "@VeraU.0",
                        forall="VeraU"),
        "bounded": _helper("bounded", f"@{t}, @Nat", f"@{t}",
                           _countdown("bounded", "bounded", t),
                           requires="@Nat.0 <= 5", ensures="@Nat.0 <= 5",
                           decreases="@Nat.0"),
        "raise": _helper("raise", f"@{t}", f"@{t}", "throw(7)",
                         effects="<Exn<Int>>"),
        "first": _helper("first", f"@{t}, @{t}", f"@{t}", _first_body(t)),
    }


def library_declaration(shape: str, parent: Parent) -> str:
    """The parent's declaration with the shape's helpers."""
    call, where = SHAPES[shape]
    if isinstance(call, dict):
        call = call[parent.name]
    block = where.format(**_helpers(parent))
    return parent.declaration.format(
        call=call.format(x=parent.x), where=f"where {{\n{block}}}\n",
        measure=parent.measure if shape in _MEASURED else "")


#: The shapes whose helper calls its parent: the parent and the helper are
#: one recursive cycle, so each declares a `decreases` (spec 5.6.1, E137).
_MEASURED = frozenset({"calls_parent"})


def as_the_program_s(text: str, renames: dict[str, str]) -> str:
    """A library declaration written as a program's own: each library
    function in *renames* called by its new name, and the library's
    reserved type variables (``VeraT``) named as a program names its own."""
    for old, new in renames.items():
        text = re.sub(rf"\b{old}\(", f"{new}(", text)
    return re.sub(r"\bVera([A-Z])\b", r"\1", text)


#: Functions of the program's own every cell's program may call, none of
#: them a library function.
_FIXTURES = f"""\
private fn len_or_zero(@Option<String> -> @Int)
{_HEAD}{{
  match @Option<String>.0 {{
    Some(@String) -> nat_to_int(string_length(@String.0)),
    None -> 0
  }}
}}

private fn fix_obj(@Unit -> @Json)
{_HEAD}{{
  JObject(map_insert(map_new(), "s", JString("abcd")))
}}
"""

#: How a program reaches the parent.
CALLERS = ("main", "user_generic", "alias", "library")


def _main(call: str) -> str:
    return ("public fn main(@Unit -> @Unit)\n  requires(true)\n"
            "  ensures(true)\n  effects(<IO>)\n{\n"
            f"  IO.print(int_to_string({call}));\n  ()\n}}\n")


def program(parent: Parent, caller: str, f: str, g: str,
            own: str = "") -> str:
    """The program reaching the parent *caller*'s way, calling it as *f*
    (and its library caller as *g*), with *own* declarations of its own."""
    if caller == "library":
        expr = parent.through.format(g=g)
    else:
        expr = parent.direct.format(f=f)
    if caller == "user_generic":
        use = (f"private forall<T> fn use_it(@T -> @Int)\n{_HEAD}"
               f"{{\n  {expr}\n}}\n")
        call = 'use_it("t")'
    elif caller == "alias":
        use = (f"type Named = {{ @Int | @Int.0 == {expr} }};\n\n"
               f"private fn use_it(@Named -> @Int)\n{_HEAD}"
               "{\n  @Named.0\n}\n")
        call = f"use_it({parent.value})"
    else:
        use, call = "", expr
    return "\n".join(p for p in (_FIXTURES, own, use, _main(call)) if p)


@dataclasses.dataclass(frozen=True)
class Outcome:
    """What a program came to: its error codes if refused, else its module
    and what it printed natively."""

    codes: tuple[str, ...]
    wasm: bytes = b""
    wat: str = ""
    stdout: str = ""
    library: frozenset[str] = frozenset()


def _outcome(source: str, file: str) -> Outcome:
    compiled = pipeline.compile(source, file=file)
    if not compiled.ok:
        return Outcome(tuple(sorted({d.error_code or "" for d in
                                     compiled.errors})))
    ran = pipeline.run(compiled)
    return Outcome((), compiled.wasm_bytes, compiled.wat, ran.stdout,
                   frozenset(compiled.checked.typed.library))


@dataclasses.dataclass(frozen=True)
class Cell:
    library: Outcome
    user: Outcome
    graph: dict[str, frozenset[str]]
    helpers: dict[str, frozenset[str]]
    reached: frozenset[str]
    edited_text: str
    formatted: str


def _edits(shape: str, parent: Parent, caller: str) -> dict[str, str]:
    edits = {parent.name: library_declaration(shape, parent)}
    if caller == "library" and parent.caller_declaration:
        edits[parent.caller] = parent.caller_declaration
    return edits


def _user_decls(shape: str, parent: Parent, caller: str) -> str:
    renames = {parent.name: "my_parent"}
    if caller == "library":
        renames[parent.caller] = "my_caller"
    decls = [as_the_program_s(library_declaration(shape, parent), renames)]
    if caller == "library":
        text = (parent.caller_declaration
                or _library_text(parent.caller))
        decls.append(as_the_program_s(text, renames).replace(
            f"fn {parent.caller}(", "fn my_caller("))
    return "\n".join(decls)


def _library_text(name: str) -> str:
    text = _file_declaring(name).read_text(encoding="utf-8")
    start, end = _declaration_span(text, name)
    return text[start:end]


@kept
def _cell(shape: str, parent_key: str, caller: str) -> Cell:
    from vera.formatter import format_source

    parent = PARENTS[parent_key]
    key = f"{shape}-{parent_key}-{caller}"
    edits = _edits(shape, parent, caller)
    lib_source = program(parent, caller, parent.name, parent.caller)
    with edited_library(edits, key) as directory:
        graph = library_graph(directory)
        helpers = helper_names(directory)
        edited_text = (directory / _file_declaring(parent.name).name
                       ).read_text(encoding="utf-8")
        formatted = format_source(edited_text)
        library = _outcome(lib_source, f"{key}.vera")
    user_source = program(
        parent, caller, "my_parent", "my_caller",
        own=_user_decls(shape, parent, caller))
    user = _outcome(user_source, f"{key}-user.vera")
    return Cell(library, user, graph, helpers,
                frozenset(reachable(lib_source, graph)), edited_text,
                formatted)


CELLS = [(s, p, c) for s in SHAPES for p in PARENTS for c in CALLERS]
_IDS = [f"{s}-{p}-{c}" for s, p, c in CELLS]


def _node(wasm: bytes, tmp_path: Path, name: str) -> str:
    path = tmp_path / f"{name}.wasm"
    path.write_bytes(wasm)
    proc = subprocess.run(
        harness_command(path), capture_output=True, text=True,
        encoding="utf-8", timeout=60, check=False)
    assert proc.returncode == 0, proc.stderr
    return str(json.loads(proc.stdout)["stdout"])


@pytest.mark.parametrize(("shape", "parent", "caller"), CELLS, ids=_IDS)
def test_native_a_library_helper_is_a_program_s_helper(
        shape: str, parent: str, caller: str) -> None:
    cell = _cell(shape, parent, caller)
    # The same result as the program's own helper: refused with the same
    # codes, or printing the same thing.
    assert cell.library.codes == cell.user.codes
    assert cell.formatted == cell.edited_text
    if cell.library.codes:
        return
    assert cell.library.stdout == cell.user.stdout == str(
        PARENTS[parent].value)
    # The module holds what the program reaches, and nothing else; the
    # typed program's set is that set; the module's own code calls each.
    held = held_library(cell.library.wasm, cell.graph)
    assert held == cell.reached
    assert held == cell.library.library
    assert held == called_library(cell.library.wat)
    assert PARENTS[parent].name in held
    # A helper is emitted exactly when its parent is.
    assert emitted_helpers(cell.library.wasm, cell.graph) == {
        (fn, helper) for fn in held for helper in cell.helpers[fn]}


def test_repro_a_helper_s_two_values_of_one_type_keep_their_order() -> None:
    """The cell a call that swaps two slots of one type fails: the generic
    parent's `first(@VeraT.0, @VeraT.1)`, its payload and its default,
    unequal (5 and 0), is the payload, so the program prints 57; swapped it
    prints 7.  Every PR runs this one; the matrix samples the rest."""
    cell = _cell("same_type", "generic_parent", "main")
    assert cell.library.codes == cell.user.codes == ()
    assert cell.library.stdout == cell.user.stdout == "57"


@needs_node
@pytest.mark.parametrize(("shape", "parent", "caller"), CELLS, ids=_IDS)
def test_browser_a_library_helper_is_a_program_s_helper(
        shape: str, parent: str, caller: str, tmp_path: Path) -> None:
    cell = _cell(shape, parent, caller)
    if cell.library.codes:
        pytest.skip(f"refused on both sides: {cell.library.codes}")
    assert (_node(cell.library.wasm, tmp_path, "library")
            == _node(cell.user.wasm, tmp_path, "user")
            == str(PARENTS[parent].value))


# ---------------------------------------------------------------------------
# The library's own verification covers a helper's obligations
# ---------------------------------------------------------------------------

_VERIFY_CELLS = [(s, p) for s in SHAPES for p in PARENTS]


def _helper_records(records: Iterable[ProofObligation],
                    names: frozenset[str]) -> dict[tuple[str, str], str]:
    """The verdict of each obligation of a helper named in *names*, by
    the helper's name (a record names a function by its source name) and
    the obligation's kind; each kind occurs once in these helpers."""
    out: dict[tuple[str, str], str] = {}
    for record in records:
        helper = record.fn_name.split("$")[0]
        if helper in names:
            key = (helper, str(record.kind))
            assert key not in out, key
            out[key] = str(record.status)
    return out


@pytest.mark.parametrize(("shape", "parent_key"), _VERIFY_CELLS,
                         ids=[f"{s}-{p}" for s, p in _VERIFY_CELLS])
def test_the_library_verification_holds_the_helper_s_obligations(
        shape: str, parent_key: str) -> None:
    """The library's bodies are verified once (`pipeline.verify_library`,
    which `tests/test_library_in_module_1731.py` runs over the library): a
    helper's obligations are among them, each with the verdict the same
    helper gets in a program's own function, every runtime one paired with
    a check in the module and every check in a helper with an obligation.

    One verdict differs, in the direction that claims less: a `decreases`
    the program's verification proves is a runtime check in the library's
    (Tier 3).  The verifier finds a recursive cycle in the call graph it
    builds of the program and its modules, which does not hold the
    library's declarations, so a recursive library function's own
    `decreases` is Tier 3 too, helper or none."""
    from vera.reconcile import join

    parent = PARENTS[parent_key]
    lib_source = program(parent, "main", parent.name, parent.caller)
    with edited_library(_edits(shape, parent, "main"),
                        f"verify-{shape}-{parent_key}") as directory:
        names = helper_names(directory)[parent.name]
        verified = pipeline.verify_library(lib_source, file="probe.vera")
        joined = join(verified.result, verified.compiled,
                      program=verified.typed.program, file="probe.vera")
    records = verified.result.obligations[verified.program_records:]
    library = _helper_records(records, names)
    assert library, "no obligation of the helper was verified"
    assert not [k for k, status in library.items()
                if status in ("violated", "tier3_unguarded")]
    assert joined.mismatches == []
    paired = {id(record) for record, _check in joined.pairs}
    assert all(id(r) in paired for r in records
               if r.fn_name.split("$")[0] in names
               and r.status in ("tier3", "timeout"))
    user_source = program(parent, "main", "my_parent", "my_caller",
                          own=_user_decls(shape, parent, "main"))
    user = pipeline.verify(user_source, file="user.vera")
    assert user.result is not None
    own = _helper_records(user.result.obligations, names)
    assert library.keys() == own.keys()
    for key, status in library.items():
        if key[1] == "decreases" and (status, own[key]) == (
                "tier3", "verified"):
            continue
        assert status == own[key], key


# ---------------------------------------------------------------------------
# Names: a helper is private to its function
# ---------------------------------------------------------------------------


def _string_helper(parent: str, suffix: str) -> str:
    """*parent*, a `@Json -> @String` or `@Json -> @Option<String>` library
    function, with a helper `fix` appending *suffix*."""
    fix = _helper("fix", "@String", "@String",
                  f'string_concat(@String.0, "{suffix}")')
    if parent == "json_as_string":
        return (PARENTS["plain_parent"].declaration.format(
            call="fix(@String.0)", where=f"where {{\n{fix}}}\n",
            measure=""))
    assert parent == "json_type"
    return ("private fn json_type(@Json -> @String)\n" + _HEAD
            + "{\n  match @Json.0 {\n    JNull -> fix(\"null\"),\n"
            '    JBool(@Bool) -> fix("boolean"),\n'
            '    JNumber(@Float64) -> fix("number"),\n'
            '    JString(@String) -> fix("string"),\n'
            '    JArray(@Array<Json>) -> fix("array"),\n'
            '    JObject(@Map<String, Json>) -> fix("object")\n  }\n}\n'
            f"where {{\n{fix}}}\n")


_TWO_FIXES = {"json_as_string": _string_helper("json_as_string", "!"),
              "json_type": _string_helper("json_type", "??")}

#: `json_as_string(JString("ab"))` is "ab!" and `json_type(JNull)` "null??".
_BOTH = ('len_or_zero(json_as_string(JString("ab"))) * 10'
         " + nat_to_int(string_length(json_type(JNull)))")

_USER_FIX = f"""\
private fn fix(@Int -> @Int)
{_HEAD}{{
  @Int.0 + 100
}}
"""

_USER_WHERE_FIX = f"""\
private fn mine(@Int -> @Int)
{_HEAD}{{
  fix(@Int.0)
}}
where {{
  fn fix(@Int -> @Int)
    requires(true)
    ensures(true)
    effects(pure)
  {{
    @Int.0 + 200
  }}
}}
"""

#: Each program, and what it prints: two library functions with a helper
#: of one name, beside a program function of that name, beside a program
#: helper of that name.
NAME_CELLS: dict[str, tuple[str, str]] = {
    "two_library_helpers": ("", f"{_BOTH}"),
    "a_program_function": (_USER_FIX, f"{_BOTH} + fix(1) * 1000"),
    "a_program_helper": (_USER_WHERE_FIX, f"{_BOTH} + mine(1) * 1000"),
}
_NAME_VALUES = {"two_library_helpers": 36, "a_program_function": 101036,
                "a_program_helper": 201036}


@kept
def _named(case: str) -> Outcome:
    own, expr = NAME_CELLS[case]
    source = "\n".join(p for p in (_FIXTURES, own, _main(expr)) if p)
    with edited_library(_TWO_FIXES, f"names-{case}"):
        return _outcome(source, f"{case}.vera")


@pytest.mark.parametrize("case", sorted(NAME_CELLS))
def test_native_a_helper_name_is_its_function_s_alone(case: str) -> None:
    outcome = _named(case)
    assert outcome.codes == ()
    assert outcome.stdout == str(_NAME_VALUES[case])


@needs_node
@pytest.mark.parametrize("case", sorted(NAME_CELLS))
def test_browser_a_helper_name_is_its_function_s_alone(
        case: str, tmp_path: Path) -> None:
    outcome = _named(case)
    assert _node(outcome.wasm, tmp_path, case) == str(_NAME_VALUES[case])


#: A program calling a library helper by each name it could write.  `$` is
#: no identifier's character, so the link name is not a call at all.
_REACHING_IN: dict[str, tuple[str, str]] = {
    "bare": ('fix("x")', "E200"),
    "link_name": ('json_as_string$where$fix("x")', "E006"),
    "module_path": ('json_as_string::fix("x")', "E230"),
}


@pytest.mark.parametrize("spelling", sorted(_REACHING_IN))
def test_a_program_cannot_call_a_library_helper(spelling: str) -> None:
    """A helper is private to its function: its name is not in a program's
    scope (E200, as for any name that is not; not reserved, so not E151),
    and its link name is not a name a program can write."""
    call, code = _REACHING_IN[spelling]
    source = (_FIXTURES + "\npublic fn main(@Unit -> @Unit)\n"
              "  requires(true)\n  ensures(true)\n  effects(<IO>)\n{\n"
              f"  IO.print({call});\n  ()\n}}\n")
    with edited_library(_TWO_FIXES, f"reach-{spelling}"):
        compiled = pipeline.compile(source, file=f"{spelling}.vera")
        codes = {d.error_code for d in compiled.errors}
        if not codes:
            codes = {d.error_code for d in compiled.parsed.diagnostics}
    assert not compiled.ok
    assert code in codes, codes


def test_a_program_reaching_no_helper_emits_none() -> None:
    """The library declares helpers, and the program reaches a library
    function that has none: the module holds no helper."""
    source = "\n".join([_FIXTURES, _main(
        "json_array_length(JArray([JNull]))")])
    with edited_library(_TWO_FIXES, "none") as directory:
        graph = library_graph(directory)
        outcome = _outcome(source, "none.vera")
    assert outcome.stdout == "1"
    assert emitted_helpers(outcome.wasm, graph) == set()
    assert held_library(outcome.wasm, graph) == {"json_array_length"}


# ---------------------------------------------------------------------------
# A check in a helper's body is reported as its function's
# ---------------------------------------------------------------------------

_INDEXING_HELPER = (
    "private fn json_array_get(@Json, @Int -> @Option<Json>)\n" + _HEAD
    + "{\n  match @Json.0 {\n    JNull -> None,\n    JBool(@Bool) -> None,\n"
    "    JNumber(@Float64) -> None,\n    JString(@String) -> None,\n"
    "    JArray(@Array<Json>) -> Some(at(@Array<Json>.0, @Int.0)),\n"
    "    JObject(@Map<String, Json>) -> None\n  }\n}\nwhere {\n"
    + _helper("at", "@Array<Json>, @Int", "@Json", "@Array<Json>.0[@Int.0]")
    + "}\n")

_PROMISING_HELPER = (
    "private fn json_array_length(@Json -> @Int)\n  requires(true)\n"
    "  ensures(@Int.result >= 0)\n  effects(pure)\n"
    "{\n  count(@Json.0)\n}\nwhere {\n"
    + _helper("count", "@Json", "@Int",
              "match @Json.0 {\n      JArray(@Array<Json>) -> "
              "array_length(@Array<Json>.0),\n      _ -> 0\n    }",
              ensures="@Int.result > 0")
    + "}\n")

_GET_CALLER = f"""\
private fn tenth(@Json -> @Int)
{_HEAD}{{
  match json_array_get(@Json.0, 10) {{
    Some(@Json) -> 1,
    None -> 0
  }}
}}

public fn main(@Unit -> @Int)
{_HEAD}{{
  tenth(JArray([JNull])) + 1
}}
"""

_LENGTH_CALLER = f"""\
private fn length_of(@Json -> @Int)
{_HEAD}{{
  json_array_length(@Json.0) + 1
}}

public fn main(@Unit -> @Int)
{_HEAD}{{
  length_of(JNull) + 1
}}
"""

#: A generic library function whose helper fails: the helper is a `where`
#: helper of a generic declaration, so it is compiled under each clone of
#: its parent (`option_unwrap_or$Int$where$<helper>`), not on its own.
def _generic_failing(call: str, helper: str) -> str:
    return (
        "private forall<VeraT> fn option_unwrap_or(@Option<VeraT>, @VeraT"
        " -> @VeraT)\n" + _HEAD
        + "{\n  match @Option<VeraT>.0 {\n    None -> @VeraT.0,\n"
        f"    Some(@VeraT) -> {call}\n  }}\n}}\nwhere {{\n{helper}}}\n")


_GENERIC_INDEXING_HELPER = _generic_failing(
    "at([@VeraT.0], 5)",
    _helper("at", "@Array<VeraT>, @Int", "@VeraT", "@Array<VeraT>.0[@Int.0]"))

_GENERIC_PROMISING_HELPER = _generic_failing(
    "pick(@VeraT.0, 0)",
    _helper("pick", "@VeraT, @Int", "@VeraT", "@VeraT.0",
            ensures="@Int.0 > 0"))

#: The program's function that reaches the generic parent; its call is not
#: in tail position, so its frame is on the stack when the helper fails.
_UNWRAP_CALLER = f"""\
private fn unwrapped(@Int -> @Int)
{_HEAD}{{
  option_unwrap_or(Some(@Int.0), 0) + 1
}}

public fn main(@Unit -> @Int)
{_HEAD}{{
  unwrapped(3) + 1
}}
"""

#: Each failure: the library's edits, the program, the line of the
#: program's function the failure is placed at, what the message says, and
#: the library function it names.
_FAILURES = {
    "check": ({"json_array_get": _INDEXING_HELPER}, _GET_CALLER,
              "private fn tenth(@Json -> @Int)",
              "Array index out of bounds (in library function json_array_get)",
              "json_array_get"),
    "contract": ({"json_array_length": _PROMISING_HELPER}, _LENGTH_CALLER,
                 "private fn length_of(@Json -> @Int)",
                 "Postcondition violation in json_array_length$where$count"
                 "(@Json -> @Int)\n  ensures(@Int.result > 0) failed",
                 "json_array_length"),
    "generic_check": (
        {"option_unwrap_or": _GENERIC_INDEXING_HELPER}, _UNWRAP_CALLER,
        "private fn unwrapped(@Int -> @Int)",
        "Array index out of bounds (in library function option_unwrap_or)",
        "option_unwrap_or"),
    "generic_contract": (
        {"option_unwrap_or": _GENERIC_PROMISING_HELPER}, _UNWRAP_CALLER,
        "private fn unwrapped(@Int -> @Int)",
        "ensures(@Int.0 > 0) failed",
        "option_unwrap_or"),
}


@pytest.mark.parametrize("kind", sorted(_FAILURES))
def test_a_failure_in_a_helper_is_its_library_function_s(
        kind: str, tmp_path: Path) -> None:
    """The E800 is placed at the program's function whose call reached the
    library, quoting the program's own line, and names the library
    function, never a line of the library's source: as for a failure in a
    library body (spec sections 9.1.2 and 11.8.5).  A contract check names
    the helper by signature under its link name, as it names a program's
    own helper (`length_of$where$count(@Int -> @Int)`).  A generic parent's
    helper is compiled under each clone of the parent, and its frame is the
    library's as the parent's is."""
    _assert_placed_at_the_program_s_call(kind, tmp_path)


def test_repro_a_generic_library_helper_s_failure_is_the_program_s_call(
        tmp_path: Path) -> None:
    """At 1a413791 the helper's clone (`option_unwrap_or$Int$where$at`) kept
    a source-map entry: the Pass 1.5 cleanup stripped one `$` segment from
    its name and found no library name, so the frame was placed at the
    library's line of the helper against the user's file (a line the file
    does not have, so no source line).  Whose declaration the clone is, is now
    asked of the declaration (`TypedProgram.is_library`)."""
    for kind in ("generic_check", "generic_contract"):
        (tmp_path / kind).mkdir()
        _assert_placed_at_the_program_s_call(kind, tmp_path / kind)


def _assert_placed_at_the_program_s_call(kind: str, tmp_path: Path) -> None:
    edits, source, caller, said, function = _FAILURES[kind]
    entry = tmp_path / "main.vera"
    entry.write_text(source, encoding="utf-8")
    with edited_library(edits, f"failure-{kind}"):
        envelope = pipeline.cli("run", "--json", entry).json()
    [diag] = [d for d in envelope["diagnostics"] if d["error_code"] == "E800"]
    assert Path(diag["location"]["file"]).resolve() == entry.resolve()
    assert diag["source_line"] == caller
    assert diag["location"]["line"] == source.splitlines().index(caller) + 1
    assert said in diag["description"]
    assert function in diag["description"]
    assert "(line" not in diag["description"]


# ---------------------------------------------------------------------------
# The tools read a library with helpers
# ---------------------------------------------------------------------------


def test_explain_slots_and_json_diagnostics_read_a_library_with_helpers(
        tmp_path: Path) -> None:
    entry = tmp_path / "main.vera"
    entry.write_text(program(PARENTS["plain_parent"], "main",
                             "json_as_string", "json_get_string"),
                     encoding="utf-8")
    with edited_library({"json_as_string": library_declaration(
            "mutual", PARENTS["plain_parent"])}, "tools"):
        slots = pipeline.cli("check", "--explain-slots", entry)
        checked = pipeline.cli("check", "--json", entry).json()
        verified = pipeline.cli("verify", "--json", entry).json()
    assert slots.returncode == 0, slots.stderr
    assert checked["ok"] and verified["ok"], (checked, verified)


# ---------------------------------------------------------------------------
# The red-first pin
# ---------------------------------------------------------------------------

_ONE_HELPER = (
    "private fn json_array_length(@Json -> @Int)\n  requires(true)\n"
    "  ensures(@Int.result >= 0)\n  effects(pure)\n"
    "{\n  match @Json.0 {\n    JNull -> 0,\n    JBool(@Bool) -> 0,\n"
    "    JNumber(@Float64) -> 0,\n    JString(@String) -> 0,\n"
    "    JArray(@Array<Json>) -> count(@Array<Json>.0),\n"
    "    JObject(@Map<String, Json>) -> 0\n  }\n}\nwhere {\n"
    + _helper("count", "@Array<Json>", "@Int",
              "array_length(@Array<Json>.0)", ensures="@Int.result >= 0")
    + "}\n")


def test_repro_a_library_function_with_one_helper_compiles_and_runs() -> None:
    """At 7ca4332d the check and `vera verify`'s contracts accepted this,
    and code generation refused it (E624, "Function 'count' is not defined
    in this module"): the resolver pass left a library function's helper
    call under its bare name while the helper took its link name."""
    source = _main("json_array_length(JArray([JNull, JNull]))")
    with edited_library({"json_array_length": _ONE_HELPER}, "repro"):
        compiled = pipeline.compile(source, file="repro.vera")
        assert compiled.ok, [(d.error_code, d.description)
                             for d in compiled.errors]
        assert ":json_array_length$where$count" in module_functions(
            compiled.wasm_bytes)
        assert pipeline.run(compiled).stdout == "2"
