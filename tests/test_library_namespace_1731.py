"""#1731 — function names beginning ``vera_`` are the library's own (E154).

The library reserves a namespace for its own types: a name beginning ``Vera``
followed by an uppercase letter or digit (spec §8.4.1).  The same namespace,
in the form a function name takes, is a name beginning ``vera_``: a library
function under such a name is shared among the library's built-ins, and is
not a built-in itself.  A program, and any module it imports, can neither
declare nor mention one, wherever a function-like name is written.

The class boundary is the grammar.  Every production of ``vera/grammar.lark``
that writes a lowercase name (``LOWER_IDENT``) is a row of :data:`POSITIONS`
or of :data:`NOT_FUNCTION_NAMES`, and :class:`TestTheBoundary` derives the
productions from the grammar itself, so a new production that writes one
fails here until it is decided.

* :class:`TestTheClassMatrix` — every position, crossed with four names (one
  the library declares, a registry row under the prefix, one nothing
  declares, and an ordinary name as the control) and two placements (the
  entry file and an imported module).  Every reserved cell is refused with
  E154 and nothing else; every control is accepted.
* :class:`TestTheMessages` — the whole text of one representative per
  position.
* The ``repro`` functions — the declaration, the call of the library's
  function, the names that are not reserved, and the mutants of the
  predicate.
"""
from __future__ import annotations

import dataclasses
import re
from collections.abc import Iterator
from pathlib import Path

import pytest
from lark import Tree
from lark.grammar import Terminal
from lark.load_grammar import GrammarBuilder

from tests import pipeline as vera_pipeline
from vera.builtins import BUILTINS
from vera.errors import Diagnostic

pytestmark = pytest.mark.matrix(decides=[
    "vera/prelude.py",
    "vera/checker/registration.py",
    "vera/checker/resolution.py",
    "vera/checker/calls.py",
    "vera/checker/control.py",
    "vera/checker/modules.py",
    "vera/builtins.py",
    "vera/wasm/operators.py",
])

ROOT = Path(__file__).resolve().parent.parent
GRAMMAR = ROOT / "vera" / "grammar.lark"

C = "  requires(true)\n  ensures(true)\n  effects(pure)\n"

#: The library's own function under the prefix (``vera/library/json.vera``).
LIBRARY_NAME = "vera_json_cell"
#: A registry row under the prefix, which the matrix installs as a fixture.
REGISTRY_NAME = "vera_fixture_row"
#: A name under the prefix that nothing declares.
UNDECLARED_NAME = "vera_absent"
#: The control: an ordinary name, accepted in every position.
CONTROL_NAME = "ordinary_name"

NAMES = {
    "library": LIBRARY_NAME,
    "registry": REGISTRY_NAME,
    "undeclared": UNDECLARED_NAME,
    "control": CONTROL_NAME,
}


@dataclasses.dataclass(frozen=True)
class Shape:
    """What one position writes: declarations beside the site function,
    the site function's contract, body and where block, the imports the
    host file opens with, and what the supplier module declares."""

    decls: str = ""
    contract: str = C
    body: str = "@Nat.0"
    where: str = ""
    imports: str = ""
    supplier: str = ""


def _helper(name: str) -> str:
    return f"private fn {name}(@Nat -> @Nat)\n{C}{{\n  @Nat.0\n}}\n\n"


def _state_handler(extra: str, get_value: str, inner: str = "get(())") -> str:
    """A ``State<Nat>`` handler (the effect code generation lowers),
    its ``get`` clause resuming with *get_value*, and *extra* clauses."""
    return ("handle[State<Nat>](@Nat = 0) {\n"
            f"    get(@Unit) -> {{ resume({get_value}) }},\n"
            f"    put(@Nat) -> {{ resume(()) }}{extra}\n"
            f"  }} in {{\n    {inner}\n  }}")


def _shape(position: str, name: str) -> Shape:
    """The program text of *position*, writing *name* there."""
    control = name == CONTROL_NAME
    helper = _helper(name) if control else ""
    if position == "fn_top":
        return Shape(decls=_helper(name))
    if position == "fn_where":
        return Shape(where=(f"where {{\n  fn {name}(@Nat -> @Nat)\n"
                            f"    requires(true)\n    ensures(true)\n"
                            f"    effects(pure)\n  {{\n    @Nat.0\n  }}\n}}\n"))
    if position == "op_effect":
        return Shape(decls=f"effect Eff {{\n  op {name}(Nat -> Nat);\n}}\n\n")
    if position == "op_ability":
        return Shape(decls=(f"ability Ab<A> {{\n  op {name}(A -> Nat);\n"
                            f"}}\n\n"))
    if position == "call_body":
        return Shape(decls=helper, body=f"{name}(@Nat.0)")
    if position == "call_requires":
        return Shape(decls=helper, contract=(
            f"  requires({name}(@Nat.0) >= 0)\n  ensures(true)\n"
            f"  effects(pure)\n"))
    if position == "call_ensures":
        return Shape(decls=helper, contract=(
            f"  requires(true)\n  ensures({name}(@Nat.result) >= 0)\n"
            f"  effects(pure)\n"))
    if position == "call_decreases":
        return Shape(decls=helper, contract=(
            f"  requires(true)\n  ensures(true)\n"
            f"  decreases({name}(@Nat.0))\n  effects(pure)\n"),
            body="if @Nat.0 == 0 then { 0 } else { site_fn(@Nat.0 - 1) }")
    if position == "call_assert":
        return Shape(decls=helper,
                     body=f"assert({name}(@Nat.0) >= 0);\n  @Nat.0")
    if position == "call_refinement":
        return Shape(decls=(helper + f"type Small = {{ @Nat | "
                            f"{name}(@Nat.0) >= 0 }};\n\n"),
                     body="let @Small = @Nat.0;\n  @Small.0")
    if position == "call_pipe":
        return Shape(decls=helper, body=f"@Nat.0 |> {name}()")
    if position == "call_lambda":
        return Shape(decls=helper, body=(
            f"apply_fn(fn(@Nat -> @Nat) effects(pure) {{ {name}(@Nat.0) }}, "
            f"@Nat.0)"))
    if position == "call_handler_body":
        return Shape(decls=helper,
                     body=_state_handler("", f"{name}(@Nat.0)"))
    if position == "qualified_call":
        # A user effect's operations cannot be lowered (E340), so the
        # position is a built-in effect's: the control calls its own
        # operation ``State.get``, which no reserved name can be.
        op = "get" if control else name
        return Shape(body=_state_handler("", "@Nat.0", f"State.{op}(())"))
    if position == "handler_clause":
        # No effect code generation lowers has a free operation, so the
        # control's clauses are the ordinary names ``get`` and ``put``.
        extra = "" if control else (
            f",\n    {name}(@Nat) -> {{ resume(@Nat.0) }}")
        return Shape(body=_state_handler(extra, "@Nat.0"))
    if position == "module_call":
        return Shape(imports="import sup;\n\n", body=f"sup::{name}(@Nat.0)",
                     supplier=_public(name) if control else "")
    if position == "import_name":
        return Shape(imports=f"import sup({name});\n\n",
                     supplier=_public(name) if control else "")
    raise AssertionError(position)  # pragma: no cover


def _public(name: str) -> str:
    return f"public fn {name}(@Nat -> @Nat)\n{C}{{\n  @Nat.0\n}}\n\n"


#: Every grammar production that writes a lowercase name and is a function
#: or operation name, and the positions the matrix writes it in.
POSITIONS: dict[str, tuple[str, ...]] = {
    "fn_decl": ("fn_top", "fn_where"),
    "op_decl": ("op_effect", "op_ability"),
    "func_call": ("call_body", "call_requires", "call_ensures",
                  "call_decreases", "call_assert", "call_refinement",
                  "call_pipe", "call_lambda", "call_handler_body"),
    "qualified_call": ("qualified_call",),
    "module_call": ("module_call",),
    "handler_clause": ("handler_clause",),
    "import_name": ("import_name",),
}

#: The productions that write a lowercase name that is not a function-like
#: name, and why.
NOT_FUNCTION_NAMES = {
    "module_path": (
        "a segment of a module path names a directory or a file, which no "
        "call can name: a call through a path names its function after the "
        "'::', which is the module_call row"),
}


def _site(shape: Shape, placement: str) -> str:
    ret = "@Nat"
    return (f"{'public' if placement == 'module' else 'private'} fn site_fn"
            f"(@Nat -> {ret})\n{shape.contract}{{\n  {shape.body}\n}}\n"
            f"{shape.where}\n")


def _files(position: str, name: str, placement: str) -> dict[str, str]:
    shape = _shape(position, name)
    files: dict[str, str] = {}
    supplier = shape.supplier + _public("sup_id")
    if shape.imports:
        files["sup.vera"] = "module sup;\n\n" + supplier
    host = shape.imports + shape.decls + _site(shape, placement)
    main_fn = (f"public fn main(@Unit -> @Nat)\n{C}{{\n"
               f"  site_fn(1)\n}}\n")
    if placement == "entry":
        files["main.vera"] = host + main_fn
    else:
        files["lib.vera"] = "module lib;\n\n" + host
        files["main.vera"] = "import lib;\n\n" + main_fn
    return files


def _check(tmp_path: Path, files: dict[str, str]) -> list[Diagnostic]:
    for fname, text in files.items():
        (tmp_path / fname).write_text(text, encoding="utf-8")
    checked = vera_pipeline.check(tmp_path / "main.vera", root=tmp_path)
    return list(checked.errors)


@pytest.fixture
def registry_row(monkeypatch: pytest.MonkeyPatch) -> None:
    """A registry row under the prefix: an inline lowering only the library
    would call, standing in for one until the library has one."""
    monkeypatch.setitem(BUILTINS, REGISTRY_NAME, dataclasses.replace(
        BUILTINS["nat_to_int"], name=REGISTRY_NAME))


def _cells() -> Iterator[tuple[str, str, str]]:
    for rows in POSITIONS.values():
        for position in rows:
            for kind in NAMES:
                for placement in ("entry", "module"):
                    yield position, kind, placement


def _describe(errors: list[Diagnostic]) -> list[tuple[str | None, str]]:
    return [(d.error_code, d.description) for d in errors]


@pytest.mark.usefixtures("registry_row")
class TestTheClassMatrix:
    """Every position, name and placement."""

    @pytest.mark.parametrize(("position", "kind", "placement"),
                             list(_cells()))
    def test_cell(self, tmp_path: Path, position: str, kind: str,
                  placement: str) -> None:
        name = NAMES[kind]
        errors = _check(tmp_path, _files(position, name, placement))
        if kind == "control":
            assert errors == [], _describe(errors)
            return
        assert errors, f"{position}/{kind}/{placement} was accepted"
        assert {d.error_code for d in errors} == {"E154"}, _describe(errors)
        assert any(f"'{name}'" in d.description for d in errors), (
            _describe(errors))


# =====================================================================
# The whole text of one representative per position
# =====================================================================

_DECLARED = "{kind} name '{name}' is reserved for the library."

#: Per position, the description its refusal carries (for the undeclared
#: name in the entry file).
MESSAGES = {
    "fn_top": _DECLARED.format(kind="Function", name=UNDECLARED_NAME),
    "fn_where": _DECLARED.format(kind="Function", name=UNDECLARED_NAME),
    "op_effect": _DECLARED.format(kind="Operation", name=UNDECLARED_NAME),
    "op_ability": _DECLARED.format(kind="Operation", name=UNDECLARED_NAME),
    **{p: _DECLARED.format(kind="Function", name=UNDECLARED_NAME)
       for p in POSITIONS["func_call"]},
    "qualified_call": _DECLARED.format(kind="Operation",
                                       name=UNDECLARED_NAME),
    "module_call": _DECLARED.format(kind="Function", name=UNDECLARED_NAME),
    "handler_clause": _DECLARED.format(kind="Operation",
                                       name=UNDECLARED_NAME),
    "import_name": _DECLARED.format(kind="Function", name=UNDECLARED_NAME),
}

_RATIONALE_HEAD = (
    "Names beginning with 'vera_' are the library's own functions, the "
    "function-name form of the namespace that names beginning with 'Vera' "
    "followed by an uppercase letter or digit hold for its types.")


class TestTheMessages:
    """One representative per position, its whole text."""

    @pytest.mark.parametrize("position", list(MESSAGES))
    def test_representative(self, tmp_path: Path, position: str) -> None:
        errors = _check(tmp_path, _files(position, UNDECLARED_NAME, "entry"))
        assert [d.description for d in errors] == [MESSAGES[position]]
        (diag,) = errors
        assert diag.error_code == "E154"
        assert diag.rationale.startswith(_RATIONALE_HEAD)
        assert diag.spec_ref == 'Chapter 8, Section 8.4.1 "Visibility Rules"'
        assert "'absent'" in diag.fix

    def test_every_position_has_a_representative(self) -> None:
        assert set(MESSAGES) == {p for rows in POSITIONS.values()
                                 for p in rows}


# =====================================================================
# The name an E154 suggests is one the program can take
# =====================================================================
#
# An E154 that prints a replacement name prints the one
# ``vera.prelude.outside_library_namespace`` chooses.  The class: the name
# suggested, put in place of the refused one everywhere the program writes
# it, must leave a program that checks clean.  Not E154 again (the rest is
# itself in the namespace), not E151, E152, E153 or E158 (the rest is a
# built-in, a built-in effect, a keyword or a reserved type), not a parse
# error (the rest does not begin as the identifier must), and not a second
# declaration of a name the program already declares.

_SUGGESTED = re.compile(r"for example '([^']*)'")


def _function_names() -> list[str]:
    """Refused function-form names: every name a function cannot take,
    under the prefix, and the shapes of the rest that are no identifier."""
    from vera.checker.registration import (
        _RESERVED_FN_NAMES,
        builtin_ability_ops,
        builtin_reject_names,
        grammar_keyword_names,
    )

    rests = (set(builtin_reject_names()) | set(grammar_keyword_names())
             | set(_RESERVED_FN_NAMES) | set(builtin_ability_ops())
             | {"main", "site_fn"})
    names = {f"vera_{rest}" for rest in rests}
    names |= {"vera_" * depth + "x" for depth in (2, 3, 4)}
    names |= {"vera_", "vera_vera_", "vera_1x", "vera__x", "vera_X",
              "vera_VeraX", "vera_Vera0"}
    return sorted(names)


def _type_names() -> list[str]:
    """Refused type-form names: every name a type, an effect or an ability
    cannot take, under the prefix, and the shapes of the rest that are no
    type name."""
    from vera.checker.registration import (
        builtin_ability_names,
        builtin_effect_names,
    )
    from vera.prelude import reserved_type_names
    from vera.types import PRIMITIVES

    rests = (set(reserved_type_names()) | set(PRIMITIVES)
             | set(builtin_effect_names()) | set(builtin_ability_names())
             | {"Mk", "Zz"})
    names = {f"Vera{rest}" for rest in rests}
    names |= {"Vera" * depth + "X" for depth in (2, 3, 4)}
    names |= {"Vera0", "Vera0Fn", "VeraVera0", "VeraX_"}
    return sorted(names)


def _function_program(name: str) -> str:
    return (f"private fn {name}(@Nat -> @Nat)\n{C}{{\n  @Nat.0\n}}\n\n"
            f"public fn main(@Unit -> @Nat)\n{C}{{\n  {name}(1)\n}}\n")


def _type_program(name: str, kind: str) -> str:
    """A ``data`` type or an effect named *name*, beside a constructor
    ``Mk`` and an effect ``Zz`` the program declares, so a suggestion that
    takes either collides."""
    decl = (f"private data {name} {{ Mk(Nat) }}\n\n" if kind == "data"
            else f"effect {name} {{\n  op zz_op(Nat -> Nat);\n}}\n\n")
    other = ("effect Zz {\n  op zz_other(Nat -> Nat);\n}\n\n" if kind == "data"
             else "private data Box { Mk(Nat) }\n\n")
    return (decl + other
            + f"public fn main(@Unit -> @Nat)\n{C}{{\n  1\n}}\n")


def _suggestion(errors: list[Diagnostic], name: str) -> str:
    """The one name every E154 about *name* suggests."""
    suggested = {m.group(1) for d in errors
                 if d.error_code == "E154" and f"'{name}'" in d.description
                 for m in [_SUGGESTED.search(d.fix)] if m}
    assert len(suggested) == 1, _describe(errors)
    (only,) = suggested
    return only


def _renamed(text: str, name: str, new: str) -> str:
    return re.sub(rf"(?<![A-Za-z0-9_]){re.escape(name)}(?![A-Za-z0-9_])",
                  new, text)


def _apply(tmp_path: Path, text: str, name: str) -> tuple[str, list[Diagnostic]]:
    """Check *text*, take the name its E154s suggest for *name*, and check
    the program with that name in its place."""
    first = tmp_path / "first"
    first.mkdir()
    errors = _check(first, {"main.vera": text})
    new = _suggestion(errors, name)
    second = tmp_path / "second"
    second.mkdir()
    return new, _check(second, {"main.vera": _renamed(text, name, new)})


class TestTheSuggestion:
    """Every refused name, its suggestion applied, checks clean."""

    @pytest.mark.parametrize("name", _function_names())
    def test_function_form(self, tmp_path: Path, name: str) -> None:
        new, errors = _apply(tmp_path, _function_program(name), name)
        assert errors == [], (new, _describe(errors))

    @pytest.mark.parametrize("kind", ["data", "effect"])
    @pytest.mark.parametrize("name", _type_names())
    def test_type_form(self, tmp_path: Path, name: str, kind: str) -> None:
        new, errors = _apply(tmp_path, _type_program(name, kind), name)
        assert errors == [], (new, _describe(errors))


def test_repro_the_suggestion_for_a_doubled_prefix_is_not_reserved(
        tmp_path: Path) -> None:
    """``vera_vera_x`` once suggested ``vera_x``, itself E154."""
    new, errors = _apply(tmp_path, _function_program("vera_vera_x"),
                         "vera_vera_x")
    assert new == "my_vera_x"
    assert errors == [], _describe(errors)


def test_repro_the_suggestion_for_a_built_in_rest_is_not_a_built_in(
        tmp_path: Path) -> None:
    """``vera_abs`` once suggested ``abs``, a built-in (E151)."""
    new, errors = _apply(tmp_path, _function_program("vera_abs"), "vera_abs")
    assert new == "my_abs"
    assert errors == [], _describe(errors)


def test_repro_the_suggestion_steps_past_a_name_the_program_declares(
        tmp_path: Path) -> None:
    """The program declares the rest and the rest under ``my_``: the
    suggestion is the first name after them, the same at both E154s."""
    text = (_helper("x") + _helper("my_x") + _function_program("vera_x"))
    new, errors = _apply(tmp_path, text, "vera_x")
    assert new == "my_x2"
    assert errors == [], _describe(errors)


def test_repro_the_suggestion_is_a_function_of_the_name_and_the_taken_set(
        ) -> None:
    """Deterministic, and it ends: each candidate is tried once, in order."""
    from vera.prelude import outside_library_namespace

    taken = {"x", "my_x", "my_x2"}
    assert outside_library_namespace("vera_x", taken.__contains__) == "my_x3"
    assert outside_library_namespace("vera_", lambda _: False) == "my_vera_"
    assert outside_library_namespace("Vera0Fn", lambda _: False) == "My0Fn"
    assert outside_library_namespace("VeraOption", {"Option"}.__contains__) == (
        "MyOption")
    with pytest.raises(ValueError):
        outside_library_namespace("ordinary", lambda _: False)


# =====================================================================
# The boundary, read from the grammar
# =====================================================================

def _identifier_productions() -> set[tuple[str, str]]:
    """Every alternative of the grammar whose expansion writes a name, by
    its alias (or its rule, unaliased), with the terminal it writes:
    ``LOWER_IDENT`` or ``UPPER_IDENT``, the two a program writes a name
    with."""
    builder = GrammarBuilder()
    builder.load_grammar(GRAMMAR.read_text(encoding="utf-8"), "<vera>")

    def terminals(node: object, out: set[str]) -> None:
        if isinstance(node, Tree):
            for child in node.children:
                terminals(child, out)
        elif isinstance(node, Terminal):
            out.add(node.name)

    found: set[tuple[str, str]] = set()
    for rule, definition in builder._definitions.items():
        if definition.is_term:
            continue
        for alt in definition.tree.children:
            names: set[str] = set()
            if isinstance(alt, Tree) and alt.data == "alias":
                expansion, alias = alt.children
                terminals(expansion, names)
                label = str(alias.name)
            else:
                terminals(alt, names)
                label = str(rule)
            found.update((label, t) for t in names
                         & {"LOWER_IDENT", "UPPER_IDENT"})
    return found


#: A name in the type form of the namespace that nothing declares.
TYPE_NAME = "VeraThing"


def _type_form_program(production: str, name: str) -> dict[str, str]:
    """A program writing *name* in the uppercase position of
    *production*, nothing else wrong with it."""
    def site(sig: str, body: str, contract: str = C,
             forall: str = "") -> str:
        return (f"private {forall}fn site_fn{sig}\n{contract}{{\n"
                f"  {body}\n}}\n\n")

    def ensures(clause: str) -> str:
        return f"  requires(true)\n  ensures({clause})\n  effects(pure)\n"

    def row(entry: str) -> str:
        return f"  requires(true)\n  ensures(true)\n  effects(<{entry}>)\n"

    opt = "@Option<Nat>"
    shapes = {
        "import_name": site("(@Nat -> @Nat)", "@Nat.0"),
        "type_var_list": site("(@Nat -> @Nat)", "@Nat.0",
                              forall=f"forall<{name}> "),
        "effect_ref": site("(@Nat -> @Nat)", "@Nat.0", row(name)),
        "qualified_effect_ref": site("(@Nat -> @Nat)", "@Nat.0",
                                     row(f"{name}.Foo")),
        "data_decl": f"private data {name} {{ Mk }}\n\n",
        "fields_constructor": f"private data Box {{ {name}(Nat) }}\n\n",
        "nullary_constructor": f"private data Box {{ {name} }}\n\n",
        "type_alias_decl": f"type {name} = Nat;\n\n",
        "effect_decl": f"effect {name} {{\n  op zz(Nat -> Nat);\n}}\n\n",
        "ability_decl": f"ability {name}<A> {{\n  op zz(A -> Nat);\n}}\n\n",
        "ability_constraint": site("(@T -> @Nat)", "1",
                                   forall=f"forall<T where {name}<T>> "),
        "named_type": site(f"(@{name} -> @Nat)", "1"),
        "slot_ref": site("(@Nat -> @Nat)", f"@{name}.0"),
        "result_ref": site("(@Nat -> @Nat)", "@Nat.0",
                           ensures(f"@{name}.result == 1")),
        "constructor_call": site("(@Nat -> @Nat)",
                                 f"let @Nat = {name}(1);\n  1"),
        "nullary_constructor_expr": site("(@Nat -> @Nat)",
                                         f"let @Nat = {name};\n  1"),
        "qualified_call": site("(@Nat -> @Nat)", f"{name}.get(())"),
        "constructor_pattern": site(
            f"({opt} -> @Nat)",
            f"match {opt}.0 {{\n    {name}(@Nat) -> 1,\n    None -> 0\n  }}"),
        "nullary_pattern": site(
            f"({opt} -> @Nat)",
            f"match {opt}.0 {{\n    {name} -> 1,\n    Some(@Nat) -> 0\n  }}"),
        "tuple_destruct": site("(@Nat -> @Nat)",
                               f"let {name}<@Nat, @Nat> = Tuple(1, 2);\n"
                               f"  @Nat.0"),
    }
    imports = f"import sup({name});\n\n" if production == "import_name" else ""
    main_fn = f"public fn main(@Unit -> @Nat)\n{C}{{\n  1\n}}\n"
    files = {"main.vera": imports + shapes[production] + main_fn}
    if imports:
        files["sup.vera"] = "module sup;\n\n" + _public("sup_id")
    return files


#: Every grammar production that writes an uppercase name, and the code a
#: program writing a name in the type form of the namespace there draws.
#: E154 where the program declares, binds, imports or names a type; where
#: it mentions a constructor, an effect, an ability or a slot of a type,
#: the code for a name nothing in scope declares, which is every such name:
#: no module can declare one (the E154 rows above).
TYPE_FORM_VERDICTS: dict[str, str] = {
    "import_name": "E154",
    "type_var_list": "E154",
    "data_decl": "E154",
    "fields_constructor": "E154",
    "nullary_constructor": "E154",
    "type_alias_decl": "E154",
    "effect_decl": "E154",
    "ability_decl": "E154",
    "named_type": "E154",
    "effect_ref": "E338",
    "qualified_effect_ref": "E338",
    "ability_constraint": "E180",
    "slot_ref": "E130",
    "result_ref": "E163",
    "constructor_call": "E210",
    "nullary_constructor_expr": "E214",
    "qualified_call": "E220",
    "constructor_pattern": "E320",
    "nullary_pattern": "E322",
    "tuple_destruct": "E320",
}


class TestTheBoundary:
    def test_every_production_that_writes_a_name_is_decided(self) -> None:
        """Every production that writes a name, lowercase or uppercase, has
        a verdict: a row of the function-form matrix or of
        :data:`NOT_FUNCTION_NAMES` for a lowercase name, a row of
        :data:`TYPE_FORM_VERDICTS` for an uppercase one."""
        decided = ({(p, "LOWER_IDENT") for p in POSITIONS}
                   | {(p, "LOWER_IDENT") for p in NOT_FUNCTION_NAMES}
                   | {(p, "UPPER_IDENT") for p in TYPE_FORM_VERDICTS})
        assert _identifier_productions() == decided

    @pytest.mark.parametrize("production", sorted(TYPE_FORM_VERDICTS))
    def test_type_form(self, tmp_path: Path, production: str) -> None:
        """The verdict holds: the program is refused, with that code first
        and the name in its text."""
        errors = _check(tmp_path, _type_form_program(production, TYPE_NAME))
        assert errors, f"{production} accepted {TYPE_NAME}"
        assert errors[0].error_code == TYPE_FORM_VERDICTS[production], (
            _describe(errors))
        assert TYPE_NAME in errors[0].description, _describe(errors)


def test_repro_an_uppercase_reserved_name_in_an_import_list_is_refused(
        tmp_path: Path) -> None:
    """``import sup(VeraThing);`` was accepted, where ``import
    sup(vera_x);`` was E154: the rail asked about lowercase names only."""
    errors = _check(tmp_path, _type_form_program("import_name", TYPE_NAME))
    assert _describe(errors) == [
        ("E154", f"Type name '{TYPE_NAME}' is reserved for the library.")]
    (diag,) = errors
    assert "'Thing'" in diag.fix


@pytest.mark.parametrize("entry", [LIBRARY_NAME, "io_read_file"])
def test_repro_library_since_holds_the_built_ins_alone(
        monkeypatch: pytest.MonkeyPatch, entry: str) -> None:
    """``LIBRARY_SINCE``'s keys are the library's built-ins: an entry for a
    function in the reserved namespace, or for an operation's definition,
    makes the registry refuse to build (vera/README.md)."""
    from vera import builtins as registry
    from vera.prelude import _library_fns, library_builtins

    assert entry in {fn.name for fn in _library_fns()}
    monkeypatch.setitem(registry.LIBRARY_SINCE, entry, "0.0.1")  # type: ignore[index]
    library_builtins.cache_clear()
    try:
        with pytest.raises(ValueError, match=re.escape(
                f"not a built-in ['{entry}']")):
            library_builtins()
    finally:
        monkeypatch.undo()
        library_builtins.cache_clear()


# =====================================================================
# The reported shapes and the mutants
# =====================================================================

def _program(tmp_path: Path, text: str) -> list[Diagnostic]:
    return _check(tmp_path, {"main.vera": text})


def test_repro_a_program_declaring_a_vera_function_is_refused(
        tmp_path: Path) -> None:
    """The declaration rail: E154 at ``fn vera_x``, and not E151."""
    errors = _program(tmp_path, _helper("vera_x") + (
        f"public fn main(@Unit -> @Nat)\n{C}{{\n  1\n}}\n"))
    assert _describe(errors) == [
        ("E154", "Function name 'vera_x' is reserved for the library.")]


def test_repro_a_program_declaring_the_library_function_is_refused_once(
        tmp_path: Path) -> None:
    """The library declares the name: E154 alone, not E154 beside E151."""
    errors = _program(tmp_path, _helper(LIBRARY_NAME) + (
        f"public fn main(@Unit -> @Nat)\n{C}{{\n  1\n}}\n"))
    assert [d.error_code for d in errors] == ["E154"]


def test_repro_a_program_calling_the_library_function_is_refused(
        tmp_path: Path) -> None:
    """The call rail: E154 at a call of the library's own function, with
    the arguments it takes, never E200 or a type error."""
    errors = _program(tmp_path, (
        f"public fn main(@Unit -> @Nat)\n{C}{{\n"
        f"  {LIBRARY_NAME}(JNull, JNull, JNull)\n}}\n"))
    assert _describe(errors) == [
        ("E154", f"Function name '{LIBRARY_NAME}' is reserved for the "
                 f"library.")]


def test_repro_the_call_refusal_does_not_say_whether_the_name_exists(
        tmp_path: Path) -> None:
    """A declared and an undeclared name draw the same text, bar the
    name itself, so a program cannot probe which exist."""
    def text(name: str) -> tuple[str, str, str]:
        errors = _program(tmp_path, (
            f"public fn main(@Unit -> @Nat)\n{C}{{\n  {name}(1)\n}}\n"))
        (diag,) = errors
        rest = name.removeprefix("vera_")
        return tuple(  # type: ignore[return-value]
            s.replace(name, "N").replace(rest, "R")
            for s in (diag.description, diag.rationale, diag.fix))
    assert text(LIBRARY_NAME) == text(UNDECLARED_NAME)


@pytest.mark.parametrize("name", [
    "veranda_count", "vera", "verax", "vera1_x", "my_vera_x", "veraX"])
def test_repro_names_outside_the_prefix_still_work(
        tmp_path: Path, name: str) -> None:
    """The prefix is anchored and exact: ``vera_``.  A name that merely
    begins with ``vera`` (the predicate loosened to ``vera`` would refuse
    these) is an ordinary function name, declared and called."""
    errors = _program(tmp_path, _helper(name) + (
        f"public fn main(@Unit -> @Nat)\n{C}{{\n  {name}(1)\n}}\n"))
    assert errors == [], _describe(errors)


def test_repro_the_library_calls_its_own_function(tmp_path: Path) -> None:
    """The library exemption: a program that calls a built-in whose body
    calls the library's ``vera_`` function checks clean (dropping the
    exemption refuses the library's own call, reported on every program
    that reaches it)."""
    errors = _program(tmp_path, (
        f"public fn main(@Unit -> @String)\n{C}{{\n"
        f"  json_stringify(JArray([JNull, JBool(true)]))\n}}\n"))
    assert errors == [], _describe(errors)


def test_repro_a_call_is_refused_where_the_declaration_is_not(
        tmp_path: Path) -> None:
    """The call rail stands alone: an imported module cannot declare the
    name, and a call of one that nothing declares is still E154, not E200
    (dropping the call refusal while the declaration refusal stays turns
    this into E200)."""
    errors = _program(tmp_path, (
        f"public fn main(@Unit -> @Nat)\n{C}{{\n  vera_nothing(1)\n}}\n"))
    assert [d.error_code for d in errors] == ["E154"]


def test_repro_the_type_form_is_the_same_predicate() -> None:
    """One predicate answers for both forms."""
    from vera.prelude import in_library_namespace

    assert in_library_namespace("vera_x")
    assert in_library_namespace("vera_")
    assert in_library_namespace("VeraA")
    assert in_library_namespace("Vera0")
    assert not in_library_namespace("vera")
    assert not in_library_namespace("veranda_count")
    assert not in_library_namespace("Veranda")
    assert not in_library_namespace("Vera")
    assert not in_library_namespace("my_vera_x")


# =====================================================================
# Not a built-in, and its failures are the built-in's
# =====================================================================

def test_repro_the_library_function_is_not_a_built_in() -> None:
    """The library declares it; the registry, ``vera builtins`` and
    ``LIBRARY_SINCE`` do not hold it."""
    from vera.builtins import LIBRARY_SINCE, listed_builtins
    from vera.introspect import builtins_payload
    from vera.prelude import library_builtins, library_function_names

    assert LIBRARY_NAME in library_function_names()
    assert LIBRARY_NAME not in BUILTINS
    assert LIBRARY_NAME not in LIBRARY_SINCE
    assert LIBRARY_NAME not in {s.name for s in library_builtins()}
    assert LIBRARY_NAME not in listed_builtins()
    items = builtins_payload()["items"]
    assert isinstance(items, list)
    assert LIBRARY_NAME not in {item["name"] for item in items}


@pytest.mark.usefixtures("registry_row")
def test_repro_a_registry_row_under_the_prefix_is_not_listed() -> None:
    """A registry row under the prefix (an inline lowering only the library
    calls) is in the registry, which the library's bodies resolve through,
    and in no list a user reads."""
    from vera.builtins import listed_builtins
    from vera.introspect import builtins_payload

    assert REGISTRY_NAME in BUILTINS
    assert REGISTRY_NAME not in listed_builtins()
    items = builtins_payload()["items"]
    assert isinstance(items, list)
    assert REGISTRY_NAME not in {item["name"] for item in items}


_DOMAIN_CACHES = ("builtin_domains", "builtin_domain_names", "domain_contract",
                  "call_contract", "clause_types", "clause_calls")


@pytest.mark.parametrize("requires, refused", [
    ('string_is_char_boundary("ab", @Nat.0)', False),
    (f"{LIBRARY_NAME}(JNull, JNull, JNull) == JNull", True),
])
def test_repro_a_registry_domain_naming_the_prefix_is_refused_loudly(
        monkeypatch: pytest.MonkeyPatch, requires: str, refused: bool) -> None:
    """A registry row's `requires` (#509) may call a library function, and
    is checked as a program's declaration is: one that calls a function
    under the prefix is refused when the clause is first typed, never
    compiled.  The verdict is the boundary as built; a family that needs a
    `vera_` predicate in a domain lifts it by checking the clause in the
    library's namespace."""
    from vera import builtin_domains
    from vera.builtins import Domain

    monkeypatch.setitem(BUILTINS, "probe_row", dataclasses.replace(
        BUILTINS["string_from_char_code"], name="probe_row",
        domain=Domain(requires=requires)))
    for cached in _DOMAIN_CACHES:
        getattr(builtin_domains, cached).cache_clear()
    try:
        if refused:
            with pytest.raises(ValueError, match=f"'{LIBRARY_NAME}' is reserved"):
                builtin_domains.clause_types("probe_row")
        else:
            builtin_domains.clause_types("probe_row")
    finally:
        monkeypatch.undo()
        for cached in _DOMAIN_CACHES:
            getattr(builtin_domains, cached).cache_clear()


#: The library's function edited to fail: it reads past the cell.
_FAILING = (
    "private fn vera_json_cell(@Json, @Json, @Json -> @Json)\n"
    "  requires(true)\n  ensures(true)\n  effects(pure)\n{\n"
    "  [@Json.2, @Json.1, @Json.0][3]\n}\n")

_STRINGIFY_CALLER = f"""\
private fn written(@Json -> @Int)
{C}{{
  string_length(json_stringify(@Json.0)) + 1
}}

public fn main(@Unit -> @Int)
{C}{{
  written(JArray([JNull, JNull])) + 1
}}
"""


def _failure(tmp_path: Path) -> dict[str, object]:
    """The E800 of the program whose ``json_stringify`` call reaches the
    library's function edited to fail."""
    from tests.test_library_where_helpers_1731 import edited_library

    entry = tmp_path / "main.vera"
    entry.write_text(_STRINGIFY_CALLER, encoding="utf-8")
    with edited_library({LIBRARY_NAME: _FAILING}, "namespace-failure"):
        envelope = vera_pipeline.cli("run", "--json", entry).json()
    [diag] = [d for d in envelope["diagnostics"] if d["error_code"] == "E800"]
    assert isinstance(diag, dict)
    return diag


def test_repro_a_failure_in_the_library_function_is_the_program_s_call(
        tmp_path: Path) -> None:
    """A check that fails inside a ``vera_`` function is placed as one in
    any library body is (spec §9.1.2): at the program's function whose call
    reached the library (``json_stringify``, whose body reaches
    ``vera_json_cell``), never at a line of the
    library's source, and its message does not name the internal function.
    """
    diag = _failure(tmp_path)
    location = diag["location"]
    assert isinstance(location, dict)
    assert (Path(str(location["file"])).resolve()
            == (tmp_path / "main.vera").resolve())
    assert diag["source_line"] == "private fn written(@Json -> @Int)"
    description = str(diag["description"])
    assert description.startswith("Array index out of bounds (in the library)")
    assert LIBRARY_NAME not in description
    assert "(line" not in description


@pytest.mark.xfail(strict=True, reason=(
    "The message is interned in the module when the function is compiled, "
    "and a vera_ function is compiled once for every built-in that shares "
    "it, so its text cannot name the one the program called; naming it "
    "needs the host to read the backtrace, in both hosts"))
def test_repro_a_failure_in_the_library_function_names_the_built_in(
        tmp_path: Path) -> None:
    assert "json_stringify" in str(_failure(tmp_path)["description"])


#: A program that declares a data type the library's regex.vera declares, in
#: each position that binds a type name.
_LIBRARY_TYPE = {
    "data": "private data VeraRegexStep { Mk(Nat) }\n",
    "alias": "type VeraRegexStep = Int;\n",
    "type parameter": f"private forall<VeraRegexStep> fn f(@VeraRegexStep -> @VeraRegexStep)\n{C}"
                      "{\n  @VeraRegexStep.0\n}\n",
}


@pytest.mark.parametrize("position", list(_LIBRARY_TYPE))
def test_repro_a_data_type_the_library_declares_is_refused_once(position: str) -> None:
    """A name in the namespace is E154 whether or not the library declares
    it (spec §8.4.1): the regular expressions' data types are the first it
    declares there, and are not among the prelude's reserved names (E158),
    which a program may mention and `scripts/render_lists.py` lists."""
    from vera.prelude import prelude_adt_names, reserved_type_names

    assert "VeraRegexStep" in prelude_adt_names()
    assert "VeraRegexStep" not in reserved_type_names()
    checked = vera_pipeline.check(_LIBRARY_TYPE[position])
    assert [d.error_code for d in checked.errors] == ["E154"], checked.errors
