"""A library function's `requires` is checked at every call (#1731).

The standard library's functions are callees like any other (spec §6.4.2), so
a call of one owes its `requires`: proved at the call (Tier 1), refused where
a counterexample exists (E501), and disclosed as a run-time check where the
verifier cannot decide it (E532).  The class is every library built-in whose
declaration writes a clause, at every place a program can write a call of it.
One reader answers what a call owes, `vera.builtin_domains.call_contract`.

The matrix takes the built-ins from the registry, so a library function given
a `requires` reddens `test_every_clause_has_a_call` until it has a row, and
crosses each with the positions a call can stand in and with a premise that
establishes the clause and one that does not.  Two oracles, neither the
library's reading:

- the statuses are §6.4.2's, stated by each position and each call;
- where the clause names only what a program can call, the same program over a
  function the program declares itself, with the clause copied from the
  library's text, records the same statuses, codes and lines.

Each cell also joins the obligations with the checks the module holds (no
E541, no W004) and runs: a call outside the clause stops at the library
function's own check, and one inside it does not stop.

`tests/test_evaluated_position_obligations_1480.py` crosses `md_has_heading`
with every evaluation root and sub-position; this file adds the routes that
one does not write, and every other built-in with a clause.
"""

from __future__ import annotations

import functools
import json
import subprocess
import sys
from dataclasses import dataclass, replace
from pathlib import Path

import pytest

from tests import pipeline
from vera import ast
from vera.builtin_domains import (
    CallContract, _library_contract, call_contract, contract_owed)
from vera.builtins import BUILTINS, Prelude
from vera.fold import walk
from vera.formatter import format_expr_canonical
from vera.obligations.session import VerificationSession
from vera.prelude import (
    _library_fns,
    in_library_namespace,
    library_declaration,
    library_operations,
)
from vera.smt import SmtContext

pytestmark = pytest.mark.matrix(decides=[
    "vera/builtin_domains.py",
    "vera/prelude.py",
    "vera/smt.py",
    "vera/verifier.py",
    "vera/obligations/table.py",
])

ROOT = Path(__file__).resolve().parent.parent


@dataclass(frozen=True)
class Call:
    """A call of a library built-in over one `@Nat` value ``{v}``."""

    #: The call, and what reads its result as a `@Bool`.
    call: str
    wrap: str
    #: Over ``{v}``: where the clause holds, and a value on each side.
    holds: str
    good: int
    bad: int
    #: The same call of `_twin`'s function, over the arguments the clause
    #: reads; empty where no program can write the clause.
    own: str = ""


CALLS: dict[str, Call] = {
    "md_has_heading": Call(
        "md_has_heading(MdDocument([]), {v})", "{c} || true",
        "{v} >= 1 && {v} <= 6", 2, 9, own="own_md_has_heading({v})"),
    "html_to_string": Call(
        "html_to_string(tree({v}))", "string_length({c}) >= 0",
        "{v} == 0", 0, 1),
    "decimal_from_float": Call(
        "decimal_eq(decimal_from_float(if {v} == 0 then {{ 1.5 }}"
        " else {{ nan() }}), decimal_from_int(0))",
        "{c} || true", "{v} == 0", 0, 1,
        own="own_decimal_from_float(if {v} == 0 then {{ 1.5 }} else {{ nan() }})"),
}

HELPERS = """
private fn tree(@Nat -> @HtmlNode)
  requires(true)
  ensures(true)
  effects(pure)
{
  if @Nat.0 == 0 then { HtmlText("a") } else { HtmlComment("-->") }
}
"""


def _nontrivial(fn: ast.FnDecl) -> tuple[ast.Requires, ...]:
    return tuple(
        c for c in fn.contracts if isinstance(c, ast.Requires)
        and not (isinstance(c.expr, ast.BoolLit) and c.expr.value))


def _library_clauses() -> set[str]:
    return {fn.name for fn in _library_fns()
            if fn.name in BUILTINS and _nontrivial(fn)}


def _decidable(name: str) -> bool:
    """Whether the clause names only built-ins the verifier models: one that
    calls a function of the library's own is decided by no premise."""
    return not any(
        isinstance(node, ast.FnCall) and in_library_namespace(node.name)
        for node in walk(_contract(name).requires.expr))


def _contract(name: str) -> CallContract:
    contract = call_contract(name)
    assert contract is not None, name
    return contract


def _clause(name: str) -> str:
    return format_expr_canonical(_contract(name).requires.expr)


# ---------------------------------------------------------------------------
# One home for the clause, one reader
# ---------------------------------------------------------------------------


def test_every_clause_has_a_call() -> None:
    assert set(CALLS) == _library_clauses()
    assert {name for name in CALLS if _decidable(name)} == {
        name for name, call in CALLS.items() if call.own}


def test_no_builtin_writes_its_clause_twice() -> None:
    """No built-in has both a record's domain and a library declaration:
    the declaration's `requires` is the clause's one home."""
    assert not {name for name, spec in BUILTINS.items()
                if isinstance(spec.lowering, Prelude)
                and spec.domain is not None}


def test_the_reader_gives_every_clause_the_library_writes() -> None:
    """Read from the declarations: each built-in's one non-trivial
    `requires`, with its own parameters and type variables, or nothing."""
    for fn in _library_fns():
        if fn.name not in BUILTINS:
            continue
        written = _nontrivial(fn)
        assert len(written) <= 1, fn.name
        read = call_contract(fn.name)
        assert (read is not None) is bool(written), fn.name
        if read is not None:
            assert read.requires == written[0], fn.name
            assert read.params == fn.params, fn.name
            assert read.forall_vars == fn.forall_vars, fn.name


def test_a_second_clause_is_refused_where_it_is_read(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """Two obligations at one call would be one record, so a library
    built-in that writes two clauses stops the first program that calls it,
    never drops one."""
    decl, aliases = library_declaration("md_has_heading")
    twice = replace(decl, contracts=(*_nontrivial(decl), *decl.contracts))
    monkeypatch.setattr(
        "vera.prelude.library_declaration", lambda name: (twice, aliases))
    with pytest.raises(ValueError, match="more than one `requires`"):
        _library_contract.__wrapped__("md_has_heading")


def test_an_operations_clause_is_read_from_its_definition() -> None:
    """`IO.op(...)` is a call of `io_op` written as no `FnCall`: the reader
    asked about the qualified call gives the definition's clause, and its
    own matrix is `tests/test_random_in_module_1502.py`."""
    fns = {fn.name: fn for fn in _library_fns()}
    assert library_operations()
    for (effect, op), definition in library_operations().items():
        written = _nontrivial(fns[definition])
        read = contract_owed(ast.QualifiedCall(effect, op, ()))
        assert (() if read is None else (read.requires,)) == written, definition


# ---------------------------------------------------------------------------
# The positions
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Position:
    """A program holding the call at one place.  ``CALL`` is the call, read
    as a `@Bool`, and ``PRE`` the premise; its entry is `f(@Nat -> @Bool)`."""

    source: str
    #: Whether the walk reads the enclosing slots there; a fresh scope (a
    #: closure's body, a quantifier's predicate, a handler's clause) is
    #: entered without them, so every call there is E532.
    reads: bool = True


def _fn(body: str, *, pre: str = "PRE", more: str = "", ens: str = "true",
        tail: str = "", sig: str = "f(@Nat -> @Bool)",
        visibility: str = "public") -> str:
    return (f"\n{visibility} fn {sig}\n  requires({pre})\n{more}"
            f"  ensures({ens})\n  effects(pure)\n{{\n  {body}\n}}\n{tail}")


def _handled(get: str, body: str) -> str:
    return ("handle[State<Bool>](@Bool = true) { get(@Unit) -> { " + get
            + " }, put(@Bool) -> { resume(()) } } in { " + body + " }")


POSITIONS: dict[str, Position] = {
    "body": Position(_fn("CALL")),
    "let": Position(_fn("let @Bool = CALL;\n  @Bool.0")),
    "if condition": Position(_fn("if CALL then { true } else { false }")),
    "match scrutinee": Position(_fn(
        "match Some(CALL) { Some(@Bool) -> @Bool.0, None -> false }")),
    "argument": Position(_fn("string_length(show(CALL)) >= 0")),
    "assert": Position(_fn("assert(CALL);\n  true")),
    "requires": Position(_fn("true", more="  requires(CALL)\n")),
    "ensures": Position(_fn("true", ens="CALL")),
    "handled body": Position(_fn(_handled("resume(@Bool.0)", "CALL"))),
    "handler clause": Position(
        _fn(_handled("resume(CALL)", "get(())")), reads=False),
    "closure body": Position(_fn(
        "apply_fn(fn(@Nat -> @Bool) effects(pure) { CALL }, @Nat.0)"),
        reads=False),
    "quantifier": Position(_fn(
        "forall(@Nat, @Nat.0 + 1, fn(@Nat -> @Bool) effects(pure) { CALL })"),
        reads=False),
    # Obligated once, at the declaration, under its base type's facts.
    "refinement predicate": Position(
        "\ntype Held = { @Nat | PRE && (CALL) };\n"
        + _fn("let @Held = @Nat.0;\n  true")),
    "where helper": Position(_fn("helper(@Nat.0)", tail=(
        "where {\n  fn helper(@Nat -> @Bool)\n    requires(PRE)\n"
        "    ensures(true)\n    effects(pure)\n  {\n    CALL\n  }\n}\n"))),
    "generic function": Position(
        _fn("CALL", sig="held(@T, @Nat -> @Bool)",
            visibility="private forall<T>") + _fn("held(true, @Nat.0)")),
    "a callee's requires": Position(
        _fn("true", sig="holds(@Nat -> @Bool)", more="  requires(CALL)\n",
            visibility="private") + _fn("holds(@Nat.0)")),
}


def _twin(name: str) -> str:
    """A function the program declares, with the library's clause over the
    parameters it reads.  Those alone: a call of a program's own function is
    undecided where any argument has no term, and `md_has_heading`'s block
    has none, which the clause does not read."""
    contract = _contract(name)
    read = {node.type_name for node in walk(contract.requires.expr)
            if isinstance(node, ast.SlotRef)}
    params = ", ".join(
        f"@{p.name}" for p in contract.params
        if isinstance(p, ast.NamedType) and p.name in read)
    return _fn("true", pre=_clause(name), sig=f"own_{name}({params} -> @Bool)",
               visibility="private")


def _program(position: str, name: str, premise: str, *,
             twin: bool = False) -> str:
    call = CALLS[name]
    text = (call.own if twin else call.call).format(v="@Nat.0")
    helpers = HELPERS if "tree(" in text else ""
    if twin:
        helpers += _twin(name)
    return helpers + (POSITIONS[position].source
                      .replace("CALL", call.wrap.format(c=text))
                      .replace("PRE", premise.format(v="@Nat.0")))


@functools.cache
def _verified(source: str) -> pipeline.Verified:
    return pipeline.verify(source, file="library_requires.vera", reconcile=True)


def _records(source: str, clause: str) -> list[tuple[str, str, int]]:
    """Status, code and line of each record of *clause* at a call."""
    return sorted((o.status, o.error_code or "", o.line)
                  for o in _verified(source).obligations
                  if o.kind == "call_pre" and o.expr_text == clause)


@pytest.mark.parametrize("premise", ["satisfied", "unbounded"])
@pytest.mark.parametrize("name", sorted(CALLS))
@pytest.mark.parametrize("position", sorted(POSITIONS))
def test_a_call_owes_the_clause(position: str, name: str, premise: str) -> None:
    call = CALLS[name]
    written = call.holds if premise == "satisfied" else "true"
    source = _program(position, name, written)
    clause = _clause(name)
    if not _decidable(name) or not POSITIONS[position].reads:
        want = ("tier3", "E532")
    elif premise == "satisfied":
        want = ("verified", "")
    else:
        want = ("violated", "E501")

    verified = _verified(source)
    assert verified.checked.ok, verified.checked.errors
    records = _records(source, clause)
    assert {r[:2] for r in records} == {want}, (records, source)
    codes = [d.error_code for d in verified.diagnostics]
    assert not {"E541", "W004"} & set(codes), codes
    # Refused or disclosed, once for each record.
    assert [c for c in codes if c in ("E501", "E532")] == (
        [want[1]] * len(records) if want[1] else []), (codes, source)

    if _decidable(name):
        shift = _twin(name).count("\n")
        own = _records(_program(position, name, written, twin=True), clause)
        assert [(s, c, line - shift) for s, c, line in own] == records

    compiled = pipeline.compile(source, file="library_requires.vera")
    inside = pipeline.run(compiled, "f", [call.good])
    if position != "quantifier":  # which also asks of every smaller value
        assert inside.trap is None, inside.trap
    outside = pipeline.run(compiled, "f", [call.bad])
    assert outside.trap is not None
    assert outside.trap.kind == "contract_violation"
    if premise == "unbounded":
        assert f"Precondition violation in {name}(" in str(outside.trap)


@pytest.mark.parametrize("name", sorted(CALLS))
def test_a_call_no_premise_decides_is_disclosed(name: str) -> None:
    """Over a value the verifier cannot state, a `match` arm's binder under
    a scrutinee it has no term for: Tier 3 (E532), and the library
    function's own check stops the value outside the clause."""
    call = CALLS[name]
    body = ("match map_get(map_insert(map_new(), 1, @Nat.0), 1) {\n"
            f"    Some(@Nat) -> {call.wrap.format(c=call.call.format(v='@Nat.0'))},\n"
            "    None -> true\n  }")
    source = HELPERS + _fn(body, pre="true")
    verified = _verified(source)
    assert verified.ok, verified.errors
    assert [r[:2] for r in _records(source, _clause(name))] == [("tier3", "E532")]
    assert not {"E541", "W004"} & {d.error_code for d in verified.diagnostics}
    compiled = pipeline.compile(source, file="library_requires.vera")
    assert pipeline.run(compiled, "f", [call.good]).trap is None
    trap = pipeline.run(compiled, "f", [call.bad]).trap
    assert trap is not None
    assert f"Precondition violation in {name}(" in str(trap)


# ---------------------------------------------------------------------------
# The reported programs, and the routes no template holds
# ---------------------------------------------------------------------------

_LEVEL_9 = """\
public fn bad(@String -> @Bool)
  requires(true)
  ensures(true)
  effects(pure)
{
  match md_parse(@String.0) {
    Ok(@MdBlock) -> md_has_heading(@MdBlock.0, 9),
    Err(@String) -> false
  }
}
"""

_WRITTEN = """\
public fn f(@String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  match html_parse(@String.0) {
    Ok(@HtmlNode) -> html_to_string(@HtmlNode.0),
    Err(@String) -> @String.0
  }
}
"""


def _pre_records(source: str) -> list[tuple[str, str]]:
    return [(o.status, o.error_code or "") for o in _verified(source).obligations
            if o.kind == "call_pre"]


def test_repro_a_level_outside_the_clause_is_refused() -> None:
    """The reported instance: `vera verify` said OK."""
    verified = _verified(_LEVEL_9)
    assert _pre_records(_LEVEL_9) == [("violated", "E501")]
    (error,) = verified.errors
    assert (error.location.line, error.location.column) == (7, 21)
    # The clause in the call's own terms, and a guard to write.
    assert "requires(@Nat.0 >= 1 && @Nat.0 <= 6)" in error.description
    assert "9 >= 1 && 9 <= 6" in error.description
    assert "if 9 >= 1 && 9 <= 6 then" in error.fix


def test_repro_a_level_inside_the_clause_is_proved() -> None:
    source = _LEVEL_9.replace("@MdBlock.0, 9)", "@MdBlock.0, 6)")
    assert _pre_records(source) == [("verified", "")]
    assert _verified(source).ok
    assert not _verified(source).warnings


def test_repro_an_undecided_clause_is_disclosed() -> None:
    """`html_to_string`'s clause was a Tier 3 row with no warning."""
    verified = _verified(_WRITTEN)
    assert _pre_records(_WRITTEN) == [("tier3", "E532")]
    assert verified.ok
    (warning,) = verified.warnings
    assert warning.error_code == "E532"
    assert "html_to_string" in warning.description


def test_repro_the_upgrade_notes_guard() -> None:
    """The changelog's note: the guard it tells a program to write."""
    source = _fn(
        "if @Nat.0 >= 1 && @Nat.0 <= 6 then "
        "{ md_has_heading(MdDocument([]), @Nat.0) } else { false }", pre="true")
    assert _pre_records(source) == [("verified", "")]
    assert _verified(source).ok
    ran = pipeline.run(source, "f", [9], file="library_requires.vera")
    assert ran.trap is None
    assert ran.value == 0


#: Run in a process of its own: the library's source is read once and every
#: reader caches what it takes from it, so the clause is written before any
#: of them reads.
_WRITTEN_IN = '''\
import json, sys
sys.path.insert(0, sys.argv[1])
from vera import prelude

source = prelude.library_source
OLD = "requires(true)"
NEW = ("requires(match @Option<VeraT>.0"
       " { Some(@VeraT) -> true, None -> false })")

def written(name):
    text = source(name)
    if name == "option":
        at = text.index(OLD, text.index("fn option_unwrap_or("))
        text = text[:at] + NEW + text[at + len(OLD):]
    return text

prelude.library_source = written
from tests import pipeline

out = {}
for call in sys.argv[2:]:
    program = f"""
public fn f(@Unit -> @Bool)
  requires(true)
  ensures(true)
  effects(pure)
{{
  {call}
}}
"""
    verified = pipeline.verify(program, file="g.vera", reconcile=True)
    trap = pipeline.run(program, "f", [], file="g.vera").trap
    out[call] = [
        sorted([o.status, o.error_code or ""] for o in verified.obligations
               if o.kind == "call_pre"),
        [d.error_code for d in verified.diagnostics],
        trap and trap.kind]
print(json.dumps(out))
'''


def test_repro_a_generic_functions_clause_is_owed() -> None:
    """No generic library function writes a clause today.  One written into
    the library's source is disclosed at each call, never silent, and joins
    the check the called instance makes."""
    want = {
        "option_unwrap_or(Some(1), 2) == 1": [
            [["tier3", "E532"]], ["E532"], None],
        "option_unwrap_or(None, 2) == 2": [
            [["tier3", "E532"]], ["E532"], "contract_violation"],
    }
    out = subprocess.run(
        [sys.executable, "-c", _WRITTEN_IN, str(ROOT), *want],
        capture_output=True, text=True, encoding="utf-8", cwd=ROOT,
        check=False)
    assert out.returncode == 0, out.stderr
    assert json.loads(out.stdout) == want


@pytest.mark.parametrize(("level", "want"), [
    ("2", ("verified", "")), ("9", ("violated", "E501"))],
    ids=["inside", "outside"])
def test_repro_a_piped_call(level: str, want: tuple[str, str]) -> None:
    source = _fn(f"MdDocument([]) |> md_has_heading({level})", pre="true")
    assert _pre_records(source) == [want]


def test_repro_a_call_of_an_imported_module(tmp_path: Path) -> None:
    """Obligated where it is written: in the module's own run, and at the
    importer's qualified call of a function whose `requires` holds it."""
    (tmp_path / "lib.vera").write_text(
        "module lib;\n" + _fn("md_has_heading(MdDocument([]), 9)",
                              sig="level(@Nat -> @Bool)", pre="true")
        + _fn("true", sig="titled(@Nat -> @Bool)", pre="true",
              more="  requires(md_has_heading(MdDocument([]), @Nat.0) || true)\n"),
        encoding="utf-8")
    main = tmp_path / "main.vera"
    main.write_text(
        "import lib(level, titled);\n"
        + _fn("lib::titled(if md_has_heading(MdDocument([]), 9)"
              " then { 1 } else { 2 })", pre="true"),
        encoding="utf-8")
    lib = pipeline.verify(tmp_path / "lib.vera", reconcile=True)
    assert sorted((o.fn_name, o.status, o.error_code) for o in lib.obligations
                  if o.kind == "call_pre") == [
        ("level", "violated", "E501"), ("titled", "violated", "E501")]
    v = pipeline.verify(main, reconcile=True)
    records = [(o.status, o.error_code) for o in v.obligations
               if o.kind == "call_pre"
               and o.expr_text == _clause("md_has_heading")]
    assert records == [("violated", "E501")], v.obligations


def test_repro_a_library_function_has_no_qualified_call() -> None:
    """A program reaches a library function by its own name alone, so no
    call of one is a `ModuleCall`."""
    source = "module ma;\n" + _fn(
        "ma::md_has_heading(MdDocument([]), 9)", pre="true")
    assert not pipeline.check(source, file="ma.vera").ok


def test_repro_the_session_the_language_server_asks_agrees() -> None:
    """The warm session the LSP's proof methods read: the same records, and
    an edit of the level alone is a new answer."""
    session = VerificationSession()
    good = _LEVEL_9.replace("@MdBlock.0, 9)", "@MdBlock.0, 6)")
    for source, want in ((good, ("verified", "")),
                         (_LEVEL_9, ("violated", "E501")),
                         (good, ("verified", ""))):
        result = session.verify_source(source, file="library_requires.vera")
        assert [(o.status, o.error_code or "") for o in result.obligations
                if o.kind == "call_pre"] == [want]


@pytest.mark.parametrize(
    "premise", ["true", CALLS["md_has_heading"].holds],
    ids=["unbounded", "satisfied"])
def test_repro_vera_test_reads_it_as_a_programs_own(premise: str) -> None:
    """`vera test` classifies and exercises a caller as it does the caller
    of a function the program declares."""
    outcomes = []
    for twin in (False, True):
        tested = pipeline.contract_test(
            _program("body", "md_has_heading", premise, twin=twin),
            file="library_requires.vera", trials=20)
        (f,) = [r for r in tested.result.functions if r.fn_name == "f"]
        outcomes.append((f.category, tested.ok))
    assert outcomes[0] == outcomes[1]
    assert outcomes[0] == (("failed", False) if premise == "true"
                           else ("verified", True))


#: A call nested in the argument its own clause names twice: a library
#: function's, and a built-in's whose clause its record holds.
_NESTED = {
    "md_has_heading": (
        "@MdBlock", "1",
        "if md_has_heading(@MdBlock.0, {0}) then {{ 1 }} else {{ 2 }}"),
    "string_char_code": (
        "@String", "0", "nat_to_int(string_char_code(@String.0, {0}))"),
    "array_range": ("@Bool", "3", "array_length(array_range(0, {0}))"),
}


def test_repro_a_nested_call_does_not_double_the_checks(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """The clause names the argument twice, and the argument holds another
    such call: at eight levels the clauses are checked a few times a level
    for each level, where each level doubled them."""
    for name, (param, value, wrap) in _NESTED.items():
        for _ in range(8):
            value = wrap.format(value)
        count = 0
        check = SmtContext._check_builtin_clause

        def counted(self: SmtContext, *args: object) -> None:
            nonlocal count
            count += 1
            assert count <= 200, name
            check(self, *args)  # type: ignore[arg-type]

        with monkeypatch.context() as patch:
            patch.setattr(SmtContext, "_check_builtin_clause", counted)
            verified = pipeline.verify(
                f"private fn f({param} -> @Int)\n  requires(true)\n"
                f"  ensures(true)\n  effects(pure)\n{{\n  {value}\n}}\n")
        assert len([o for o in verified.obligations
                    if o.kind == "call_pre"]) == 8, name


def test_repro_an_argument_the_clause_does_not_name_is_not_asked_for() -> None:
    """The verifier reads no value of a closure's parameter: the level, which
    is all the clause names, is proved all the same."""
    verified = pipeline.verify("""\
public fn f(@Array<MdBlock> -> @Array<Bool>)
  requires(true)
  ensures(true)
  effects(pure)
{
  array_map(@Array<MdBlock>.0, fn(@MdBlock -> @Bool) effects(pure) {
    md_has_heading(@MdBlock.0, 3)
  })
}
""")
    assert [o.status for o in verified.obligations
            if o.kind == "call_pre"] == ["verified"]
