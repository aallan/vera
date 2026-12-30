"""#2046: a function's locals follow the values live at once, not its size.

THE MECHANISM.  Code generation gives every temporary its own WebAssembly
local (`WasmContext.alloc_local` never hands an index out twice), so a
function's declared locals grew with everything written in it: 40,807 for
200 match arms, and the engine then took 2.8 GB to compile it.
`vera/wasm/local_reuse.py` renumbers each finished function by where its
locals are live.

THE CLASS.  Every kind of expression, statement, pattern, contract clause,
built-in call and effect operation that a body can repeat, in each of the
functions code generation assembles: a declaration's body, a lifted
closure's body and a derived `show` / `hash` helper.

THE INSTRUMENT.  A function with `N` repeats of a kind and one with `2N`
declare the same number of locals.  The kinds are the syntax tree's classes,
the operators, the built-in registry and the effect and ability registry,
read from the compiler, so a new member with no row fails
:func:`test_every_syntax_class_has_a_row`.  Each generic built-in is
instantiated at a scalar and at every shape of heap value, since an emitter
that roots one reads its local.  Every row's emitters must ask for more
locals at `2N` than at `N`, or the row would hold with no reuse at all; the
kinds that ask for none are :data:`NO_LOCALS` and no row.  The kinds whose
values are live together (:data:`GROWS`) must grow, and by the same number
of locals for every repeat: their reason is a claim, and it is tested.
"""

from __future__ import annotations

import re
from collections.abc import Callable, Sequence
from dataclasses import dataclass, field
from pathlib import Path

import pytest

from tests import pipeline
from vera import ast
from vera.builtins import listed_builtins
from vera.environment import FunctionInfo, TypeEnv
from vera.wasm import context
from vera.types import (
    AdtType, ConcreteEffectRow, FunctionType, Type, TypeVar, pretty_type,
    strip_builtin_typevar_marker, substitute, INT, STRING,
)

pytestmark = pytest.mark.matrix(decides=[
    # The numbering, and the allocator that hands it one local a value.
    "vera/wasm/local_reuse.py", "vera/wasm/context.py",
    # The four texts that are finished through it.
    "vera/codegen/functions.py", "vera/codegen/closures.py",
    "vera/wasm/calls_handlers.py",
    # The emitters that write a root's local before they push it.
    "vera/wasm/calls_arrays.py", "vera/wasm/calls_encoding.py"])

#: The repeats compared: `N` and `2N`.
N = 4

_PRELUDE = """\
private data P { MkP(Int, String) }

private data L { Nil, Cons(Int, L) }

private data Colour { Red, Green }

private fn mk(@Int -> @String)
  requires(true) ensures(true) effects(pure)
{ int_to_string(@Int.0) }

private fn mkp(@Int -> @P)
  requires(true) ensures(true) effects(pure)
{ MkP(@Int.0, "x") }

"""

#: `f`'s parameters: one of every type an argument is taken from.
_PARAMS = ("Int", "Nat", "Bool", "Byte", "Float64", "String", "Decimal",
           "Json", "HtmlNode", "MdBlock", "UrlParts", "P", "L", "Colour")


# =====================================================================
# Expressions of a type, for the registries' signatures
# =====================================================================


def _named(ty: Type) -> str:
    return strip_builtin_typevar_marker(pretty_type(ty))


def value(ty: Type) -> str:
    """An expression of type *ty* that builds a new value where one can be
    written, and reads a parameter otherwise."""
    if isinstance(ty, FunctionType):
        params = ", ".join(f"@{_named(p)}" for p in ty.params)
        return (f"fn({params} -> @{_named(ty.return_type)}) effects(pure) "
                f"{{ {value(ty.return_type)} }}")
    if isinstance(ty, AdtType) and ty.type_args:
        args = [value(a) for a in ty.type_args]
        return {
            "Array": lambda: f"[{args[0]}, {args[0]}]",
            "Option": lambda: f"Some({args[0]})",
            "Result": lambda: f"Ok({args[0]})",
            "Map": lambda: f"map_insert(map_new(), {args[0]}, {args[1]})",
            "Set": lambda: f"set_add(set_new(), {args[0]})",
            "Future": lambda: f"async({args[0]})",
        }[ty.name]()
    name = _named(ty)
    literal = {"Int": "3", "Nat": "3", "Bool": "true", "Float64": "1.5",
               "String": '"ab"', "Unit": "()", "Ordering": "Less"}
    return literal.get(name) or f"@{name}.0"


# =====================================================================
# The rows
# =====================================================================


@dataclass(frozen=True)
class Kind:
    """One kind: the program that repeats it *n* times."""

    source: Callable[[int], str]
    #: The start of the symbol of the function measured.
    symbol: str = "$:f"
    #: The modules the program imports, by file name.
    files: dict[str, str] = field(default_factory=dict)


def _program(body: str, *, ret: str = "Int", effects: str = "pure",
             contracts: str = "", ensures: str = "  ensures(true)\n",
             prelude: str = _PRELUDE) -> str:
    params = ", ".join(f"@{p}" for p in _PARAMS)
    return (f"{prelude}public fn f({params} -> @{ret})\n  requires(true)\n"
            f"{contracts}{ensures}  effects({effects})\n{{\n{body}\n}}\n")


def _statements(line: str, effects: str = "pure") -> Kind:
    """*line* as a statement, over and over (`{i}` is the repeat)."""
    def source(n: int) -> str:
        body = "".join(f"  {line.replace('{i}', str(i))};\n" for i in range(n))
        return _program(body + "  7", effects=effects)
    return Kind(source)


def _in_a_closure(line: str) -> Kind:
    def source(n: int) -> str:
        body = "".join(f"    {line.replace('{i}', str(i))};\n" for i in range(n))
        return _program("  apply_fn(fn(@Int -> @Int) effects(pure) {\n"
                        + body + "    7\n  }, 3)")
    return Kind(source, symbol="$anon_")


def _listed(before: str, item: str, sep: str, after: str, ret: str) -> Kind:
    """*item* repeated inside one expression."""
    return Kind(lambda n: _program(
        "  " + before + sep.join(item.replace("{i}", str(i)) for i in range(n))
        + after, ret=ret))


def _nested(before: str, core: str, after: str, ret: str) -> Kind:
    return Kind(lambda n: _program(
        "  " + "".join(before.replace("{i}", str(i)) for i in range(n))
        + core + after * n, ret=ret))


def _clauses(clause: str, effects: str = "pure", body: str = "  7",
             ensures: bool = False) -> Kind:
    def source(n: int) -> str:
        text = "".join(f"  {clause.replace('{i}', str(i))}\n" for i in range(n))
        return (_program(body, effects=effects, ensures=text) if ensures
                else _program(body, effects=effects, contracts=text))
    return Kind(source)


_STATE = ("handle[State<Int>](@Int = {i}) { get(@Unit) -> { resume(@Int.0) }, "
          "put(@Int) -> { resume(()) } } in { put(get(()) + 1); get(()) }")
_EXN = "handle[Exn<Int>] { throw(@Int) -> { @Int.0 } } in { throw({i}) }"
_MATCH = "let @Int = match {s} { {p} -> {i}, _ -> 9 }"


def _match(scrutinee: str, pattern: str) -> Kind:
    return _statements(_MATCH.replace("{s}", scrutinee).replace("{p}", pattern))


#: For every class of the syntax tree a body can repeat, its rows.
SYNTAX: dict[type[ast.Node], dict[str, Kind]] = {
    ast.IndexExpr: {
        "let": _statements("let @Int = [1, 2, 3][{i}]"),
        "String": _statements('let @String = ["a", "b"][0]')},
    ast.IntLit: {"let": _statements("let @Int = {i}")},
    ast.FloatLit: {"let": _statements("let @Float64 = {i}.5")},
    ast.StringLit: {"let": _statements('let @String = "s{i}"')},
    ast.InterpolatedString: {
        "let": _statements('let @String = "a \\(@Int.0) b \\(@Bool.0)"')},
    ast.BoolLit: {"let": _statements("let @Bool = true")},
    ast.UnitLit: {"statement": _statements("()")},
    ast.SlotRef: {
        "let": _statements("let @Int = @Int.0"),
        "let String": _statements("let @String = @String.0"),
        "let data": _statements("let @P = @P.0")},
    ast.ResultRef: {
        "ensures": _clauses("ensures(@Int.result != {i} + 100)", ensures=True)},
    ast.FnCall: {
        "scalar": _statements("let @Int = string_length(mk({i}))"),
        "String": _statements("let @String = mk({i})"),
        "data": _statements("let @P = mkp({i})")},
    ast.ConstructorCall: {
        "let": _statements('let @P = MkP({i}, "x")'),
        "Tuple": _statements('let @Tuple<Int, String> = Tuple({i}, "x")')},
    ast.NullaryConstructor: {"let": _statements("let @Colour = Red")},
    ast.QualifiedCall: {"IO.print": _statements("IO.print(mk({i}))", "<IO>")},
    ast.ModuleCall: {"let": Kind(
        lambda n: "import dep;\n\n" + _program("".join(
            f"  let @String = dep::twice(mk({i}));\n" for i in range(n)) + "  7"),
        files={"dep.vera": (
            "public fn twice(@String -> @String)\n  requires(true)\n"
            "  ensures(true)\n  effects(pure)\n"
            "{\n  string_concat(@String.0, @String.0)\n}\n")})},
    ast.AnonFn: {
        "apply": _statements(
            "let @Int = apply_fn(fn(@Int -> @Int) effects(pure) { @Int.0 }, {i})"),
        "capture": _statements(
            "let @String = apply_fn(fn(@Int -> @String) effects(pure) "
            "{ @String.0 }, {i})")},
    ast.IfExpr: {
        "scalar": _statements("let @Int = if @Bool.0 then { {i} } else { 4 }"),
        "String": _statements(
            'let @String = if @Bool.0 then { mk({i}) } else { "z" }'),
        "else-if chain": _nested(
            "if @Int.0 == {i} then { {i} } else { ", "0", " }", "Int")},
    ast.MatchExpr: {
        "arms, scalar": _listed("match @Int.0 { ", "{i} -> {i}", ", ",
                                ", _ -> 9 }", "Int"),
        "arms, String": _listed("match @Int.0 { ", "{i} -> mk({i})", ", ",
                                ', _ -> "z" }', "String"),
        "arms, arrays": _listed("match @Int.0 { ", '{i} -> [["a", "b"], ["c"]]',
                                ", ", ", _ -> [] }", "Array<Array<String>>"),
        "let, String": _statements(
            "let @String = match mkp({i}) { MkP(@Int, @String) -> @String.0 }")},
    ast.Block: {"let": _statements(
        "let @Int = { let @String = mk({i}); string_length(@String.0) }")},
    ast.HandleExpr: {
        "State": _statements("let @Int = " + _STATE),
        "Exn": _statements("let @Int = " + _EXN),
        "put in one body": Kind(lambda n: _program(
            "  handle[State<Int>](@Int = 1) { get(@Unit) -> { resume(@Int.0) }, "
            "put(@Int) -> { resume(()) } } in {\n"
            + "".join(f"    put(get(()) + {i});\n" for i in range(n))
            + "    get(())\n  }"))},
    ast.OldExpr: {"ensures": _clauses(
        "ensures(old(State<Int>) != {i} + 100)", "<State<Int>>", ensures=True)},
    ast.NewExpr: {"ensures": _clauses(
        "ensures(new(State<Int>) != {i} + 100)", "<State<Int>>", ensures=True)},
    ast.AssertExpr: {"statement": _statements("assert(@Int.0 + {i} != 77)")},
    ast.AssumeExpr: {"statement": _statements("assume(@Int.0 + {i} != 77)")},
    ast.ForallExpr: {"let": _statements(
        "let @Bool = forall(@Nat, 3, fn(@Nat -> @Bool) effects(pure) "
        "{ @Nat.0 < 3 })")},
    ast.ExistsExpr: {"let": _statements(
        "let @Bool = exists(@Nat, 3, fn(@Nat -> @Bool) effects(pure) "
        "{ @Nat.0 == 2 })")},
    ast.ArrayLit: {
        "let": _statements("let @Array<Int> = [{i}, 2]"),
        "scalars": _listed("[", "{i}", ", ", "]", "Array<Int>"),
        "checked": _listed("[", "@Int.0 * {i}", ", ", "]", "Array<Int>"),
        "Strings": _listed("[", '"{i}"', ", ", "]", "Array<String>"),
        "data": _listed("[", 'MkP({i}, "x")', ", ", "]", "Array<P>"),
        "arrays": _listed("[", '["a", "b"]', ", ", "]",
                          "Array<Array<String>>")},
    ast.ConstructorPattern: {
        "one level": _match("mkp({i})", "MkP(@Int, @String)"),
        "nested": _match("Some(mkp({i}))", "Some(MkP(3, @String))")},
    ast.NullaryPattern: {"match": _match("@Colour.0", "Red")},
    ast.BindingPattern: {"match": _match("Some({i})", "Some(@Int)")},
    ast.WildcardPattern: {"match": _match("Some({i})", "Some(_)")},
    ast.IntPattern: {"match": _match("@Int.0", "{i}")},
    ast.StringPattern: {"match": _match("@String.0", '"k{i}"')},
    ast.BoolPattern: {"match": _match("@Bool.0", "true")},
    ast.LetStmt: {"checked": _statements("let @Int = @Int.0 + {i}")},
    ast.LetDestruct: {"let": _statements("let MkP<@Int, @String> = mkp({i})")},
    ast.ExprStmt: {"call": _statements("mk({i})")},
    ast.Requires: {"clause": _clauses(
        "requires(string_length(@String.0) + {i} >= 0)")},
    ast.Ensures: {"clause": _clauses(
        "ensures(string_length(@String.0) + {i} >= 0)", ensures=True)},
}

#: The classes with no row, each with the reason.
NO_ROW: dict[type[ast.Node], str] = {
    ast.BinaryExpr: "a row for every operator, in `_operator_kinds`",
    ast.UnaryExpr: "a row for every operator, in `_operator_kinds`",
    ast.HoleExpr: "code generation refuses a typed hole, so none is compiled",
    ast.Decreases: "a function holds one such clause",
    ast.Invariant: "a data type holds one such clause, outside every function",
}

#: The values each kind of operand is written with.
_OPERANDS = {"Int": "@Int.0", "Nat": "@Nat.0", "Byte": "@Byte.0",
             "Float64": "@Float64.0", "String": "@String.0",
             "Bool": "@Bool.0", "P": "@P.0", "L": "@L.0"}
#: The operands the ordering operators and `compare` take (spec 9.8).
_ORDERED = ("Int", "Nat", "Byte", "Float64", "String")
_LOGIC = (ast.BinOp.AND, ast.BinOp.OR, ast.BinOp.IMPLIES)
_ARITHMETIC = (ast.BinOp.ADD, ast.BinOp.SUB, ast.BinOp.MUL, ast.BinOp.DIV,
               ast.BinOp.MOD)
_EQUALITY = (ast.BinOp.EQ, ast.BinOp.NEQ)


def _operator_kinds() -> dict[str, Kind]:
    kinds: dict[str, Kind] = {}
    for op in ast.BinOp:
        if op in _LOGIC:
            types = ["Bool"]
        elif op in _ARITHMETIC:
            types = ["Int", "Nat", "Float64"]
        elif op in _EQUALITY:
            types = list(_OPERANDS)
        else:
            types = list(_ORDERED)
        for ty in types:
            ret = ty if op in _ARITHMETIC else "Bool"
            x = _OPERANDS[ty]
            kinds[f"{op.name} {ty}"] = _statements(
                f"let @{ret} = {x} {op.value} {x}")
            if op in _ARITHMETIC or op in (ast.BinOp.AND, ast.BinOp.OR):
                kinds[f"{op.name} {ty}, a chain"] = _listed(
                    f"{x} {op.value} ", x, f" {op.value} ", "", ret)
    kinds["AND of string =="] = _listed(
        "", '@String.0 == "k{i}"', " && ", "", "Bool")
    for un in ast.UnaryOp:
        for ty in ("Bool",) if un is ast.UnaryOp.NOT else ("Int", "Float64"):
            kinds[f"{un.name} {ty}"] = _statements(
                f"let @{ty} = {un.value}{_OPERANDS[ty]}")
    return kinds


#: The calls whose arguments the checker reads together: a statement's `?`
#: placeholders are counted against its parameters.
_ARGUMENTS = {
    f"DB.{op}": '"SELECT a FROM t WHERE b = ? AND c = ?", [Some("x"), None]'
    for op in ("execute", "query")}


def _call(name: str, params: tuple[Type, ...], ret: Type,
          effects: str) -> Kind:
    args = _ARGUMENTS.get(name) or ", ".join(value(p) for p in params)
    if _named(ret) == "Never":
        return _statements(
            f"if @Bool.0 then {{ {name}({args}) }} else {{ () }}", effects)
    if _named(ret) == "Unit":
        return _statements(f"{name}({args})", effects)
    return _statements(f"let @{_named(ret)} = {name}({args})", effects)


#: What a type variable stands for: a scalar, then every shape of value the
#: collector has to be shown (a two-word value, an array, a data type, an
#: `Option` of one), since an emitter roots each its own way.
_INSTANCES: dict[str, Type] = {
    "Int": INT, "String": STRING,
    "Array<Int>": AdtType("Array", (INT,)),
    "P": AdtType("P", ()),
    "Option<P>": AdtType("Option", (AdtType("P", ()),)),
}


def _at(ty: Type, variables: tuple[str, ...], arg: Type) -> Type:
    return substitute(ty, {v: arg for v in variables})


def _key_variables(info: FunctionInfo) -> set[str]:
    """The type variables of *info* that a `Map` keys by or a `Set` holds:
    the checker takes no array or data type there, and no array for a
    `Map`'s value either (E135)."""
    return {ty.type_args[0].name
            for ty in (*info.param_types, info.return_type)
            if isinstance(ty, AdtType) and ty.name in ("Map", "Set")
            and isinstance(ty.type_args[0], TypeVar)}


def _builtin_kinds() -> dict[str, Kind]:
    kinds: dict[str, Kind] = {}
    functions = TypeEnv().functions
    for name in sorted(listed_builtins()):
        info = functions[name]
        effects = ("pure" if not isinstance(info.effect, ConcreteEffectRow)
                   else "<" + ", ".join(sorted(
                       e.name for e in info.effect.effects)) + ">")
        variables = tuple(info.forall_vars or ())
        keys = _key_variables(info)
        for label, arg in (_INSTANCES if variables else {"": INT}).items():
            key = arg if arg in (INT, STRING) else STRING
            if keys and (label.startswith("Array")
                         or keys == set(variables) and key != arg):
                continue  # no collection holds an array, nor keys by either
            chosen: dict[str, Type] = {
                v: key if v in keys else arg for v in variables}
            kinds[f"{name} {label}".strip()] = _call(
                name, tuple(substitute(p, chosen) for p in info.param_types),
                substitute(info.return_type, chosen), effects)
    return kinds


def _effect_kinds() -> dict[str, Kind]:
    kinds: dict[str, Kind] = {}
    env = TypeEnv()
    for effect in sorted(env.effects):
        info = env.effects[effect]
        variables = tuple(info.type_params or ())
        row = effect + ("<Int>" if variables else "")
        for op_name in sorted(info.operations):
            op = info.operations[op_name]
            kinds[f"{effect}.{op_name}"] = _call(
                f"{effect}.{op_name}",
                tuple(_at(p, variables, INT) for p in op.param_types),
                _at(op.return_type, variables, INT), f"<{row}>")
    equatable = {**_OPERANDS, "Option<P>": "Some(@P.0)"}
    shapes = {"Eq": equatable,
              "Ord": {ty: _OPERANDS[ty] for ty in _ORDERED}}
    every = {**equatable, "Array<Int>": "[1, 2]",
             "Array<Array<String>>": '[["a"]]',
             "Tuple<Int, String>": 'Tuple(1, "x")'}
    for ability in sorted(env.abilities):
        for op_name in sorted(env.abilities[ability].operations):
            op = env.abilities[ability].operations[op_name]
            ret = _named(op.return_type)
            for shape, x in shapes.get(ability, every).items():
                args = ", ".join([x] * len(op.param_types))
                kinds[f"{ability}.{op_name} {shape}"] = _statements(
                    f"let @{ret} = {op_name}({args})")
    return kinds


def _helper_kinds() -> dict[str, Kind]:
    """A derived `show` / `hash` helper of a recursive type whose
    constructor has *n* fields before the recursive one."""
    def source(op: str, ret: str) -> Callable[[int], str]:
        def build(n: int) -> str:
            fields = ", ".join(["Int", "String"] * n)
            data = f"private data R {{ End, More({fields}, R) }}\n\n"
            return data + _program(
                f"  {op}(@R.0)", ret=ret).replace("public fn f(", "public fn f(@R, ")
        return build
    return {"show": Kind(source("show", "String"), symbol="$show_"),
            "hash": Kind(source("hash", "Int"), symbol="$hash_")}


_KINDS: dict[str, Kind] = {
    **{f"{cls.__name__}: {label}": kind
       for cls, rows in SYNTAX.items() for label, kind in rows.items()},
    **{f"operator: {k}": v for k, v in _operator_kinds().items()},
    **{f"builtin: {k}": v for k, v in _builtin_kinds().items()},
    **{f"effect: {k}": v for k, v in _effect_kinds().items()},
    **{f"helper: {k}": v for k, v in _helper_kinds().items()},
    **{f"closure: {k}": v for k, v in {
        "checked": _in_a_closure("let @Int = @Int.0 * {i}"),
        "String": _in_a_closure("let @String = mk({i})"),
        "match": _in_a_closure(
            "let @String = match mkp({i}) { MkP(@Int, @String) -> @String.0 }"),
        "State": _in_a_closure("let @Int = " + _STATE),
    }.items()},
}

#: The kinds that ask for no local, whatever the repeat: their emitters leave
#: every value on WebAssembly's stack, or write it to memory as it is made.
#: Without reuse they declare the same number of locals at `N` and `2N` too,
#: so a row of theirs would say nothing about it.
NO_LOCALS = frozenset({
    "UnitLit: statement", "AssumeExpr: statement", "ArrayLit: scalars",
    "IfExpr: else-if chain", "MatchExpr: arms, scalar",
    "operator: ADD Float64, a chain", "operator: SUB Float64, a chain",
    "operator: MUL Float64, a chain", "operator: DIV Float64, a chain",
    "operator: AND Bool, a chain", "operator: OR Bool, a chain",
    "effect: Exn.throw", "effect: IO.print", "effect: IO.sleep",
    "effect: IO.stderr", "effect: State.put",
})

FLAT = {name: kind for name, kind in _KINDS.items() if name not in NO_LOCALS}

#: The kinds whose locals still follow the repeats, each with the reason:
#: its values are live at the same time, so no two of them can share.
GROWS: dict[str, tuple[Kind, str]] = {
    "lets read after the last of them": (
        Kind(lambda n: _program(
            "".join(f"  let @Int = string_length(mk({i}));\n" for i in range(n))
            + "  " + " + ".join(f"@Int.{i}" for i in range(n)))),
        "each `let` is read after the last one, so all are live there"),
    "interpolation parts": (
        _listed('"', "\\(@Int.0) ", "", '"', "String"),
        "a left fold of concatenations: each level's saved `$gc_sp` is live "
        "while the levels inside it run"),
    "nested constructors": (
        _nested("Cons({i}, ", "Nil", ")", "L"),
        "a constructor's fields are held while the next field is built"),
    "nested calls": (
        _nested("string_concat(", "@String.0", ', mk(1))', "String"),
        "each call's frame is held while its argument runs"),
}


# =====================================================================
# The instrument
# =====================================================================

_FUNC = re.compile(r"^  \(func (\S+)")
_LOCAL = re.compile(r"\(local ")


def declared(wat: str, symbol: str) -> int:
    """The most locals a function whose symbol starts with *symbol*
    declares in *wat*."""
    counts: dict[str, int] = {}
    name = ""
    for line in wat.splitlines():
        head = _FUNC.match(line)
        if head:
            name = head[1]
        elif name.startswith(symbol):
            counts[name] = counts.get(name, 0) + len(_LOCAL.findall(line))
    assert name and any(n.startswith(symbol) for n in _names(wat)), symbol
    return max(counts.values(), default=0)


def _names(wat: str) -> list[str]:
    return [m[1] for line in wat.splitlines() if (m := _FUNC.match(line))]


def _asked(monkeypatch: pytest.MonkeyPatch) -> list[int]:
    """The locals the emitters ask for from here on, one count for each text
    finished."""
    asked: list[int] = []
    real = context.finish_function

    def count(n_params: int, allocated: Sequence[tuple[str, str]],
              body: Sequence[str]) -> list[str]:
        asked.append(len(allocated))
        return real(n_params, allocated, body)

    monkeypatch.setattr(context, "finish_function", count)
    return asked


def _locals(kind: Kind, n: int, tmp_path: Path) -> int:
    source: str | Path = kind.source(n)
    if kind.files:
        source = pipeline.write_tree(
            tmp_path / str(n), {**kind.files, "main.vera": kind.source(n)})
    compiled = pipeline.compile(source)
    assert compiled.ok, [d.format() for d in compiled.errors]
    return declared(compiled.wat, kind.symbol)


@pytest.mark.parametrize("kind", FLAT)
def test_a_repeated_kind_declares_no_more_locals(
        kind: str, tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    asked = _asked(monkeypatch)
    once = _locals(FLAT[kind], N, tmp_path)
    before = sum(asked)
    twice = _locals(FLAT[kind], 2 * N, tmp_path)
    assert twice == once, f"{kind}: {once} locals at {N}, {twice} at {2 * N}"
    assert sum(asked) - before > before, (
        f"{kind}: its emitters ask for no more locals at {2 * N}, so this row "
        "holds without reuse")


def test_the_kinds_with_no_row_ask_for_no_local(
        tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """:data:`NO_LOCALS` is a claim: a kind whose emitter starts to ask for
    one belongs among the rows."""
    assert NO_LOCALS <= set(_KINDS)
    asked = _asked(monkeypatch)
    for name in sorted(NO_LOCALS):
        asked.clear()
        _locals(_KINDS[name], N, tmp_path)
        before = sum(asked)
        _locals(_KINDS[name], 2 * N, tmp_path)
        assert sum(asked) == 2 * before, name


@pytest.mark.parametrize("kind", GROWS)
def test_a_kind_whose_values_are_live_together_grows_by_the_repeat(
        kind: str, tmp_path: Path) -> None:
    row, reason = GROWS[kind]
    one, two, three = (_locals(row, n, tmp_path) for n in (N, 2 * N, 3 * N))
    assert two - one == three - two >= N, (kind, reason, one, two, three)


def _concrete(base: type[ast.Node]) -> set[type[ast.Node]]:
    """The classes of `vera.ast` below *base* that have none below them.  A
    class another test declares below a syntax class, to stand for one the
    grammar may gain, is alive for as long as its worker keeps it and is no
    part of the syntax tree."""
    below = {c for sub in base.__subclasses__()
             if sub.__module__ == ast.__name__ for c in _concrete(sub)}
    return below or {base}


def test_every_syntax_class_has_a_row() -> None:
    """The classes are the syntax tree's own, so a new one has to be given a
    row or a reason here."""
    classes = {c for base in (ast.Expr, ast.Pattern, ast.Stmt, ast.Contract)
               for c in _concrete(base)}
    assert classes == set(SYNTAX) | set(NO_ROW)
    assert not set(SYNTAX) & set(NO_ROW)


def test_repro_a_class_another_test_declares_is_not_a_syntax_class() -> None:
    """`tests/test_expr_fold.py` declares a contract kind of its own, and the
    worker that ran it still holds the class when the census runs."""

    class _Stranger(ast.Contract):
        pass

    assert _Stranger in ast.Contract.__subclasses__()
    assert _Stranger not in _concrete(ast.Contract)
    assert _concrete(ast.Contract) <= set(SYNTAX) | set(NO_ROW)


# =====================================================================
# The reported instances
# =====================================================================


def issue_program(arms: int) -> str:
    """#2046's program: *arms* match arms, each an array of 20 rows of two
    strings."""
    row = "[" + ", ".join(['["a", "b"]'] * 20) + "]"
    body = ",\n".join(f"    {i} -> {row}" for i in range(arms))
    return ("private fn tree(@Nat -> @Array<Array<String>>)\n"
            "  requires(true)\n  ensures(true)\n  effects(pure)\n"
            "{\n  match @Nat.0 {\n" + body + ",\n    _ -> []\n  }\n}\n\n"
            "public fn main(@Unit -> @Unit)\n"
            "  requires(true)\n  ensures(true)\n  effects(<IO>)\n"
            "{\n  IO.print(nat_to_string(array_length(tree(1))))\n}\n")


def test_repro_two_hundred_match_arms_share_their_locals() -> None:
    compiled = pipeline.compile(issue_program(200))
    assert compiled.ok, [d.format() for d in compiled.errors]
    assert declared(compiled.wat, "$:tree") < 20


def test_repro_a_sort_of_strings_writes_its_root_before_it_pushes_it(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """`array_sort_by` reserves a root for the element it holds before it
    holds one.  It pushed the element's local unwritten and relied on
    WebAssembly's zero, which a reused local does not have: the check
    refused the program with an E699.

    A guard on a fault that reuse introduces: with a local for every
    temporary the zero was there, so the program compiled before #2046 too.
    What turns this red is the emitter without its initialisation, which
    the last lines show by taking that out of the text it hands over."""
    kind = FLAT["builtin: array_sort_by String"]
    compiled = pipeline.compile(kind.source(2))
    assert compiled.ok, [d.format() for d in compiled.errors]

    real = context.finish_function
    #: The zero, then the push of the local it was written to.
    root = re.compile(r"i32\.const 0\nlocal\.set (\d+)\n(?=global\.get \$gc_sp\n"
                      r"i32\.const 16383\ni32\.and\nif\n"
                      r"  global\.get \$gc_sp\n  local\.get \1\n)")
    taken: list[int] = []

    def without(n_params: int, allocated: Sequence[tuple[str, str]],
                body: Sequence[str]) -> list[str]:
        text, n = root.subn("", "\n".join(body))
        taken.append(n)
        return real(n_params, allocated, text.split("\n"))

    monkeypatch.setattr(context, "finish_function", without)
    compiled = pipeline.compile(kind.source(2))
    assert max(taken) == 2, "one root a sort"
    assert [d.error_code for d in compiled.errors] == ["E699"]
    assert "nothing written" in compiled.errors[0].description
