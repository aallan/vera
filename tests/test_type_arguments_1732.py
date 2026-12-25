"""A parameterised type's arguments are held to what the type takes: the class
instrument for #1732.

THE CLASS.  A type argument the type does not take was accepted, and what
followed depended on the type: a `Map` keyed by a data type or a `Decimal`
compared its keys by address, so two equal keys were two entries, with every
gate green; `hash` of a type with no `Hash` passed the check and code
generation dropped the function; and a type written with the wrong number of
arguments was accepted where it was written.  The two facts behind it, which
types a collection is keyed by and which types each ability holds for, are
stated in `vera/abilities.py` and judged by its functions alone.

THE MATRICES.

* KEYS: the component type (`TYPES`) by the place that chooses it (`PLACES`)
  by the collection (a `Map` key, a `Set` element).  A refused cell reports
  E135 and nothing else; an accepted cell checks clean, compiles with no
  function dropped and runs, and where the place builds a collection from
  two equal values the run finds one entry.
* ABILITIES: the type by the ability by the way the operation is reached:
  called directly, on an `Option` of the value, in a generic whose `where`
  clause names the ability, in one with no constraint, and in a generic
  another generic calls.  An accepted cell runs.
* COUNTS: each built-in and user parameterised type, and four that take no
  argument, by the number of arguments written (none to three) by the
  position they are written at.

THE ORACLE is written here, from the specification (§9.4.3, §9.8.1, §2.10),
and not read from the compiler: `KEYS`, `HOLDS` and `COUNTS` are this file's
own tables.
"""

from __future__ import annotations

from dataclasses import dataclass

import pytest

from tests import pipeline
from vera.environment import TypeEnv

pytestmark = pytest.mark.matrix(decides=[
    "vera/abilities.py", "vera/checker/resolution.py", "vera/typed.py"])

_CLAUSES = "\n  requires(true)\n  ensures(true)\n  effects({row})\n"


def _fn(head: str, body: str, row: str = "pure") -> str:
    return f"{head}{_CLAUSES.format(row=row)}{{\n  {body}\n}}\n"


def _main(body: str, ret: str = "Int", row: str = "pure") -> str:
    return _fn(f"public fn main(@Unit -> @{ret})", body, row)


@dataclass(frozen=True)
class Component:
    """A type a cell puts in a type argument: as written, the declarations it
    needs, an expression of it, and the effect row that expression needs."""

    text: str
    value: str
    decls: str = ""
    row: str = "pure"

    @property
    def helper(self) -> str:
        return self.decls + _fn(
            f"private fn val(@Unit -> @{self.text})", self.value, self.row)


TYPES: dict[str, Component] = {
    "Int": Component("Int", "0 - 3"),
    "Nat": Component("Nat", "3"),
    "Bool": Component("Bool", "true"),
    "Float64": Component("Float64", "1.5"),
    "String": Component("String", '"a"'),
    "Byte": Component("Byte", "7"),
    "refinement": Component("{ @Int | @Int.0 > 0 }", "3"),
    "refined-alias": Component(
        "Pos", "3", "type Pos = { @Int | @Int.0 > 0 };\n"),
    "alias": Component("Name", '"a"', "type Name = String;\n"),
    "Unit": Component("Unit", "()"),
    "data": Component("Box", "Box(3)", "private data Box { Box(Int) }\n"),
    "enum": Component("Color", "Red", "private data Color { Red, Green }\n"),
    "refined-data": Component(
        "Held", "Box(3)", "private data Box { Box(Int) }\n"
        "type Held = { @Box | true };\n"),
    "Option": Component("Option<Int>", "Some(3)"),
    "Result": Component("Result<Int, String>", "Ok(3)"),
    "Tuple": Component("Tuple<Int, Int>", "Tuple(1, 2)"),
    "Array": Component("Array<Int>", "[1, 2]"),
    "Map": Component("Map<Int, Int>", "map_insert(map_new(), 1, 2)"),
    "Set": Component("Set<Int>", "set_add(set_new(), 1)"),
    "Decimal": Component("Decimal", "decimal_from_int(3)"),
    "Json": Component("Json", "JNumber(1.0)"),
    "function": Component(
        "Step", "fn(@Int -> @Int) effects(pure) { @Int.0 }",
        "type Step = fn(Int -> Int) effects(pure);\n"),
    "Future": Component("Future<Int>", "async(3)", row="<Async>"),
}

#: The types §9.4.3 lists, and the refinements and aliases of one.
KEYS = frozenset({"Int", "Nat", "Bool", "Float64", "String", "Byte",
                  "refinement", "refined-alias", "alias"})


@dataclass(frozen=True)
class Collection:
    """How a cell writes a collection keyed by a type, and grows and asks one."""

    name: str
    typ: str
    new: str
    add: str
    size: str
    has: str

    def of(self, key: str) -> str:
        return self.typ.format(k=key)

    def twice(self, value: str) -> str:
        """The size of a collection given *value* twice."""
        once = self.add.format(c=self.new, k=value)
        return self.size.format(c=self.add.format(c=once, k=value))


COLLECTIONS = {
    "map-key": Collection(
        "Map", "Map<{k}, Int>", "map_new()", "map_insert({c}, {k}, 1)",
        "map_size({c})", "map_contains({c}, {k})"),
    "set-element": Collection(
        "Set", "Set<{k}>", "set_new()", "set_add({c}, {k})",
        "set_size({c})", "set_contains({c}, {k})"),
}


@dataclass(frozen=True)
class Place:
    """One program: its declarations, its `main`'s body, and the value the
    run returns where the component is a key type."""

    decls: str
    body: str = "1"
    result: int = 1


def _unused(ty: str, extra: str = "") -> str:
    return extra + _fn(f"private fn unused(@{ty} -> @Int)", "1")


def _places(c: Component, col: Collection) -> dict[str, Place]:
    t, held = c.text, col.of(c.text)
    own = f"private data Own<K> {{ Own(K, {col.of('K')}) }}\n"
    keyed = _fn("private forall<K> fn keyed(@K -> @Int)", col.twice("@K.0"))
    return {
        "written": Place(_unused(held)),
        "returned": Place(_fn(f"private fn made(@Unit -> @{held})", col.new)),
        "let": Place("", f"let @{held} = {col.new};\n  1"),
        "alias-body": Place(f"type Held1 = {held};\n"),
        "alias-argument": Place(
            _unused(f"Of<{t}>", f"type Of<K> = {col.of('K')};\n")),
        "field": Place(f"private data Has {{ Has({held}) }}\n"),
        "data-argument": Place(
            _unused(f"Own<{t}>", own)),
        "nested": Place(_unused(f"Option<Array<{held}>>")),
        "map-value": Place(_unused(f"Map<Int, {held}>")),
        "function-type": Place(
            f"type Reads = fn({held} -> Int) effects(pure);\n"),
        "state-cell": Place(_fn(
            "private fn cell(@Unit -> @Unit)", "()", f"<State<{held}>>")),
        "inferred": Place("", col.twice("val(())")),
        "inferred-lookup": Place(
            "", f"if {col.has.format(c=col.new, k='val(())')} "
                "then { 0 } else { 1 }"),
        "inferred-data": Place(
            own, f"match Own(val(()), {col.new}) {{ Own(_, _) -> 1 }}"),
        "instance": Place(keyed, "keyed(val(()))"),
        "instance-nested": Place(
            keyed + _fn("private forall<A> fn outer(@A -> @Int)",
                        "keyed(@A.0)"),
            "outer(val(()))"),
        "instance-result": Place(
            _fn(f"private forall<K> fn empty(@K -> @{col.of('K')})", col.new)
            + _fn("private forall<K> fn sized(@K -> @Int)",
                  col.size.format(c="empty(@K.0)")),
            "sized(val(()))", 0),
        "instance-data": Place(
            own + _fn("private forall<K> fn owns(@K -> @Int)",
                      f"match Own(@K.0, {col.new}) {{ Own(_, _) -> 1 }}"),
            "owns(val(()))"),
    }


PLACES = tuple(_places(TYPES["Int"], COLLECTIONS["map-key"]))
#: The places whose program calls `val`, in `main`.
_CALLS_VALUE = frozenset(p for p in PLACES if p.startswith("in"))


def _key_program(component: str, place: str, collection: str) -> Place:
    c = TYPES[component]
    cell = _places(c, COLLECTIONS[collection])[place]
    helper = c.helper if place in _CALLS_VALUE else c.decls
    row = c.row if place in _CALLS_VALUE else "pure"
    return Place(helper + cell.decls + _main(cell.body, row=row), "",
                 cell.result)


def _codes(source: str) -> list[str]:
    return [d.error_code for d in pipeline.check(source).diagnostics
            if d.severity == "error"]


def _runs(source: str) -> pipeline.Ran:
    """The run of a program that checks with no error and compiles with no
    function dropped."""
    checked = pipeline.check(source)
    assert [d.description for d in checked.diagnostics
            if d.severity == "error"] == []
    compiled = pipeline.compile(source)
    assert [d.description for d in compiled.result.diagnostics] == []
    return pipeline.run(source)


@pytest.mark.parametrize("collection", list(COLLECTIONS))
@pytest.mark.parametrize("place", PLACES)
@pytest.mark.parametrize("component", list(TYPES))
def test_a_key_type_is_judged_wherever_it_is_chosen(
        component: str, place: str, collection: str) -> None:
    cell = _key_program(component, place, collection)
    if component in KEYS:
        assert _runs(cell.decls).value == cell.result
        return
    codes = _codes(cell.decls)
    if component == "Unit" and place.startswith("instance"):
        # The generic reads a value of its type parameter, which no `Unit`
        # instance may (§2.7): refused before the key is judged.
        assert codes == ["E206"]
        return
    assert codes == ["E135"], cell.decls


# ---------------------------------------------------------------------
# Abilities
# ---------------------------------------------------------------------

_ALL = frozenset(TYPES)
_PRIMITIVE = KEYS | {"Unit"}
_DERIVED = frozenset({"data", "enum", "refined-data", "Option", "Result"})
#: Each ability: the types it holds for (§9.8.1).
HOLDS: dict[str, frozenset[str]] = {
    "Eq": _PRIMITIVE | _DERIVED | {"Future"},
    "Ord": _PRIMITIVE - {"Bool", "Unit"},
    "Hash": _PRIMITIVE | _DERIVED | {"Tuple", "Array", "Future"},
    "Show": _PRIMITIVE | _DERIVED | {"Tuple", "Array", "Future", "Decimal"},
}
#: Each ability's operation over one value, as an `Int`, and the code that
#: refuses it where it is written.
_OPERATION = {
    "Eq": ("if {v} == {v} then { 1 } else { 0 }", "E243"),
    "Ord": ("match compare({v}, {v}) { Equal -> 1, _ -> 0 }", "E242"),
    "Hash": ("if hash({v}) == hash({v}) then { 1 } else { 0 }", "E244"),
    "Show": ("if show({v}) == show({v}) then { 1 } else { 0 }", "E244"),
}
_WAYS = ("direct", "in-option", "constrained", "unconstrained", "two-deep")


def _operation(ability: str, value: str) -> str:
    return _OPERATION[ability][0].replace("{v}", value)


def _ability_program(component: str, ability: str, way: str) -> str:
    c = TYPES[component]
    decls = c.helper
    bound = f" where {ability}<T>" if way == "constrained" else ""
    asks = _fn(f"private forall<T{bound}> fn asks(@T -> @Int)",
               _operation(ability, "@T.0"))
    if way == "direct":
        body = _operation(ability, "val(())")
    elif way == "in-option":
        body = _operation(ability, "wrapped(())")
        decls += _fn(f"private fn wrapped(@Unit -> @Option<{c.text}>)",
                     "Some(val(()))", c.row)
    elif way == "two-deep":
        decls += asks + _fn("private forall<U> fn outer(@U -> @Int)",
                            "asks(@U.0)")
        body = "outer(val(()))"
    else:
        decls += asks
        body = "asks(val(()))"
    return decls + _main(body, row=c.row)


@pytest.mark.parametrize("way", _WAYS)
@pytest.mark.parametrize("ability", list(HOLDS))
@pytest.mark.parametrize("component", list(TYPES))
def test_an_ability_is_judged_wherever_its_operation_is_reached(
        component: str, ability: str, way: str) -> None:
    source = _ability_program(component, ability, way)
    codes = _codes(source)
    generic = way in ("constrained", "unconstrained", "two-deep")
    if component == "Unit" and generic:
        assert "E206" in codes  # as in the key matrix
        return
    holds = component in HOLDS[ability] and not (
        ability == "Ord" and way == "in-option")
    if holds:
        assert _runs(source).value == 1
        return
    assert set(codes) == {"E613" if generic else _OPERATION[ability][1]}, (
        codes, source)


# ---------------------------------------------------------------------
# The number of type arguments
# ---------------------------------------------------------------------

_COUNT_DECLS = ("private data One<A> { One(A) }\n"
                "private data Two<A, B> { Two(A, B) }\n"
                "private data None0 { None0(Int) }\n"
                "type Listed<A> = Array<A>;\n")
#: Each type: the counts it takes, and the code of any other (§2.10).
COUNTS: dict[str, tuple[frozenset[int], str]] = {
    "Array": (frozenset({1}), "E133"),
    "Set": (frozenset({1}), "E133"),
    "Map": (frozenset({2}), "E133"),
    "Tuple": (frozenset({1, 2, 3}), "E133"),
    "Option": (frozenset({1}), "E133"),
    "Result": (frozenset({2}), "E133"),
    "Future": (frozenset({1}), "E133"),
    "One": (frozenset({1}), "E133"),
    "Two": (frozenset({2}), "E133"),
    "Listed": (frozenset({1}), "E133"),
    "None0": (frozenset({0}), "E135"),
    "Json": (frozenset({0}), "E135"),
    "Decimal": (frozenset({0}), "E134"),
    "Int": (frozenset({0}), "E133"),
}


def _count_places(ty: str) -> dict[str, str]:
    return {
        "parameter": _fn(f"private fn f(@{ty} -> @Int)", "1"),
        "return": _fn(f"private fn f(@Unit -> @{ty})", "f(())",
                      "<Diverge>"),
        "field": f"private data Has {{ Has({ty}) }}\n",
        "field-above": "",
        "alias-body": f"type Same = {ty};\n",
        "type-argument": _fn(f"private fn f(@Option<{ty}> -> @Int)", "1"),
        "function-type": f"type Reads = fn({ty} -> Int) effects(pure);\n",
    }


@pytest.mark.parametrize("place", list(_count_places("Int")))
@pytest.mark.parametrize("count", range(4))
@pytest.mark.parametrize("name", list(COUNTS))
def test_a_type_takes_the_number_of_arguments_it_declares(
        name: str, count: int, place: str) -> None:
    ty = name + (f"<{', '.join(['Int'] * count)}>" if count else "")
    if place == "field-above":
        # The field is above the declaration its type names.
        source = f"private data Has {{ Has({ty}) }}\n" + _COUNT_DECLS
    else:
        source = _COUNT_DECLS + _count_places(ty)[place]
    takes, code = COUNTS[name]
    assert _codes(source + _main("1")) == ([] if count in takes else [code])


def test_the_count_matrix_covers_every_built_in_parameterised_type() -> None:
    declared = {name for name, info in TypeEnv().data_types.items()
                if info.type_params}
    assert declared | {"Array", "Map", "Set", "Tuple"} == {
        name for name, (takes, _) in COUNTS.items()
        if takes != {0} and name not in ("One", "Two", "Listed")}


# ---------------------------------------------------------------------
# The reported programs, and the shapes the matrices do not cross
# ---------------------------------------------------------------------


def test_the_reported_options_are_refused() -> None:
    """#1732's program: a `Set` and a `Map` keyed by an `Option`, which ran
    and printed 22."""
    source = _main(
        "let @Set<Option<Int>> = set_add(set_add(set_new(), Some(1)), Some(1));\n"
        "  let @Map<Option<Int>, Int> = "
        "map_insert(map_insert(map_new(), Some(1), 1), Some(1), 2);\n"
        "  set_size(@Set<Option<Int>>.0) * 10 "
        "+ map_size(@Map<Option<Int>, Int>.0)")
    assert set(_codes(source)) == {"E135"}


def test_hash_of_a_decimal_is_refused_at_check() -> None:
    assert _codes(_main("hash(decimal_from_int(3))")) == ["E244"]


def test_a_type_parameter_takes_no_type_arguments() -> None:
    source = _fn("private forall<T> fn f(@T<Int> -> @Int)", "1") + _main("1")
    assert _codes(source) == ["E133"]


def test_show_reaches_a_decimal_inside_a_composite() -> None:
    """`Decimal` satisfies `Show`, so a composite that holds one does."""
    ran = _runs(_main("show(Tuple(Some(decimal_from_int(3)), "
                      "[decimal_from_int(4)]))", "String"))
    assert ran.value == "(Some(3), [4])"


def _suggests_show(element: str, decls: str = "") -> bool:
    """Whether the E135 of a set of *element* suggests its `show` text."""
    checked = pipeline.check(
        decls + _main(f"set_size(set_add(set_new(), {element}))"))
    (error,) = checked.errors
    assert error.error_code == "E135", error
    return "show(" in error.fix


def test_the_fix_suggests_show_only_where_its_text_identifies_the_value() -> None:
    """`show` writes a `String` inside a value unquoted, so `Pair("a, b",
    "c")` and `Pair("a", "b, c")` have one text; and equal values have two
    where a `Decimal` keeps its scale (`1` and `1.00`) or a `Float64` is
    `-0.0`.  A key made of such a text would merge different values or part
    equal ones."""
    pair = "private data Pair { Pair(String, String) }\n"
    shown = _main('if show(Pair("a, b", "c")) == show(Pair("a", "b, c")) '
                  "then { 1 } else { 0 }")
    assert _runs(pair + shown).value == 1
    assert not _suggests_show('Pair("a", "b")', pair)
    assert not _suggests_show('Some("a")')
    assert not _suggests_show("decimal_from_int(3)")
    assert not _suggests_show("[Some(0.5)]")
    assert _suggests_show("Some(1)")
    assert _suggests_show("Tuple(true, [1, 2])")
    assert _suggests_show("Flag(On, 2)", (
        "private data Switch { On, Off }\n"
        "private data Flag { Flag(Switch, Int) }\n"))


# ---------------------------------------------------------------------
# Where a judgment about a piped call is placed
# ---------------------------------------------------------------------

_ID = _fn("private forall<A> fn same(@A -> @A)", "@A.0")
_COUNT = _fn("private forall<T where Eq<T>> fn count(@Array<T>, @Int -> @Int)",
             "@Int.0")
_KEYED = _fn("private forall<K> fn fresh(@K -> @Map<K, Int>)", "map_new()")
_SIZE = _fn("private forall<K> fn sized(@Map<K, Int> -> @Int)", "1")
_CELL = _fn("private forall<T> fn cell(@T, @Int -> @Int)",
            "handle[State<T>](@T = @T.0) {\n"
            "    get(@Unit) -> { resume(@T.0) },\n"
            "    put(@T) -> { resume(()) }\n"
            "  } in {\n    1\n  }")
_STATE = _fn("private forall<T> fn sneak(@T, @Int -> @Int)",
             "handle[State<T>](@Nat = 3) {\n"
             "    put(@T) -> { resume(()) }\n"
             "  } in {\n    put(@T.0);\n    1\n  }")
_THROWS = _fn("private forall<T> fn throws(@T, @Int -> @Int)",
              "handle[Exn<T>] {\n    throw(@T) -> { 0 }\n"
              "  } in {\n    1\n  }")


def _grow(call: str) -> str:
    return ("private forall<T> fn grow(@T, @Nat -> @Int)\n"
            "  requires(true)\n  ensures(true)\n  decreases(@Nat.0)\n"
            "  effects(pure)\n{\n  if @Nat.0 == 0 then {\n    0\n  } else {\n"
            f"    {call}\n  }}\n}}\n")


#: Each report the typed program's judge makes at a call: its code, the
#: program with a NUL where the report is placed, piped and unpiped, each
#: over two lines, and the edit its fix ends with, where that is pinned.
_PLACED: dict[str, tuple[str, str, str, str | None]] = {
    "key": (
        "E135",
        _main("set_size(set_new()\n    |> \x00set_add(Some(1)))"),
        _main("set_size(\x00set_add(set_new(),\n    Some(1)))"),
        "with 'set_new()\n    |> set_add(show(Some(1)))'."),
    "value": (
        "E135",
        _main('map_size(map_new()\n    |> \x00map_insert("k", [1]))'),
        _main('map_size(\x00map_insert(map_new(),\n    "k", [1]))'),
        "with 'map_new()\n    |> map_insert(\"k\", Some([1]))'."),
    "key-of-an-instance": (
        "E135",
        _KEYED + _fn("private forall<K> fn holds(@K, @Int -> @Int)",
                     "map_size(fresh(@K.0))")
        + _main("Some(1)\n    |> \x00holds(2)"),
        _KEYED + _fn("private forall<K> fn holds(@K, @Int -> @Int)",
                     "map_size(fresh(@K.0))")
        + _main("\x00holds(Some(1),\n    2)"),
        None),
    "key-of-the-value": (  # About the call's value: at the pipe.
        "E135",
        _KEYED + _SIZE + _main("sized(\x00Some(1)\n    |> fresh())"),
        _KEYED + _SIZE + _main("sized(\x00fresh(\n    Some(1)))"),
        None),
    "ability": (
        "E613",
        _COUNT + _main("[to_string]\n    |> \x00count(2)").replace(
            "to_string", "fn(@Int -> @Int) effects(pure) { @Int.0 }"),
        _COUNT + _main("\x00count([to_string],\n    2)").replace(
            "to_string", "fn(@Int -> @Int) effects(pure) { @Int.0 }"),
        None),
    "cell": (
        "E607",
        _CELL + _main('"abc"\n    |> \x00cell(2)'),
        _CELL + _main('\x00cell("abc",\n    2)'),
        None),
    "state": (
        "E533",
        _STATE + _main("0.5\n    |> \x00sneak(2)"),
        _STATE + _main("\x00sneak(0.5,\n    2)"),
        None),
    "payload": (
        "E612",
        _THROWS + _main("()\n    |> \x00throws(2)"),
        _THROWS + _main("\x00throws((),\n    2)"),
        None),
    "growth": (
        "E139",
        _grow("Some(@T.0)\n      |> \x00grow(@Nat.0 - 1)") + _main("1"),
        _grow("\x00grow(Some(@T.0),\n      @Nat.0 - 1)") + _main("1"),
        "with '@T.0\n      |> grow(@Nat.0 - 1)'."),
}


def _reported_at_the_mark(code: str, marked: str) -> str:
    """The fix of *marked*'s one diagnostic, a *code* placed at its NUL and
    quoting that line."""
    source = marked.replace("\x00", "")
    before = marked[:marked.index("\x00")]
    line = before.count("\n") + 1
    column = len(before) - before.rfind("\n")
    (error,) = pipeline.check(source).errors
    assert (error.error_code, error.location.line, error.location.column,
            error.source_line) == (
        code, line, column, source.splitlines()[line - 1]), error
    return error.fix


@pytest.mark.parametrize("kind", list(_PLACED))
def test_a_judgment_about_a_call_is_placed_where_the_call_is_written(
        kind: str) -> None:
    code, piped, direct, edit = _PLACED[kind]
    fix = _reported_at_the_mark(code, piped)
    _reported_at_the_mark(code, direct)
    if edit is not None:
        assert fix.endswith(edit), fix


def test_a_chain_names_the_stage_at_fault_repro() -> None:
    """Three stages, the middle one at fault, and two at fault in one
    chain, each at its own."""
    _reported_at_the_mark("E135", _ID + _main(
        "set_new()\n    |> same()\n    |> \x00set_add(Some(1))\n"
        "    |> set_size()"))
    _reported_at_the_mark("E613", _ID + _COUNT + _main(
        "[fn(@Int -> @Int) effects(pure) { @Int.0 }]\n    |> same()\n"
        "    |> \x00count(2)\n    |> same()"))
    source = _main('map_new()\n    |> map_insert("a", [1])\n'
                   '    |> map_insert("b", [2])\n    |> map_size()')
    assert sorted((e.error_code, e.location.line, e.location.column)
                  for e in pipeline.check(source).errors) == [
        ("E135", 7, 8), ("E135", 8, 8)]
