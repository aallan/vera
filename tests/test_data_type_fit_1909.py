"""A data type at some arguments fits itself at others only where its
fields do (#1909, spec §2.8 rule 5).

`Box<S>` was judged against `Box<T>` by `S <: T` alone.  Where a field of
`Box` holds a function over its parameter, that says nothing of the
function: a `Box<Never>` holding a `fn(Int -> Never)` was used as a
`Box<Int>`, passed `vera check` and `vera verify`, and trapped at the
indirect call.  With a refinement the same gap proved a false contract.

The matrix is where the parameter stands in a field (:data:`HOLDERS`, each
position a type can take, to two data types deep) x the argument a value is
built at and the one it is used at (:data:`PAIRS`) x the flow between them
(:data:`FLOWS`).  :func:`verdict` says which cells the check refuses, from
three small tables and the position's kind.  An accepted cell is run, and
gives the value computed here or stops where an expression of type `Never`
stops, never at an indirect call and never at a contract.
"""
from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path

import pytest

from tests import pipeline
from tests.test_never_result_fit_1909 import NOTHING, codes, fn
from vera.environment import AdtInfo, ConstructorInfo, TypeEnv
from vera.types import (
    INT, NAT, NEVER, AdtType, FunctionType, PureEffectRow, TypeVar,
    is_subtype)

pytestmark = pytest.mark.matrix(decides=[
    "vera/types.py", "vera/environment.py", "vera/checker/core.py",
    "vera/checker/control.py", "vera/checker/calls.py",
    "vera/checker/expressions.py"])

STOP = "nothing(())[0]"

#: A type argument: how it is written, a value of it, and `{X}`, a value of
#: it, as an `Int`.
ARGUMENTS: dict[str, tuple[str, str, str]] = {
    "never": ("Never", STOP, "{X}"),
    "int": ("Int", "41", "{X}"),
    "nat": ("Nat", "44", "{X}"),
    "pos": ("Pos", "43", "{X}"),
    "string": ("String", '"four"', "string_length({X})"),
    "future_never": ("Future<Never>", f"async({STOP})", "await({X})"),
    "future_int": ("Future<Int>", "async(41)", "await({X})"),
}
AS_INT = {"int": 41, "nat": 44, "pos": 43, "string": 4, "future_int": 41}

#: Built at the first, used at the second.
PAIRS = [
    ("never", "int"), ("never", "string"), ("never", "never"),
    ("int", "never"), ("int", "int"), ("int", "pos"), ("int", "nat"),
    ("pos", "int"), ("nat", "int"), ("pos", "pos"), ("string", "int"),
    ("future_never", "future_int"), ("future_int", "future_never"),
    ("future_int", "future_int"),
]

NUMBERS = {"int", "nat", "pos"}
FORMAL = {("nat", "int"), ("pos", "int"), ("future_never", "future_int")}


def formally(a: str, b: str) -> bool:
    """`a <: b` by spec §2.8's rules alone."""
    return a == b or a == "never" or (a, b) in FORMAL


def as_a_value(a: str, b: str) -> bool:
    """The same with the narrowing of a value, which is checked there."""
    return formally(a, b) or {a, b} <= NUMBERS


def returns_nothing(a: str) -> bool:
    return a in ("never", "future_never")


@dataclass(frozen=True)
class Holder:
    """`data H<T>` with its parameter in one position.  *kind* is what that
    position asks of a pair; `{V}` is a value of the argument, `{A}` its
    type; *read* takes the arms of a `match` to an `Int`, `{U:e}` being the
    expression *e*, of the argument's type, as one."""

    kind: str
    data: str
    built: str
    read: str
    #: What an accepted cell gives where it is not the argument's value.
    gives: int | None = None
    #: Where the argument is `Never`, and the value can hold none.
    built_empty: str | None = None


_CALLED = "fn(@Int -> @{A}) effects(pure) { {V} }"
_TAKES = "fn(@{A} -> @Int) effects(pure) { 47 }"
_BOX = "private data I<T> { I(fn(Int -> T) effects(pure)) }\n"
_SINK = "private data I<T> { I(fn(T -> Int) effects(pure)) }\n"
_APPLY = "{U:apply_fn(@RB.0, 3)}"
_HAND = "apply_fn(@PB.0, {V})"

HOLDERS: dict[str, Holder] = {
    "bare": Holder("value", "private data H<T> { H(T) }",
                   "H({V})", "H(@{A}) -> {U:@{A}.0}"),
    "array": Holder("value", "private data H<T> { H(Array<T>) }",
                    "H([{V}])",
                    "H(@Array<{A}>) -> if array_length(@Array<{A}>.0) > 0 "
                    "then { {U:@Array<{A}>.0[0]} } else { 5 }",
                    built_empty="H([])"),
    "option": Holder("value", "private data H<T> { H(Option<T>) }",
                     "H(Some({V}))",
                     "H(Some(@{A})) -> {U:@{A}.0}, H(None) -> 5",
                     built_empty="H(None)"),
    "no_field": Holder("value", "private data H<T> { H(Int) }", "H(48)",
                       "H(@Int) -> @Int.0", gives=48),
    "result": Holder("result",
                     "private data H<T> { H(fn(Int -> T) effects(pure)) }",
                     f"H({_CALLED})", f"H(@RB) -> {_APPLY}"),
    "parameter": Holder("parameter",
                        "private data H<T> { H(fn(T -> Int) effects(pure)) }",
                        f"H({_TAKES})", f"H(@PB) -> {_HAND}", gives=47),
    "parameter_and_result": Holder(
        "both", "private data H<T> { H(fn(T -> T) effects(pure)) }",
        "H(fn(@{A} -> @{A}) effects(pure) { @{A}.0 })",
        "H(@TB) -> {U:apply_fn(@TB.0, {V})}"),
    "result_in_an_array": Holder(
        "formal", "private data H<T> { H(fn(Int -> Array<T>) effects(pure)) }",
        "H(fn(@Int -> @Array<{A}>) effects(pure) { [{V}] })",
        "H(@AB) -> { let @Array<{A}> = apply_fn(@AB.0, 3); "
        "if array_length(@Array<{A}>.0) > 0 "
        "then { {U:@Array<{A}>.0[0]} } else { 5 } }",
        built_empty="H(fn(@Int -> @Array<{A}>) effects(pure) { [] })"),
    "beside_a_value": Holder(
        "result", "private data H<T> { H(Bool, fn(Int -> T) effects(pure)) }",
        f"H(true, {_CALLED})", f"H(_, @RB) -> {_APPLY}"),
    "second_constructor": Holder(
        "result", "private data H<T> { Z, H(fn(Int -> T) effects(pure)) }",
        f"H({_CALLED})", f"H(@RB) -> {_APPLY}, Z -> 5"),
    "nested": Holder("result", _BOX + "private data H<T> { H(I<T>) }",
                     f"H(I({_CALLED}))", f"H(I(@RB)) -> {_APPLY}"),
    "nested_parameter": Holder(
        "parameter", _SINK + "private data H<T> { H(I<T>) }",
        f"H(I({_TAKES}))", f"H(I(@PB)) -> {_HAND}", gives=47),
    "two_deep": Holder(
        "result", _BOX + "private data H<T> { H(Option<Array<I<T>>>) }",
        f"H(Some([I({_CALLED})]))",
        "H(Some(@Array<I<{A}>>)) -> match @Array<I<{A}>>.0[0] { I(@RB) -> "
        + _APPLY + " }, H(None) -> 5"),
    "result_of_a_data_type": Holder(
        "result", _BOX + "private data H<T> { H(fn(Int -> I<T>) "
        "effects(pure)) }",
        f"H(fn(@Int -> @I<{{A}}>) effects(pure) {{ I({_CALLED}) }})",
        f"H(@IB) -> match apply_fn(@IB.0, 3) {{ I(@RB) -> {_APPLY} }}"),
    "recursive": Holder(
        "result", "private data H<T> { Z, H(H<T>, fn(Int -> T) "
        "effects(pure)) }",
        f"H(Z, {_CALLED})", f"H(_, @RB) -> {_APPLY}, Z -> 5"),
    "mutually_recursive": Holder(
        "result", "private data I<T> { I(Option<H<T>>, fn(Int -> T) "
        "effects(pure)) }\nprivate data H<T> { H(I<T>) }",
        f"H(I(None, {_CALLED}))", f"H(I(_, @RB)) -> {_APPLY}"),
}


@dataclass(frozen=True)
class Flow:
    """`{HA}` built as `{MK}` and used at `{HB}`; `{READ:e}` applies what
    *e*, a value of `{HB}`, holds, and `{OTHER}` is a value built there."""

    body: str
    declarations: str = ""
    #: The value meets another of `{HB}`: a pair that fits may be refused
    #: still, where the two have no one type.
    joins: bool = False


_HELD = "let @{HA} = {MK};\n  "
FLOWS: dict[str, Flow] = {
    "built": Flow("let @{HB} = {MK};\n  {READ:@{HB}.0}"),
    "let": Flow(_HELD + "let @{HB} = @{HA}.0;\n  {READ:@{HB}.0}"),
    "argument": Flow(_HELD + "use(@{HA}.0)",
                     fn("fn use(@{HB} -> @Int)", "{READ:@{HB}.0}")),
    "return": Flow(_HELD + "{READ:as_b(@{HA}.0)}",
                   fn("fn as_b(@{HA} -> @{HB})", "@{HA}.0")),
    "closure_parameter": Flow(
        _HELD + "let @Takes = fn(@{HB} -> @Int) effects(pure) { "
        "{READ:@{HB}.0} };\n  apply_fn(@Takes.0, @{HA}.0)",
        "type Takes = fn({HB} -> Int) effects(pure);\n\n"),
    "closure_result": Flow(
        _HELD + "let @Gives = fn(@Unit -> @{HB}) effects(pure) { @{HA}.0 };\n"
        "  {READ:apply_fn(@Gives.0, ())}",
        "type Gives = fn(Unit -> {HB}) effects(pure);\n\n"),
    "constructor": Flow(
        _HELD + "let @Option<{HB}> = Some(@{HA}.0);\n"
        "  match @Option<{HB}>.0 { Some(@{HB}) -> {READ:@{HB}.0}, "
        "None -> 6 }"),
    "state": Flow(
        _HELD + "handle[State<{HB}>](@{HB} = @{HA}.0) {\n"
        "    get(@Unit) -> { resume(@{HB}.0) },\n"
        "    put(@{HB}) -> { resume(()) }\n  } in {\n"
        "    {READ:get(())}\n  }"),
    "branch": Flow(
        _HELD + "let @{HB} = if true then { @{HA}.0 } else { {OTHER} };\n"
        "  {READ:@{HB}.0}", joins=True),
    "arm": Flow(
        _HELD + "let @{HB} = match Some(1) { None -> {OTHER}, "
        "Some(_) -> @{HA}.0 };\n  {READ:@{HB}.0}", joins=True),
    "element": Flow(
        _HELD + "let @{HB} = [@{HA}.0, {OTHER}][0];\n  {READ:@{HB}.0}",
        joins=True),
    "generic": Flow(
        _HELD + "{READ:first(@{HA}.0, {OTHER})}",
        fn("forall<X> fn first(@X, @X -> @X)", "@X.1"), joins=True),
}


def _filled(text: str, name: str, inside) -> str:
    """*text* with each `{name:e}` given as ``inside(e)``."""
    mark = "{" + name + ":"
    while mark in text:
        start = text.index(mark)
        depth, end = 1, start + len(mark)
        while depth:
            depth += {"{": 1, "}": -1}.get(text[end], 0)
            end += 1
        text = text[:start] + inside(text[start + len(mark):end - 1]) + (
            text[end:])
    return text


def built(holder: Holder, argument: str) -> str:
    written, value, _ = ARGUMENTS[argument]
    text = (holder.built_empty if argument == "never" and holder.built_empty
            else holder.built)
    return text.replace("{V}", value).replace("{A}", written)


def program(name: str, a: str, b: str, flow: str) -> str:
    holder, where = HOLDERS[name], FLOWS[flow]
    written, value, as_int = ARGUMENTS[b]
    arms = _filled(holder.read.replace("{A}", written), "U",
                   lambda e: as_int.replace("{X}", e)).replace("{V}", value)

    def finish(text: str) -> str:
        text = _filled(text.replace("{HB}", f"H<{written}>"), "READ",
                       lambda e: f"match {e} {{ {arms} }}")
        for hole, given in {
                "{HA}": f"H<{ARGUMENTS[a][0]}>", "{MK}": built(holder, a),
                "{OTHER}": built(holder, b)}.items():
            text = text.replace(hole, given)
        return text

    text = ("type Pos = { @Int | @Int.0 > 0 };\n"
            f"type RB = fn(Int -> {written}) effects(pure);\n"
            f"type PB = fn({written} -> Int) effects(pure);\n"
            f"type TB = fn({written} -> {written}) effects(pure);\n"
            f"type AB = fn(Int -> Array<{written}>) effects(pure);\n"
            + (f"type IB = fn(Int -> I<{written}>) effects(pure);\n"
               if name == "result_of_a_data_type" else "")
            + holder.data + "\n\n" + finish(where.declarations)
            + fn("fn main(@Unit -> @Int)", finish(where.body), vis="public"))
    if "Future" in text:
        text = text.replace("effects(pure)", "effects(<Async>)")
    return text + NOTHING


def verdict(kind: str, a: str, b: str) -> str:
    """`fits`, or the code of the rule that refuses the pair: `E193`,
    `E190`, or `other` for a pair no rule of a function type's decides."""
    if not as_a_value(a, b):
        return "other"
    if kind == "value":
        return "fits"
    if kind == "parameter":
        return "fits" if formally(b, a) else (
            "E190" if {a, b} <= NUMBERS else "other")
    if kind == "both":
        return "fits" if a == b else (
            "E190" if {a, b} <= NUMBERS else "other")
    if kind == "result" and returns_nothing(a) and not returns_nothing(b):
        return "E193"
    return "fits" if formally(a, b) else "E190"


CELLS = [pytest.param(name, a, b, flow, id=f"{name}-{a}-at-{b}-{flow}")
         for name in HOLDERS for a, b in PAIRS for flow in FLOWS]


@pytest.mark.parametrize(("name", "a", "b", "flow"), CELLS)
def test_every_position(name: str, a: str, b: str, flow: str) -> None:
    holder = HOLDERS[name]
    source = program(name, a, b, flow)
    wanted = verdict(holder.kind, a, b)
    if name == "no_field" and flow in ("built", "generic"):
        # No field holds the argument's type, and nothing else states it: the
        # value is built at any, and the generic's variable is the held one's.
        wanted = "fits"
    elif flow == "built" and wanted != "fits":
        # A closure written where `H<B>` is expected: the constructor's own
        # argument may be what is refused, in the words it has for that.
        wanted = "other"
    found = codes(source)
    if wanted != "fits":
        assert found, source
        if wanted != "other" and not FLOWS[flow].joins:
            assert found == [wanted], (found, source)
        return
    if found and FLOWS[flow].joins and a != b:
        return
    assert found == [], (found, source)
    ran = pipeline.run(source)
    if ran.trap is not None:
        assert "never" in f"{a} {b}", (ran.trap, source)
        assert ran.trap.kind == "index_out_of_bounds", (ran.trap, source)
        return
    gives = holder.gives or (
        5 if a == "never" and holder.built_empty else AS_INT.get(a))
    assert ran.value == gives, source


def test_the_matrix_holds_both_answers() -> None:
    """Each kind of position is met by a pair it takes and by one it
    refuses, each code included."""
    seen = {(HOLDERS[n].kind, verdict(HOLDERS[n].kind, a, b))
            for n in HOLDERS for a, b in PAIRS}
    assert seen == {
        ("value", "fits"), ("value", "other"), ("formal", "fits"),
        ("formal", "E190"), ("formal", "other"), ("parameter", "fits"),
        ("parameter", "E190"), ("parameter", "other"), ("both", "fits"),
        ("both", "E190"), ("both", "other"), ("result", "fits"),
        ("result", "E193"), ("result", "E190"), ("result", "other")}


# --- The reported instances -------------------------------------------------

#: The reported program: it verified, and trapped at the indirect call.
BOX = """\
type F = fn(Int -> Int) effects(<IO>);

private data Box<T> { Box(fn(Int -> T) effects(<IO>)) }

""" + fn("fn main(@Unit -> @Int)",
         "let @Box<Int> = Box(fn(@Int -> @Never) effects(<IO>) { "
         "IO.exit(@Int.0) });\n"
         "  match @Box<Int>.0 { Box(@F) -> apply_fn(@F.0, 3) }",
         "<IO>", vis="public")


def test_repro_a_box_of_a_function_that_never_returns() -> None:
    (refused,) = pipeline.check(BOX).errors
    assert refused.error_code == "E193"
    assert "Declare the closure's result as `@Int`" in refused.fix
    fixed = BOX.replace("@Int -> @Never", "@Int -> @Int")
    assert pipeline.verify(fixed, reconcile=True).ok
    assert pipeline.run(fixed).exit_code == 3


def test_repro_a_function_that_takes_a_never() -> None:
    source = BOX.replace("fn(Int -> T)", "fn(T -> Int)").replace(
        "@Int -> @Never", "@Never -> @Int").replace("@Int.0) }", "5) }")
    assert codes(source) != [], source


#: `wide` hands the function a negative `Int`; it takes a `Pos`, and `need`
#: proves its postcondition from that.
SINK = """\
type Pos = { @Int | @Int.0 > 0 };
type F = fn(Int -> Int) effects(pure);

private data Sink<T> { Sink(fn(T -> Int) effects(pure)) }

""" + fn("fn need(@Pos -> @Int)", "@Pos.0").replace(
    "ensures(true)", "ensures(@Int.result > 0)") + fn(
    "fn wide(@Sink<Int> -> @Int)",
    "match @Sink<Int>.0 { Sink(@F) -> apply_fn(@F.0, 0 - 5) }") + fn(
    "fn main(@Unit -> @Int)",
    "let @Sink<Pos> = Sink(fn(@Pos -> @Int) effects(pure) { need(@Pos.0) "
    "});\n  wide(@Sink<Pos>.0)", vis="public")


def test_repro_a_sink_of_a_refinement_broke_a_proved_contract() -> None:
    """Every obligation was discharged at Tier 1, and the run then broke
    `need`'s contract."""
    (refused,) = pipeline.check(SINK).errors
    assert refused.error_code == "E190"


def test_repro_a_box_at_a_refinement_proved_a_false_result() -> None:
    source = """\
type Pos = { @Int | @Int.0 > 0 };
type F = fn(Int -> Pos) effects(pure);

private data Box<T> { Box(fn(Int -> T) effects(pure)) }

""" + fn("fn get1(@Box<Pos> -> @Int)",
         "match @Box<Pos>.0 { Box(@F) -> apply_fn(@F.0, 0 - 5) }").replace(
        "ensures(true)", "ensures(@Int.result > 0)") + fn(
        "fn main(@Unit -> @Int)",
        "let @Box<Int> = Box(fn(@Int -> @Int) effects(pure) { @Int.0 });\n"
        "  get1(@Box<Int>.0)", vis="public")
    (refused,) = pipeline.check(source).errors
    assert refused.error_code == "E190"


def test_two_refinements_of_one_base_are_two_arguments() -> None:
    """`types_equal` compares a refined type by its base, so the pair was
    taken for one type before any field was asked."""
    source = SINK.replace("type F", "type Big = { @Int | @Int.0 > 9 };\n"
                          "type F").replace("Sink<Int>", "Sink<Pos>").replace(
        "fn(Int -> Int)", "fn(Pos -> Int)").replace("0 - 5", "5").replace(
        "let @Sink<Pos>", "let @Sink<Big>").replace(
        "wide(@Sink<Pos>.0)", "wide(@Sink<Big>.0)").replace(
        "fn(@Pos -> @Int) effects(pure) { need(@Pos.0) }",
        "fn(@Big -> @Int) effects(pure) { 1 }")
    assert codes(source) == ["E190"], source


def test_a_field_of_an_imported_type_is_asked(tmp_path: Path) -> None:
    """The importing module cannot name `Inner`, which `Box` holds."""
    entry = pipeline.write_tree(tmp_path, {
        "lib.vera":
            "private data Inner<T> { Inner(fn(Int -> T) effects(<IO>)) }\n\n"
            "public data Box<T> { Box(Inner<T>) }\n\n"
            + fn("fn leaves(@Unit -> @Box<Never>)",
                 "Box(Inner(fn(@Int -> @Never) effects(<IO>) { "
                 "IO.exit(@Int.0) }))", "<IO>", vis="public")
            + fn("fn use(@Box<Int> -> @Int)", "5", vis="public"),
        "main.vera": "import lib(Box, leaves, use);\n\n" + fn(
            "fn main(@Unit -> @Int)", "use(leaves(()))", "<IO>", vis="public")})
    assert [d.error_code for d in pipeline.check(entry).errors] == ["E193"]


@pytest.mark.parametrize(("first", "gives"), [("true", 41), ("false", 4)])
def test_a_join_takes_each_argument_from_the_side_that_has_one(
    first: str, gives: int,
) -> None:
    """Neither side's type holds the other, and `Result<Int, String>` holds
    both: `Never` gives way at each argument by itself."""
    source = fn("fn main(@Unit -> @Int)", f"""\
let @Result<Int, Never> = Ok(41);
  let @Result<Never, String> = Err("four");
  match if {first} then {{ @Result<Int, Never>.0 }} else {{ @Result<Never, String>.0 }} {{
    Ok(@Int) -> @Int.0,
    Err(@String) -> string_length(@String.0)
  }}""", vis="public")
    ran = pipeline.run(source)
    assert ran.ok and ran.value == gives, source


def test_a_join_of_two_functions_takes_what_both_accept() -> None:
    """At a parameter it is the other way round: a function of either type
    accepts only a `Result<Never, Never>`."""
    source = """\
type F = fn(Result<Int, Never> -> Int) effects(pure);
type G = fn(Result<Never, String> -> Int) effects(pure);
type Both = fn(Result<Never, Never> -> Int) effects(pure);
type Either = fn(Result<Int, String> -> Int) effects(pure);

""" + fn("fn main(@F, @G -> @Int)",
         "let @Both = if true then { @F.0 } else { @G.0 };\n  1",
         vis="public")
    assert codes(source) == [], source
    assert codes(source.replace("let @Both", "let @Either")) != []


def test_a_parameter_no_field_holds_is_still_compared() -> None:
    source = "private data Tag<T> { Tag(Int) }\n\n" + fn(
        "fn f(@Tag<Int> -> @Int)", "1") + fn(
        "fn main(@Tag<String> -> @Int)", "f(@Tag<String>.0)", vis="public")
    assert codes(source) == ["E202"]


def test_a_recursion_that_is_not_regular_is_its_own_error() -> None:
    """Its fields have no finite set of instances, so none is asked."""
    source = ("private data Nest<T> { Z, N(fn(Int -> T) effects(pure), "
              "Nest<Option<T>>) }\n\n") + fn(
        "fn f(@Nest<Nat> -> @Nest<Int>)", "@Nest<Nat>.0") + fn(
        "fn main(@Unit -> @Int)", "1", vis="public")
    assert codes(source) == ["E129"]


def test_a_chain_of_declarations_is_one_walk() -> None:
    """Each declaration holds the next twice, so a walk that forgot what it
    had asked would take 2^3000 steps; one that called itself would run out
    of stack."""
    env = TypeEnv()
    t = TypeVar("T")
    count = 3000
    for i in range(count):
        last = i == count - 1
        held = (FunctionType((INT,), t, PureEffectRow()) if last
                else AdtType(f"D{i + 1}", (t,)))
        env.data_types[f"D{i}"] = AdtInfo(
            f"D{i}", ("T",),
            {f"C{i}": ConstructorInfo(f"C{i}", f"D{i}", ("T",), (held, held))})

    def fits(a: AdtType, b: AdtType) -> bool:
        return is_subtype(a, b, env.fields_at)

    top = AdtType("D0", (INT,))
    assert fits(AdtType("D0", (NAT,)), top)
    assert not fits(AdtType("D0", (NEVER,)), top)
    assert fits(AdtType("D0", (NEVER,)), AdtType("D0", (NEVER,)))
