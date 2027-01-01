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
    "big": ("Big", "46", "{X}"),
    "string": ("String", '"four"', "string_length({X})"),
    "future_never": ("Future<Never>", f"async({STOP})", "await({X})"),
    "future_int": ("Future<Int>", "async(41)", "await({X})"),
}
AS_INT = {"int": 41, "nat": 44, "pos": 43, "big": 46, "string": 4, "future_int": 41}

#: Built at the first, used at the second.
PAIRS = [
    ("never", "int"), ("never", "string"), ("never", "never"),
    ("int", "never"), ("int", "int"), ("int", "pos"), ("int", "nat"),
    ("pos", "int"), ("nat", "int"), ("pos", "pos"), ("string", "int"),
    ("pos", "big"), ("big", "pos"),
    ("future_never", "future_int"), ("future_int", "future_never"),
    ("future_int", "future_int"),
]

NUMBERS = {"int", "nat", "pos", "big"}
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
    "refined_parameter": Holder(
        "parameter", "private data H<T> { H({ @fn(T -> Int) effects(pure) "
        "| true }) }", f"H({_TAKES})",
        "H(@QB) -> apply_fn(@QB.0, {V})", gives=47),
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
    "parameter_in_an_option": Holder(
        "parameter",
        "private data H<T> { H(Option<fn(T -> Int) effects(pure)>) }",
        f"H(Some({_TAKES}))", f"H(Some(@PB)) -> {_HAND}, H(None) -> 5",
        gives=47),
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
    "handed_to_a_parameter": Holder(
        "formal", _SINK + "private data H<T> { H(fn(I<T> -> Int) "
        "effects(pure)) }",
        "H(fn(@I<{A}> -> @Int) effects(pure) { match @I<{A}>.0 { "
        "I(@{PA}) -> apply_fn(@{PA}.0, {V}) } })",
        f"H(@FB) -> apply_fn(@FB.0, I({_TAKES}))", gives=47),
    "value_and_parameter": Holder(
        "taken", "private data H<T> { H(T, fn(T -> Int) effects(pure)) }",
        f"H({{V}}, {_TAKES})", f"H(_, @PB) -> {_HAND}", gives=47),
    "recursive": Holder(
        "result", "private data H<T> { Z, H(H<T>, fn(Int -> T) "
        "effects(pure)) }",
        f"H(Z, {_CALLED})", f"H(_, @RB) -> {_APPLY}, Z -> 5"),
    "recursive_parameter": Holder(
        "parameter", "private data H<T> { Z, H(H<T>, fn(T -> Int) "
        "effects(pure)) }",
        f"H(Z, {_TAKES})", f"H(_, @PB) -> {_HAND}, Z -> 5", gives=47),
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
    return text.replace("{PA}", takes(argument)).replace(
        "{V}", value).replace("{A}", written)


def takes(argument: str) -> str:
    """The name of the function type that takes *argument*."""
    return "P" + argument.title().replace("_", "")


def read(name: str, b: str, value_read: str) -> str:
    """What *value_read*, of type `H<b>`, holds, applied."""
    written, value, as_int = ARGUMENTS[b]
    arms = _filled(HOLDERS[name].read.replace("{A}", written), "U",
                   lambda e: as_int.replace("{X}", e)).replace("{V}", value)
    return f"match {value_read} {{ {arms} }}"


def declared(name: str, b: str, *made: str) -> str:
    """The holder, the function types *read* names at *b*, and those a value
    built at each of *made* names."""
    written = ARGUMENTS[b][0]
    return ("type Pos = { @Int | @Int.0 > 0 };\n"
            "type Big = { @Int | @Int.0 > 9 };\n"
            f"type RB = fn(Int -> {written}) effects(pure);\n"
            f"type PB = fn({written} -> Int) effects(pure);\n"
            "type QB = { @PB | true };\n"
            f"type TB = fn({written} -> {written}) effects(pure);\n"
            f"type AB = fn(Int -> Array<{written}>) effects(pure);\n"
            + (f"type IB = fn(Int -> I<{written}>) effects(pure);\n"
               if name == "result_of_a_data_type" else "")
            + ("".join(f"type {takes(m)} = fn({ARGUMENTS[m][0]} -> Int) "
                       "effects(pure);\n" for m in dict.fromkeys(made))
               + f"type FB = fn(I<{written}> -> Int) effects(pure);\n"
               if name == "handed_to_a_parameter" else "")
            + HOLDERS[name].data + "\n\n")


def finished(text: str) -> str:
    """*text* with the effect a `Future` needs and `nothing`."""
    if "Future" in text:
        text = text.replace("effects(pure)", "effects(<Async>)")
    return text + NOTHING


def program(name: str, a: str, b: str, flow: str) -> str:
    holder, where = HOLDERS[name], FLOWS[flow]
    written = ARGUMENTS[b][0]

    def finish(text: str) -> str:
        text = _filled(text.replace("{HB}", f"H<{written}>"), "READ",
                       lambda e: read(name, b, e))
        for hole, given in {
                "{HA}": f"H<{ARGUMENTS[a][0]}>", "{MK}": built(holder, a),
                "{OTHER}": built(holder, b)}.items():
            text = text.replace(hole, given)
        return text

    return finished(
        declared(name, b, a, b) + finish(where.declarations)
        + fn("fn main(@Unit -> @Int)", finish(where.body), vis="public"))


def verdict(kind: str, a: str, b: str) -> str:
    """`fits`, or the code of the rule that refuses the pair: `E193`,
    `E190`, or `other` for a pair no rule of a function type's decides."""
    fits = {"value": as_a_value(a, b),
            "result": formally(a, b) and not (
                returns_nothing(a) and not returns_nothing(b)),
            "formal": formally(a, b),
            "parameter": formally(b, a),
            "taken": as_a_value(a, b) and formally(b, a),
            "both": a == b}[kind]
    if fits:
        return "fits"
    if kind == "result" and formally(a, b):
        return "E193"
    return "E190" if kind != "value" and {a, b} <= NUMBERS else "other"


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
    elif (name, a, b, flow) == ("recursive_parameter", "int", "pos", "built"):
        # The closure makes the call an `H<Int>`, and its `Z` was read at the
        # `H<Pos>` asked for (#1952): the pair fits, and this call does not.
        wanted = "E190"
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
        ("result", "E193"), ("result", "E190"), ("result", "other"),
        ("taken", "fits"), ("taken", "E190"), ("taken", "other")}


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
        return is_subtype(a, b, env.parts_at)

    top = AdtType("D0", (INT,))
    assert fits(AdtType("D0", (NAT,)), top)
    assert not fits(AdtType("D0", (NEVER,)), top)
    assert fits(AdtType("D0", (NEVER,)), AdtType("D0", (NEVER,)))


def test_repro_a_pair_met_as_a_value_is_asked_as_a_function_too() -> None:
    """`I<Int>` at `I<Nat>` is met first as a value, whose narrowing is
    checked, and then in a function's result, where none is: -5 came back
    through a `Nat` when the second was taken as asked."""
    source = """\
type FI = fn(Int -> I<Nat>) effects(pure);

private data I<T> { I(T) }

private data H<T> { H(FIELDS) }

""" + fn("fn use(@H<Nat> -> @Int)",
         "match @H<Nat>.0 { H(READ) -> match apply_fn(@FI.0, 1) { "
         "I(@Nat) -> @Nat.0 } }") + fn(
         "fn main(@Unit -> @Int)", "let @H<Int> = H(MADE);\n"
         "  use(@H<Int>.0)", vis="public")
    parts = [("fn(Int -> I<T>) effects(pure)", "@FI",
              "fn(@Int -> @I<Int>) effects(pure) { I(0 - 5) }"),
             ("I<T>", "_", "I(3)")]
    for ordered in (parts, parts[::-1]):
        text = source
        for hole, given in zip(("FIELDS", "READ", "MADE"), zip(*ordered)):
            text = text.replace(hole, ", ".join(given))
        assert codes(text) == ["E190"], text


def test_repro_one_type_is_asked_at_each_type_it_meets() -> None:
    """`J<Nat>` fits `J<Int>` and not `J<Pos>`: the second was taken as
    asked, and a proved postcondition did not hold."""
    source = """\
type Pos = { @Int | @Int.0 > 0 };

private data J<T> { J(fn(Int -> T) effects(pure)) }

private data H<A, B> { H(J<A>, J<B>) }

""" + fn("fn use(@H<FIRST, SECOND> -> @Int)", "1") + fn(
        "fn main(@H<Nat, Nat> -> @Int)", "use(@H<Nat, Nat>.0)",
        vis="public")
    for first, second in (("Pos", "Int"), ("Int", "Pos")):
        assert codes(source.replace("FIRST", first).replace(
            "SECOND", second)) == ["E190"]
    assert codes(source.replace("FIRST", "Int").replace(
        "SECOND", "Int")) == []


def test_the_first_field_that_does_not_fit_is_the_one_named() -> None:
    source = """\
type Pos = { @Int | @Int.0 > 0 };

private data D<A, B> { D(fn(A -> Int) effects(pure), fn(B -> Int) effects(pure)) }

""" + fn("fn use(@D<Int, Int> -> @Int)", "1") + fn(
        "fn main(@D<Nat, Pos> -> @Int)", "use(@D<Nat, Pos>.0)", vis="public")
    (refused,) = pipeline.check(source).errors
    assert refused.description.startswith(
        "A function value of type fn(Nat -> Int) effects(pure), inside")


@pytest.mark.parametrize("field", [
    "R(R<T>), Z", "R(Tag<T>)", "R(Option<R<T>>), Z", "R(Int)"])
def test_a_parameter_only_passed_along_is_compared(field: str) -> None:
    """A field that is the type itself, or a type that holds the parameter
    nowhere, tells no two instances apart."""
    source = ("private data Tag<T> { Tag(Int) }\n\n"
              f"private data R<T> {{ {field} }}\n\n") + fn(
        "fn f(@R<Int> -> @Int)", "1") + fn(
        "fn main(@R<String> -> @Int)", "f(@R<String>.0)", vis="public")
    assert codes(source) == ["E202"]


def _applied(source: str, old: str, new: str, holder: str, at: str) -> None:
    """*source* is refused, its fix says to write *at* for *holder*, and
    the closure rewritten *old* to *new* with that clears it."""
    (refused,) = pipeline.check(source).errors
    assert (f"Where the program writes a type for the value that holds it, "
            f"`{holder}` here, or for an arm or an element that value comes "
            f"from, write `{at}`.") in refused.fix, refused.fix
    assert codes(source.replace(old, new)) != []
    fixed = source.replace(old, new).replace(
        holder.replace("{ @Int | @Int.0 > 0 }", "Pos"), at)
    assert codes(fixed) == [], fixed


def test_repro_a_fix_names_the_type_that_holds_the_function() -> None:
    """Each fix rewrote the closure alone, and the type written for the
    value that holds it was refused in its turn."""
    _applied(SINK, "fn(@Pos -> @Int) effects(pure) { need(@Pos.0) }",
             "fn(@Int -> @Int) effects(pure) { let @Pos = 3; need(@Pos.0) }",
             "Sink<{ @Int | @Int.0 > 0 }>", "Sink<Int>")
    held = BOX.replace("let @Box<Int>", "let @Box<Never>").replace(
        "match @Box<Int>.0 { Box(@F) -> apply_fn(@F.0, 3) }",
        "use(@Box<Never>.0)") + fn(
        "fn use(@Box<Int> -> @Int)",
        "match @Box<Int>.0 { Box(@F) -> apply_fn(@F.0, 3) }", "<IO>")
    _applied(held, "@Int -> @Never", "@Int -> @Int", "Box<Never>", "Box<Int>")


CELL = """\
private data Cell<T> { Cell(fn(Unit -> Unit) effects(<State<T>>)) }

""" + fn("fn use(@Cell<AT> -> @Int)", "1") + fn(
    "fn main(@Cell<OF> -> @Int)", "use(@Cell<OF>.0)", vis="public")


@pytest.mark.parametrize(("of", "at", "refused"), [
    ("Int", "Int", []), ("String", "Int", ["E202"]),
    ("Nat", "Int", ["E202"]), ("Int", "Nat", ["E202"]),
    ("Never", "Int", ["E202"]),
    # A name nothing declares is reported once for each time it is written.
    ("Nope", "Int", ["E136", "E136"]),
    ("Option<Nope>", "Option<Int>", ["E136", "E136"]),
    ("Option<Int>", "Option<Nope>", ["E136"]),
])
def test_a_field_s_effect_row_is_compared_at_the_arguments(
        of: str, at: str, refused: list[str]) -> None:
    """Two rows name one effect at two types, so neither function fits the
    other's type, as the function by itself does not."""
    source = CELL.replace("AT", at).replace("OF", of)
    assert codes(source) == refused, source


@pytest.mark.parametrize("field", [
    "Option<Act<T>>", "fn(Act<T> -> Int) effects(pure)",
    "fn(Int -> Act<T>) effects(pure)", "{ @Act<T> | true }"])
def test_a_row_inside_a_field_s_type_is_compared(field: str) -> None:
    """The row stands inside the field's type, not at its head."""
    source = ("type Act<T> = fn(Unit -> Unit) effects(<State<T>>);\n"
              + CELL.replace("fn(Unit -> Unit) effects(<State<T>>)", field))
    for of, refused in (("Int", []), ("String", ["E202"]), ("Nat", ["E202"])):
        at = source.replace("AT", "Int").replace("OF", of)
        assert codes(at) == refused, at


@pytest.mark.parametrize(("one", "two", "refused"), [
    ("Int", "Int", []), ("Int", "Nat", ["E301"]), ("Nat", "Int", ["E301"])])
def test_two_that_differ_in_an_effect_row_have_no_join(
        one: str, two: str, refused: list[str]) -> None:
    source = CELL.split("private fn")[0] + fn(
        f"fn f(@Bool, @Cell<{one}>, @Cell<{two}> -> @Int)",
        f"let @Cell<Int> = if @Bool.0 then {{ @Cell<{one}>.0 }} else {{ "
        f"@Cell<{two}>.0 }};\n  1")
    assert codes(source) == refused, source


def test_an_unknown_argument_is_no_other_effect_s() -> None:
    source = CELL.replace("AT", "Int").replace("OF", "Nope").replace(
        "effects(<State<T>>)) }", "effects(<State<T>>)) }\n"
        "type S = fn(Unit -> Unit) effects(<State<Nope>>);\n"
        "type E = fn(Unit -> Unit) effects(<Exn<Int>>);\n") + fn(
        "fn f(@S -> @Int)", "let @E = @S.0;\n  1")
    assert codes(source).count("E170") == 1, source


@pytest.mark.parametrize("field", [
    "Array<fn(T -> Int) effects(pure)>",
    "fn(Int -> fn(T -> Int) effects(pure)) effects(pure)"])
def test_a_parameter_held_by_a_nested_function_is_not_compared(
        field: str) -> None:
    """The function that takes the parameter stands in an array, or is what
    another function returns.  The field alone says which way it goes: a
    function of any `Int` takes a `Nat`, and not the other way round."""
    source = f"private data H<T> {{ H({field}) }}\n\n" + "".join(
        f"type Of{at} = fn(Unit -> H<{at}>) effects(pure);\n"
        for at in ("Int", "Nat"))
    for of, at, refused in (("Int", "Nat", []), ("Nat", "Int", ["E190"])):
        program = source + fn(
            f"fn f(@Of{of} -> @Int)", f"let @Of{at} = @Of{of}.0;\n  1")
        assert codes(program) == refused, program


def test_a_parameter_held_by_a_refinement_is_not_compared() -> None:
    """Functions of any `Int` are functions of nothing, refined or not."""
    source = ("private data H<T> { H({ @Array<fn(T -> Int) effects(pure)> "
              "| true }) }\n\n")
    for of, at, refused in (
            ("Int", "Never", []), ("Never", "Int", ["E202"])):
        program = source + fn(f"fn use(@H<{at}> -> @Int)", "1") + fn(
            f"fn f(@H<{of}> -> @Int)", f"use(@H<{of}>.0)")
        assert codes(program) == refused, program


def test_a_parameter_held_by_a_row_is_not_compared() -> None:
    """A function that performs `State<Int>` alone fits where one may
    perform `State<String>` too, so an `H<Int>` is an `H<String>`."""
    source = ("private data H<T> { H(fn(Unit -> Unit) "
              "effects(<State<T>, State<Int>>)) }\n\n")
    for of, at, refused in (
            ("Int", "String", []), ("String", "Int", ["E202"])):
        program = source + fn(f"fn use(@H<{at}> -> @Int)", "1") + fn(
            f"fn f(@H<{of}> -> @Int)", f"use(@H<{of}>.0)")
        assert codes(program) == refused, program


@pytest.mark.parametrize(("field", "closure", "code"), [
    ("fn(Int -> A)", "fn(@Int -> @Never) effects(pure) { nothing(())[0] }",
     "E193"),
    ("fn(A -> Int)", "fn(@Nat -> @Int) effects(pure) { 1 }", "E190")])
def test_a_fix_writes_no_type_a_program_cannot(
        field: str, closure: str, code: str) -> None:
    """Nothing fixes `X`, so the fix names no type for the `D` value."""
    source = (f"private data D<A, B> {{ D({field} effects(pure), Option<B>) "
              "}\n\n" + fn("forall<X> fn g(@D<Int, X> -> @Int)", "1")
              + fn("fn f(@Unit -> @Int)", f"g(D({closure}, None))") + NOTHING)
    (refused,) = pipeline.check(source).errors
    assert refused.error_code == code
    assert "the type of the value that holds it" not in refused.fix
    assert "$" not in refused.fix, refused.fix


def test_repro_every_form_of_the_fix_names_the_holder_and_clears_it() -> None:
    """A holder of a function whose result, parameter, result's result or
    parameter's parameter is unfit (E190), and of one that never returns or
    takes one that does not (E193).  Writing the type the fix gives, for the
    value and in the declaration that states it, clears the diagnostic."""
    for field, of, at, code in (
            ("fn(Int -> T)", "Int", "Nat", "E190"),
            ("fn(T -> Int)", "Nat", "Int", "E190"),
            ("fn(Int -> fn(Int -> T) effects(pure))", "Int", "Nat", "E190"),
            ("fn(fn(T -> Int) effects(pure) -> Int)", "Int", "Nat", "E190"),
            ("fn(Int -> T)", "Never", "Int", "E193"),
            ("fn(fn(Int -> T) effects(pure) -> Int)", "Int", "Never",
             "E193")):
        source = (f"private data H<T> {{ H({field} effects(pure)) }}\n\n"
                  + fn(f"fn use(@H<{at}> -> @Int)", "1")
                  + fn(f"fn f(@H<{of}> -> @Int)", f"use(@H<{of}>.0)"))
        (refused,) = pipeline.check(source).errors
        assert refused.error_code == code, source
        assert (f"holds it, `H<{of}>` here, or for an arm or an element "
                f"that value comes from, write `H<{at}>`.") in refused.fix, (
            field, refused.fix)
        assert codes(source.replace(f"H<{of}>", f"H<{at}>")) == [], source


def test_repro_the_fix_names_the_holder_of_a_function_s_function() -> None:
    """The result is itself a function type, refined where it is used."""
    source = ("type Op = fn(Int -> Int) effects(pure);\n"
              "type Same = { @Op | true };\n\n"
              "private data H<T> { H(fn(Int -> T) effects(pure)) }\n\n"
              + fn("fn use(@H<Same> -> @Int)", "1")
              + fn("fn f(@H<Op> -> @Int)", "use(@H<Op>.0)"))
    (refused,) = pipeline.check(source).errors
    assert refused.error_code == "E190"
    assert "return a closure of that type" in refused.fix
    assert ("holds it, `H<fn(Int -> Int) effects(pure)>` here, or for an arm "
            "or an element that value comes from, write `H<{") in (
        refused.fix), refused.fix
    assert codes(source.replace("H<Op>", "H<Same>")) == []
