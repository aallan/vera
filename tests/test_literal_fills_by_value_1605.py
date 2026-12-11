"""A literal leaves open every integer type that holds its value (#1605).

Spec §4.2 rule 2 let the type a generic call's result is expected at fix a
type argument its literals leave open whatever their values, so a `Nat`
context made `[-3, 5]` an `Array<Nat>` and the -3 a narrowing the verifier
refuted (E503), though `array_slice([-3, 5], 1, 2)` returns `[5]`: the
checker cannot tell a call that returns every element it was given from one
that returns some of them.  A `Byte` context filled nothing, so
`let @Byte = idg(5)` was refused (E170).

The rule (spec §4.2, DESIGN principle 5): the expected type completes what
the arguments leave open and never overrides what they fix, and a literal
leaves open every integer type that holds its value.  A literal written
alone whose value is in `0 .. 255` leaves `Byte`, `Nat` and `Int` open;
any other non-negative value, `Nat` and `Int`; a negative one, `Int` alone.
A literal-only expression is read by its value, computed as the run time
computes it; one the run time computes no value for (a division by zero, a
result outside `Int`) leaves `Int` alone.  So `let @Nat = second(-3, 5)` is
`second` at `Int`, and the narrowing is the binding's, of the call's
result: a `nat_bind` row, Tier 3 where the callee is a stand-in (§6.8),
checked where the value binds (`Negative value bound into a @Nat slot`).
A literal written at a `Nat` position (`[0 - 1, 5]` at `Array<Nat>`), or
whose position a sibling argument fixes at `Nat` (`pick(@Nat.0, 0 - 1)`), is
the literal's own narrowing, still refuted (E503).

The instrument: literal value (each integer type's ends, literal-only
expressions of each sign) x where the literal sits in the call (the whole
argument, an `Option`, an array element, a tuple's components, a nested
call, an index, a pipe, a destructure; an index read of an array of
tuples, of tuples holding an `Option`, of nested arrays, whose literal sits
in the element not read; a generic constructor's field taken apart by a
`match` binder and by a destructuring `let`) x the context's type (`Nat`, a
refinement of `Nat`, `Byte`, `Int`, none) x a sibling argument (none,
`@Nat`, `@Int`).  Each cell asserts the instance the call records, the
verdict of `vera verify`, and what the run returns or the trap it ends in,
each against an oracle that reads the rule, not the checker.

Where the binding narrows below its head (an `Option<Small>` payload, an
`Array<Small>` element, a `Tuple<Small, Small>` component at a `let`) the
narrowing is still the binding's, and spec §2.6.5 says what a binding does
there: no check can be emitted, so the row is disclosed (an unguarded
`E506`, counted in no tier) and the value binds as it is.  Those cells
assert the disclosure beside the run.
"""

from __future__ import annotations

import re

import pytest

from tests import pipeline
from vera import ast, fold
from vera.types import pretty_type

pytestmark = pytest.mark.matrix(decides=[
    "vera/checker/resolution.py",
    "vera/checker/expressions.py",
    "vera/types.py",
    "vera/obligations/table.py",
])

_SIG = "  requires(true)\n  ensures(true)\n  effects(pure)\n"

_HELPERS = f"""private forall<T> fn idg(@T -> @T)
{_SIG}{{
  @T.0
}}

private forall<T> fn pick(@T, @T -> @T)
{_SIG}{{
  @T.0
}}

private forall<T> fn second(@T, @T -> @T)
{_SIG}{{
  @T.0
}}

private forall<T> fn arev(@Array<T> -> @Array<T>)
{_SIG}{{
  array_reverse(@Array<T>.0)
}}

type Small = {{ @Nat | @Nat.0 < 100 }};
"""

_I64_MAX = 2 ** 63 - 1
_I64_MIN = -(2 ** 63)

_TRAP_NAT = "nat_guard"
_TRAP_REFINE = "contract_violation"


def _main(body: str, ret: str = "@Int") -> str:
    return (_HELPERS
            + f"\npublic fn f(@Nat, @Int -> {ret})\n{_SIG}{{\n  {body}\n}}\n")


def _instances(checked: pipeline.Checked) -> list[str]:
    """Each instance the check recorded, `callee:type`, sorted."""
    return sorted(
        f"{rec.callee}:" + ", ".join(pretty_type(rec.mapping[v])
                                     for v in rec.forall_vars
                                     if v in rec.mapping)
        for rec in checked.artifacts.instantiations.values())


def _outcome(source: str, *args: int) -> tuple[str, object]:
    """("check", codes), ("verify", codes) or ("run", value or trap kind)."""
    checked = pipeline.check(source)
    if not checked.ok:
        return ("check", [d.error_code for d in checked.errors])
    verified = pipeline.verify(source, reconcile=True)
    codes = [d.error_code for d in verified.errors]
    if codes:
        return ("verify", codes)
    ran = pipeline.run(source, "f", list(args) or [0, 0])
    if ran.trap is not None:
        return ("run", ("trap", ran.trap.kind))
    return ("run", ran.value)


def _rows(source: str) -> set[tuple[str, str]]:
    """Each (kind, status) of the narrowings `vera verify` records."""
    verified = pipeline.verify(source)
    return {(o.kind, o.status) for o in verified.result.obligations
            if o.kind in ("nat_bind", "refine_bind")}


# ---------------------------------------------------------------------
# The issue's bindings, its scalar, and the forms whose verdict moves
# (red first: each was E503 at `vera verify`, or E170 at `vera check`).
# ---------------------------------------------------------------------

_SUM = ("array_fold(@Array<Nat>.0, 0, fn(@Nat, @Nat -> @Nat) effects(pure) "
        "{ @Nat.0 + @Nat.1 })")


def _issue(binding: str) -> str:
    return _main(f"{binding}\n  {_SUM}", ret="@Nat")


def test_repro_issue_slice() -> None:
    source = _issue("let @Array<Nat> = array_slice([-3, 5], 1, 2);")
    assert _outcome(source) == ("run", 5)
    assert _rows(source) == {("nat_bind", "tier3")}


def test_repro_issue_slice_of_reverse() -> None:
    source = _issue(
        "let @Array<Nat> = array_slice(array_reverse([-3, 5]), 0, 1);")
    assert _outcome(source) == ("run", 5)


def test_repro_issue_second_of_arrays() -> None:
    assert _outcome(_issue("let @Array<Nat> = second([-3], [5]);")) == (
        "run", 5)


def test_repro_issue_second_of_options() -> None:
    source = _main(
        "let @Option<Array<Nat>> = second(Some([-3]), Some([5]));\n"
        "  match @Option<Array<Nat>>.0 {\n"
        f"    Some(@Array<Nat>) -> {_SUM},\n    None -> 0\n  }}", ret="@Nat")
    assert _outcome(source) == ("run", 5)


def test_repro_scalar_second() -> None:
    source = _main("let @Nat = second(-3, 5);\n  nat_to_int(@Nat.0)")
    checked = pipeline.check(source)
    assert _instances(checked) == ["second:Int"]
    assert _outcome(source) == ("run", 5)
    assert _rows(source) == {("nat_bind", "tier3")}


def _traps_at_the_binding(body: str) -> None:
    """*body* verifies, its narrowing is the binding's (`nat_bind`, Tier 3),
    and the run traps where the value binds."""
    source = _main(body)
    assert _outcome(source) == ("run", ("trap", _TRAP_NAT)), body
    assert ("nat_bind", "tier3") in _rows(source), body


# Spec §4.2's own examples, refused before (E503), now the binding's check.
def test_repro_id_of_a_negative_expression() -> None:
    _traps_at_the_binding("let @Nat = idg(0 - 3);\n  7")


def test_repro_refinement_of_nat() -> None:
    _traps_at_the_binding("let @Small = idg(0 - 3);\n  7")


def test_repro_tuple_component() -> None:
    _traps_at_the_binding("let @Tuple<Nat, Nat> = Tuple(1, idg(0 - 3));\n  7")


def test_repro_pipe() -> None:
    _traps_at_the_binding("let @Nat = (0 - 3) |> idg();\n  7")


def test_repro_index_of_a_negative_element() -> None:
    _traps_at_the_binding("let @Nat = array_reverse([0 - 3])[0];\n  7")


def test_repro_index_beside_a_negative_element() -> None:
    # The reverse of `[-3, 5]` is `[5, -3]`: the element read is 5.
    source = _main("let @Nat = array_reverse([0 - 3, 5])[0];\n"
                   "  nat_to_int(@Nat.0)")
    assert _outcome(source) == ("run", 5)


def _nat_rows(source: str) -> list[str]:
    """The node of each `nat_bind` row `vera verify` records, its path
    (`[Tuple.1]`) cut."""
    verified = pipeline.verify(source)
    return [re.sub(r" \[[\w .]+\]$", "", o.expr_text)
            for o in verified.result.obligations if o.kind == "nat_bind"]


# An index read's expected type is the element's, and the narrowing is the
# binding's, of the element read: the array the index reads is held to
# nothing, so an element it does not read is never checked (W203 find 1).
_INDEX_BESIDE_A_NEGATIVE = (
    "array_reverse([Tuple(1, 0 - 3), Tuple(1, 5)])[0]",
    "idg([Tuple(1, 0 - 3), Tuple(1, 5)])[1]",
    "array_reverse([Tuple(1, 0 - 3, 2), Tuple(1, 5, 2)])[0]",
    "[Tuple(idg(1), idg(0 - 3)), Tuple(1, 5)][1]",
    "(if true then { array_reverse([Tuple(1, 0 - 3), Tuple(1, 5)]) } "
    "else { arev([Tuple(1, 0 - 3), Tuple(1, 5)]) })[0]",
    "array_reverse([[Tuple(1, 0 - 3)], [Tuple(1, 5)]])[0][0]",
)


def test_repro_an_index_reads_one_tuple_beside_a_negative_one() -> None:
    for read in _INDEX_BESIDE_A_NEGATIVE:
        ty = "Tuple<Nat, Nat, Nat>" if "2)" in read else "Tuple<Nat, Nat>"
        source = _main(f"let @{ty} = {read};\n  7")
        assert _outcome(source) == ("run", 7), read
        assert _nat_rows(source) == [read], read


def test_repro_an_index_reads_one_payload_beside_a_negative_one() -> None:
    read = ("array_reverse([Tuple(1, Some(0 - 3)), Tuple(1, Some(5))])[0]")
    source = _main(f"let @Tuple<Nat, Option<Nat>> = {read};\n  7")
    assert _outcome(source) == ("run", 7)
    assert _nat_rows(source) == [read]


def test_repro_an_index_reads_one_array_beside_a_negative_one() -> None:
    read = "array_reverse([[Tuple(1, 0 - 3)], [Tuple(1, 5)]])[0]"
    source = _main(f"let @Array<Tuple<Nat, Nat>> = {read};\n  7")
    assert _outcome(source) == ("run", 7)
    assert _nat_rows(source) == [read]


def test_repro_an_index_reading_the_negative_traps_where_it_binds() -> None:
    read = "array_reverse([Tuple(1, 5), Tuple(1, 0 - 3)])[0]"
    source = _main(f"let @Tuple<Nat, Nat> = {read};\n  7")
    assert _outcome(source) == ("run", ("trap", _TRAP_NAT))
    assert _nat_rows(source) == [read]


def test_repro_destructure() -> None:
    _traps_at_the_binding("let Tuple<@Nat, @Nat> = idg(Tuple(1, 0 - 3));\n  7")


def test_repro_collection_holding_the_negative() -> None:
    _traps_at_the_binding(
        "let @Array<Nat> = array_reverse([0 - 1, 5]);\n  7")


def test_repro_12_nov_pair_one_verdict() -> None:
    """Inside a `forall<T>` body and outside one, the same binding gets one
    verdict: the run-time check at the binding for -3, the static proof for
    3 (the issue's line of 12 November)."""
    generic = _HELPERS + f"""
private forall<T> fn g(@T -> @Nat)
{_SIG}{{
  let @Array<Tuple<T, Nat>> = [Tuple(@T.0, idg(LIT))];
  0
}}

public fn f(@Nat, @Int -> @Nat)
{_SIG}{{
  g(true)
}}
"""
    concrete = _main(
        "let @Array<Tuple<Bool, Nat>> = [Tuple(true, idg(LIT))];\n  0",
        ret="@Nat")
    for literal, outcome, rows in (
            ("0 - 3", ("run", ("trap", _TRAP_NAT)), {("nat_bind", "tier3")}),
            ("3", ("run", 0), set())):
        for source in (generic, concrete):
            source = source.replace("LIT", literal)
            assert _outcome(source) == outcome, (literal, source)
            assert _rows(source) == rows, (literal, source)
            assert "idg:" + ("Int" if rows else "Nat") in _instances(
                pipeline.check(source))


def _call_type(source: str, callee: str) -> str:
    """The type the checker gives the one call of the built-in *callee*:
    a built-in records no instance, so its type arguments are read off the
    call's own type (`Map<String, Int>` is `V = Int`)."""
    typed = pipeline.check(source).typed
    found: list[str] = []

    def visit(node: object) -> None:
        if isinstance(node, ast.FnCall) and node.name == callee:
            ty = typed.semantic_type(node)
            found.append("-" if ty is None else pretty_type(ty))
        for child in fold.children(node):
            visit(child)

    for decl in typed.program.declarations:
        if isinstance(getattr(decl, "decl", None), ast.FnDecl):
            visit(decl.decl.body)
    assert len(found) == 1, (callee, found)
    return found[0]


def _narrowings(source: str) -> list[tuple[str, str]]:
    """`(node, status)` of each `nat_bind` row `vera verify` records, the
    node's path (`[map value]`) cut."""
    verified = pipeline.verify(source)
    return [(re.sub(r" \[[\w .]+\]$", "", o.expr_text), o.status)
            for o in verified.result.obligations if o.kind == "nat_bind"]


# Rule B fixes the call's typing alone: the -3 leaves `Int` alone, so each
# store below is at `Int`, and the verdict is the verifier's at the binding.
# Its construction descent decides each stored value statically, a map
# value, a map key and a set element alike (refuted: E503, as an array
# element is, #1943), and the check stands beside the refusal: the run
# stops at the store.
def test_repro_a_map_value_literal_is_refused_where_the_store_is_decided(
) -> None:
    for value in ("-3", "0 - 3"):
        stored = _main(f'let @Map<String, Nat> = map_insert(map_new(), "k", '
                       f"{value});\n  7")
        assert _call_type(stored, "map_insert") == "Map<String, Int>", value
        assert _outcome(stored) == ("verify", ["E503"]), value
        assert _narrowings(stored) == [(value, "violated")], value
        key = _main(f"let @Map<Nat, String> = map_insert(map_new(), {value}, "
                    '"v");\n  7')
        assert _call_type(key, "map_insert") == "Map<Int, String>", value
        assert _outcome(key) == ("verify", ["E503"]), value
        assert _narrowings(key) == [(value, "violated")], value
        element = _main(f"let @Set<Nat> = set_add(set_new(), {value});\n  7")
        assert _call_type(element, "set_add") == "Set<Int>", value
        assert _outcome(element) == ("verify", ["E503"]), value
        assert _narrowings(element) == [(value, "violated")], value
        for source in (stored, key, element):
            ran = pipeline.run(source, "f", [0, 0])
            assert ran.trap is not None and ran.trap.kind == _TRAP_NAT, value


def test_repro_a_map_value_beside_an_int_receiver_is_refused() -> None:
    """The receiver fixes `V` at `Int` itself, no context completes
    anything, and the stored value is refuted where the verifier decides
    the store; the receiver's own narrowing is Tier 3."""
    source = _main(
        "let @Map<String, Int> = map_new();\n"
        '  let @Map<String, Nat> = map_insert(@Map<String, Int>.0, "k", -3);'
        "\n  7")
    assert _call_type(source, "map_insert") == "Map<String, Int>"
    assert _outcome(source) == ("verify", ["E503"])
    assert sorted(_narrowings(source)) == [
        ("-3", "violated"), ("@Map<String, Int>.0", "tier3")]


def test_repro_byte_context_fills_a_literal() -> None:
    """A `Byte` context completes what a literal in `0 .. 255` leaves open
    (E170 before)."""
    for body in ("let @Byte = idg(5);\n  7", "let @Byte = idg(255);\n  7",
                 "let @Byte = idg(0);\n  7",
                 "let @Option<Byte> = idg(Some(5));\n  7"):
        assert _outcome(_main(body)) == ("run", 7), body


# What stays as it was.
def test_repro_a_literal_at_the_site_stays_refused() -> None:
    assert _outcome(_main("let @Array<Nat> = [0 - 1, 5];\n  7")) == (
        "verify", ["E503"])


def test_repro_a_sibling_nat_fixes_the_literal() -> None:
    assert _outcome(_main("let @Nat = pick(@Nat.0, 0 - 1);\n  7")) == (
        "verify", ["E503"])


def test_repro_a_non_negative_literal_is_proved_statically() -> None:
    source = _main("let @Nat = idg(5);\n  nat_to_int(@Nat.0)")
    assert _instances(pipeline.check(source)) == ["idg:Nat"]
    assert _outcome(source) == ("run", 5)
    assert _rows(source) == set()


def test_repro_a_byte_holds_no_other_value() -> None:
    """256, a negative value and arithmetic over literals are no `Byte`
    (spec §4.2): the call is at `Int`, and an `Int` into a `Byte` is
    refused as before."""
    for body in ("let @Byte = idg(256);\n  7",
                 "let @Byte = idg(0 - 1);\n  7",
                 "let @Byte = idg(200 + 55);\n  7"):
        assert _outcome(_main(body)) == ("check", ["E170"]), body


_REFINED_COMPOSITES = "type ByteOpt = { @Option<Byte> | true };\n\n"


def test_repro_a_refined_composite_context_gives_its_base_to_a_literal() -> None:
    """A context that is a refinement of a composite completes a literal
    below it as the composite does: the hole takes the type at its position
    in the refinement's base, and the refinement is met at the binding
    (E170 before, beside `let @Option<Byte> = idg(Some(5))`, which checked;
    CodeRabbit on PR #1956).  `Byte` is the context because no default
    gives it: an instance at `Byte` is one the context filled."""
    plain = _main("let @Option<Byte> = idg(Some(5));\n  7")
    assert _instances(pipeline.check(plain)) == ["idg:Option<Byte>"]
    option = _REFINED_COMPOSITES + _main("let @ByteOpt = idg(Some(5));\n  7")
    assert _instances(pipeline.check(option)) == ["idg:Option<Byte>"]
    assert _outcome(option) == ("run", 7)
    # A value the base's position does not hold is still no `Byte`.
    assert _outcome(_REFINED_COMPOSITES + _main(
        "let @ByteOpt = idg(Some(256));\n  7")) == ("check", ["E170"])
    # The refinement is met where the value binds, not dropped with the
    # layer the fill takes off: a predicate no value satisfies is a
    # narrowing checked at run time, and the run stops at the binding.
    # `true` above cannot show this, holding of every value.
    failing = ("type NoOpt = { @Option<Byte> | false };\n\n"
               + _main("let @NoOpt = idg(Some(5));\n  7"))
    assert _instances(pipeline.check(failing)) == ["idg:Option<Byte>"]
    assert _rows(failing) == {("refine_bind", "tier3")}
    assert _outcome(failing) == ("run", ("trap", _TRAP_REFINE))


def test_repro_a_division_by_zero_leaves_int_alone() -> None:
    source = _main("let @Nat = idg(7 / 0);\n  7")
    assert _instances(pipeline.check(source)) == ["idg:Int"]


# A generic constructor's field whose type argument a sibling fixed at `Nat`
# takes a call at `Int` as a narrowing checked where the field is built: the
# field holds a `Nat`, and a binder taking it apart narrows nothing, so no
# check stands there that no obligation accounts for (W004; W203 find 2).
_TWO = ("private data Two<A> { MkTwo(A, A) }\n\n"
        "private data Three<A> { MkThree(A, A, A) }\n\n")

_FIELD_FIXED_BY_A_SIBLING = (
    ("match MkTwo(@Nat.0, idg(0 - 1)) {\n"
     "    MkTwo(@Nat, @Nat) -> nat_to_int(@Nat.0)\n  }",
     ("trap", _TRAP_NAT)),
    ("match MkTwo(idg(0 - 1), @Nat.0) {\n"
     "    MkTwo(@Nat, @Nat) -> nat_to_int(@Nat.1)\n  }",
     ("trap", _TRAP_NAT)),
    ("match MkThree(@Nat.0, idg(0 - 1), 5) {\n"
     "    MkThree(@Nat, @Nat, @Nat) -> nat_to_int(@Nat.1)\n  }",
     ("trap", _TRAP_NAT)),
    ("match MkTwo(@Nat.0, second(0 - 3, 5)) {\n"
     "    MkTwo(@Nat, @Nat) -> nat_to_int(@Nat.0)\n  }", 5),
    ("let MkTwo<@Nat, @Nat> = MkTwo(@Nat.0, idg(0 - 1));\n"
     "  nat_to_int(@Nat.0)", ("trap", _TRAP_NAT)),
    ("match Some(MkTwo(@Nat.0, idg(0 - 1))) {\n"
     "    Some(MkTwo(@Nat, @Nat)) -> nat_to_int(@Nat.0),\n    None -> 0\n  }",
     ("trap", _TRAP_NAT)),
)


def test_repro_a_field_a_sibling_fixed_is_checked_where_it_is_built() -> None:
    for body, ran in _FIELD_FIXED_BY_A_SIBLING:
        source = _TWO + _main(body)
        verified = pipeline.verify(source, reconcile=True)
        assert [d.error_code for d in verified.warnings
                if d.error_code == "W004"] == [], body
        call = "second(0 - 3, 5)" if "second" in body else "idg(0 - 1)"
        assert [o.expr_text for o in verified.result.obligations
                if o.kind == "nat_bind"] == [call], body
        assert _outcome(source, 5, 0) == ("run", ran), body


# ---------------------------------------------------------------------
# The matrix
# ---------------------------------------------------------------------

#: name -> (the literal as written, its value, whether it is one literal
#: written alone).
_VALUES: dict[str, tuple[str, int, bool]] = {
    "zero": ("0", 0, True),
    "five": ("5", 5, True),
    "b255": ("255", 255, True),
    "b256": ("256", 256, True),
    "i64max": ("9223372036854775807", _I64_MAX, True),
    "minus1": ("-1", -1, False),
    "i64min": ("-9223372036854775808", _I64_MIN, False),
    "sub_neg": ("5 - 8", -3, False),
    "sub_pos": ("8 - 5", 3, False),
    "mul_pos": ("(1 - 4) * -2", 6, False),
    "mul_neg": ("(1 - 4) * 2", -6, False),
    "div_neg": ("(0 - 7) / 2", -3, False),
    "mod_pos": ("7 % 4", 3, False),
}

#: name -> (the call with no sibling, with sibling S, the binding type over
#: the context C).  `pick` returns its second argument, the literal.
_POSITIONS: dict[str, tuple[str, str, str]] = {
    "whole": ("idg({L})", "pick({S}, {L})", "{C}"),
    "option": ("idg(Some({L}))", "pick(Some({S}), Some({L}))",
               "Option<{C}>"),
    "element": ("arev([{L}])", "arev([{S}, {L}])",
                "Array<{C}>"),
    "tuple": ("idg(Tuple({L}, {L}))",
              "pick(Tuple({S}, {S}), Tuple({L}, {L}))", "Tuple<{C}, {C}>"),
    "nested": ("idg(idg({L}))", "idg(pick({S}, {L}))", "{C}"),
    "index": ("arev([{L}])[0]", "arev([{S}, {L}])[0]",
              "{C}"),
    "pipe": ("({L}) |> idg()", "({S}) |> pick({L})", "{C}"),
    "destructure": ("idg(Tuple({L}, {L}))",
                    "pick(Tuple({S}, {S}), Tuple({L}, {L}))",
                    "Tuple<{C}, {C}>"),
    # An index read of a generic call's array whose elements hold two
    # integer positions (W203 find 1): the literal sits in the element NOT
    # read, beside a `1` in the other position, and the element read holds
    # `1`s (or the sibling, at the literal's position).  The sibling comes
    # first, as at `index`.
    "index_tuple": ("arev([Tuple(1, 1), Tuple(1, {L})])[1]",
                    "arev([Tuple(1, {S}), Tuple(1, {L})])[1]",
                    "Tuple<{C}, {C}>"),
    "index_option": ("arev([Tuple(1, Some(1)), Tuple(1, Some({L}))])[1]",
                     "arev([Tuple(1, Some({S})), Tuple(1, Some({L}))])[1]",
                     "Tuple<{C}, Option<{C}>>"),
    "index_nested": ("arev([[Tuple(1, 1)], [Tuple(1, {L})]])[1][0]",
                     "arev([[Tuple(1, {S})], [Tuple(1, {L})]])[1][0]",
                     "Tuple<{C}, {C}>"),
    # The array positions with the literal's element FIRST (#1949): the
    # literal takes its type from the sibling element beside it in either
    # order, as a literal argument does (spec §4.12.1, §4.2).
    "element_rev": ("arev([{L}])", "arev([{L}, {S}])", "Array<{C}>"),
    "index_rev": ("arev([{L}])[0]", "arev([{L}, {S}])[1]", "{C}"),
    "index_tuple_rev": ("arev([Tuple(1, {L}), Tuple(1, 1)])[0]",
                        "arev([Tuple(1, {L}), Tuple(1, {S})])[0]",
                        "Tuple<{C}, {C}>"),
    "index_option_rev": (
        "arev([Tuple(1, Some({L})), Tuple(1, Some(1))])[0]",
        "arev([Tuple(1, Some({L})), Tuple(1, Some({S}))])[0]",
        "Tuple<{C}, Option<{C}>>"),
    "index_nested_rev": ("arev([[Tuple(1, {L})], [Tuple(1, 1)]])[0][0]",
                         "arev([[Tuple(1, {L})], [Tuple(1, {S})]])[0][0]",
                         "Tuple<{C}, {C}>"),
    # A generic constructor's field taken apart by a binder (W203 find 2):
    # the sibling fixes the constructor's parameter, and the literal is an
    # argument of `idg`, a call of its own, at that field.
    "field_match": ("MkTwo(idg({L}), idg({L}))", "MkTwo({S}, idg({L}))",
                    "Two<{C}>"),
    "field_destructure": ("MkTwo(idg({L}), idg({L}))",
                          "MkTwo({S}, idg({L}))", "Two<{C}>"),
}

#: The positions whose literal sits in an element the index does not read.
_INDEX_BESIDE = ("index_tuple", "index_option", "index_nested",
                 "index_tuple_rev", "index_option_rev", "index_nested_rev")
#: The positions a binder takes a generic constructor's field apart at.
_FIELDS = ("field_match", "field_destructure")

_CONTEXTS = ("Nat", "Small", "Byte", "Int", "none")
_SIBLINGS = {"none": None, "nat": "@Nat.0", "int": "@Int.0"}

#: A `Byte` context reaches a literal in an array literal's element or a
#: tuple's component nowhere, a generic call or none (`let @Array<Byte> =
#: [1, 2]` is E170): those cells are not this rule's.
#: A field's type is the constructor's parameter, which a sibling fixes at
#: `Nat` or `Int` and a match scrutinee's (or a destructure's) context does
#: not reach, so a `Byte` binder over it is refused (E314, E170): not this
#: rule's either.
_BYTE_UNREACHED = ("element", "tuple", "index", "destructure",
                   "element_rev", "index_rev",
                   *_INDEX_BESIDE, *_FIELDS)


def _cell_source(value: str, position: str, context: str,
                 sibling: str) -> str:
    literal = _VALUES[value][0]
    plain, with_sibling, binding = _POSITIONS[position]
    call = plain if _SIBLINGS[sibling] is None else with_sibling
    call = call.replace("{L}", literal).replace(
        "{S}", _SIBLINGS[sibling] or "")
    data = _TWO if position in _FIELDS else ""
    if context == "none":
        return data + _main(f"let @Nat = array_length([{call}]);\n  7")
    if position == "destructure":
        return _main(f"let Tuple<@{context}, @{context}> = {call};\n  7")
    if position == "field_destructure":
        return data + _main(
            f"let MkTwo<@{context}, @{context}> = {call};\n  7")
    if position == "field_match":
        return data + _main(f"match {call} {{\n"
                            f"    MkTwo(@{context}, @{context}) -> 7\n  }}")
    return _main(f"let @{binding.replace('{C}', context)} = {call};\n  7")


def _rule_instance(value: str, context: str) -> str:
    """The integer type a call whose arguments fix nothing is at: the
    context's where the literal's value holds it, `Int` otherwise."""
    _text, v, alone = _VALUES[value]
    if context in ("Nat", "Small") and v >= 0:
        return "Nat"
    if context == "Byte" and alone and 0 <= v <= 255:
        return "Byte"
    return "Int"


def _expected_instances(value: str, position: str, context: str,
                        sibling: str) -> set[str]:
    """Every integer type the calls of the cell are at."""
    if position in _FIELDS:
        # `idg`'s context is the field's type: the parameter the sibling
        # fixed, or none (a match scrutinee is checked at no expected type).
        field = {"nat": "Nat", "int": "Int", "none": "none"}[sibling]
        return {_rule_instance(value, field)}
    if sibling != "none":
        inst = "Nat" if sibling == "nat" else "Int"
    else:
        inst = _rule_instance(value, context)
    if position in _INDEX_BESIDE:
        # The other position holds `1`s alone: the context completes it.
        return {inst, _rule_instance("five", context)}
    return {inst}


def _expected_field(value: str, position: str, context: str,
                    sibling: str) -> tuple[str, object]:
    """A field a binder takes apart.  The argument `idg(L)` is narrowed
    into a field the sibling fixed at `Nat` where it is built, checked
    there; each binder narrows its field into the binder's type.  A match
    binder is Tier 3, checked where it binds, a refinement checked whole; a
    destructure's binder over the sibling's field reads a parameter the
    solver knows nothing of, so it is decided there and refuted where it
    narrows (E503 into `Nat`, E505 into `Small`), as `let @Nat = @Int.0`
    is."""
    v = _VALUES[value][1]
    field_nat = sibling == "nat"
    if position == "field_destructure" and context != "none":
        if context == "Small":
            return ("verify", ["E505"])
        if context == "Nat" and not field_nat:
            return ("verify", ["E503"])
    if field_nat and v < 0:
        return ("run", ("trap", _TRAP_NAT))
    if context == "Small" and (v < 0 or v >= 100):
        return ("run", ("trap", _TRAP_REFINE))
    if context == "Nat" and v < 0:
        return ("run", ("trap", _TRAP_NAT))
    return ("run", 7)


def _expected(value: str, position: str, context: str, sibling: str,
              ) -> tuple[set[str], tuple[str, object]]:
    """The rule's instances (the integer types the calls are at) and
    outcome: a literal refuted where it is passed (E503, once for each time
    it is written), or the binding's check of the value where it binds."""
    _text, v, _alone = _VALUES[value]
    insts = _expected_instances(value, position, context, sibling)
    if position in _FIELDS:
        return insts, _expected_field(value, position, context, sibling)
    inst = "Nat" if sibling == "nat" else (
        "Int" if sibling == "int" else _rule_instance(value, context))
    written = 2 if position in ("tuple", "destructure") else 1
    if context == "Byte" and inst != "Byte":
        return insts, ("check", ["E170"])
    if inst == "Nat" and v < 0:
        return insts, ("verify", ["E503"] * written)
    if position in _INDEX_BESIDE:
        # The element read holds `1`s and the sibling (0 at `f(0, 0)`): it
        # is in every context's range, whatever the literal beside it.
        return insts, ("run", 7)
    if _disclosed_below_the_head(position, context):
        return insts, ("run", 7)
    if context == "Small" and v < 0 and position == "destructure":
        # A destructure's binder is checked against the refinement whole.
        return insts, ("run", ("trap", _TRAP_REFINE))
    if context in ("Nat", "Small") and v < 0:
        return insts, ("run", ("trap", _TRAP_NAT))
    if context == "Small" and v >= 100:
        return insts, ("run", ("trap", _TRAP_REFINE))
    return insts, ("run", 7)


def _disclosed_below_the_head(position: str, context: str) -> bool:
    """Spec §2.6.5, not this rule: a refinement on an ADT payload or an
    array element is checked at no boundary, and a refined tuple component
    is not taken apart at a `let`.  A binding that narrows there has no
    check to emit, so its row is disclosed (an unguarded E506) and the value
    binds as it is, whatever it is: a 255 or a -3 at `Small` runs on."""
    return context == "Small" and position in (
        "option", "element", "element_rev", "tuple", *_INDEX_BESIDE)


#: How many components a disclosed binding narrows below its head.
_DISCLOSED_ROWS = {"tuple": 2, **{p: 2 for p in _INDEX_BESIDE}}


def _binding_rows(source: str) -> list[str]:
    """`status/code` of each `refine_bind` row at the program's `let`."""
    line = next(n for n, text in enumerate(source.splitlines(), 1)
                if text.lstrip().startswith("let "))
    verified = pipeline.verify(source, reconcile=True)
    return sorted(f"{o.status}/{o.error_code}"
                  for o in verified.result.obligations
                  if o.kind == "refine_bind" and o.line == line)


_CELLS = [
    pytest.param(f"{v}-{p}-{c}-{s}", v, p, c, s, id=f"{v}-{p}-{c}-{s}")
    for v in _VALUES for p in _POSITIONS for c in _CONTEXTS
    for s in _SIBLINGS
    if not (c == "Byte" and p in _BYTE_UNREACHED)
    and not (c == "none" and p == "destructure")
    # An ADT destructure's binder types complete nothing of its right-hand
    # side (`let MkTwo<@Nat, @Nat> = MkTwo(idg(5), idg(5))` is `idg` at
    # `Int`, main alike), where a `Tuple` destructure's do: with no sibling
    # the rule's instance is not derivable here (W204 hand-over, Q1).
    and not (p == "field_destructure" and s == "none" and c != "none")
    # A literal in an `Option` payload of an array element, beside a
    # sibling `@Nat` that fixes it, is left Tier 3 and traps where the same
    # literal in a tuple component is refuted (E503), main alike: which the
    # verifier owes is not this rule's to say (W204 hand-over, Q2).
    and not (p in ("index_option", "index_option_rev") and s == "nat")
]


def test_the_matrix_spans_the_class() -> None:
    assert {c.values[1] for c in _CELLS} == set(_VALUES)
    assert {c.values[2] for c in _CELLS} == set(_POSITIONS)
    assert {c.values[3] for c in _CELLS} == set(_CONTEXTS)
    assert {c.values[4] for c in _CELLS} == set(_SIBLINGS)
    # Each integer type's ends, both signs of literal-only expressions.
    values = {v for _t, v, _a in _VALUES.values()}
    assert {0, 255, 256, -1, _I64_MAX, _I64_MIN} <= values
    assert any(v < 0 and not a for _t, v, a in _VALUES.values())
    assert any(v >= 0 and not a for _t, v, a in _VALUES.values())


@pytest.mark.parametrize(("name", "value", "position", "context", "sibling"),
                         _CELLS)
def test_cell(name: str, value: str, position: str, context: str,
              sibling: str) -> None:
    source = _cell_source(value, position, context, sibling)
    insts, outcome = _expected(value, position, context, sibling)
    found = {m for rec in _instances(pipeline.check(source))
             if not rec.startswith("array_length")
             for m in re.findall(r"\b(Int|Nat|Byte)\b", rec)}
    assert found == insts, (name, _instances(pipeline.check(source)))
    assert _outcome(source) == outcome, name
    if _disclosed_below_the_head(position, context) and outcome[0] == "run":
        written = _DISCLOSED_ROWS.get(position, 1)
        assert _binding_rows(source) == ["tier3_unguarded/E506"] * written, (
            name)
    if position in _FIELDS and outcome[0] == "run":
        # W203 find 2: no check stands that no obligation accounts for.
        verified = pipeline.verify(source, reconcile=True)
        assert [d.error_code for d in verified.warnings
                if d.error_code == "W004"] == [], name


def test_repro_an_index_into_a_literal_array_gives_the_array_no_row() -> None:
    """`let @Tuple<Small, Small> = arev([Tuple(1, 1), Tuple(1, 0)])[1];`
    narrows the element the index reads, so that element's two components
    are the binding's rows.  The array is held to nothing: a literal in it
    takes the refinement's base from its context, never the refinement, so
    the element the index does not read has no row (it had two)."""
    source = _cell_source("zero", "index_tuple", "Small", "none")
    assert "arev([Tuple(1, 1), Tuple(1, 0)])[1]" in source
    assert _binding_rows(source) == ["tier3_unguarded/E506"] * 2


def _call_instances(source: str) -> list[str]:
    return [rec for rec in _instances(pipeline.check(source))
            if not rec.startswith("array_length")]


def test_repro_a_mixed_tuple_takes_nat_at_the_position_that_holds_it() -> None:
    """The matrix compares a call's instance by the integer types it names,
    which cannot tell `Tuple<Nat, Int>` from `Tuple<Int, Nat>`.  This pins
    the order: the component that is non-negative in every element is `Nat`
    and the one a negative literal sits in is `Int`, at either position."""
    source = _cell_source("minus1", "index_tuple", "Nat", "none")
    assert "arev([Tuple(1, 1), Tuple(1, -1)])[1]" in source
    assert _call_instances(source) == ["arev:Tuple<Nat, Int>"]
    mirrored = source.replace("Tuple(1, -1)", "Tuple(-1, 1)")
    assert mirrored != source
    assert _call_instances(mirrored) == ["arev:Tuple<Int, Nat>"]
