"""One list of the positions one level below a type
(:func:`vera.carriers.positions_below`), read by the walk that lists a type's
refined positions and by the one that lists its `Nat` positions.

Each walk held a list of its own, and the first had no `Future`: a
`Future<Int>` passed as a `Future<{ @Int | P }>` had no row, so `vera verify`
proved a function whose run stops at a broken contract.  The census asks both
walks about every type argument of every built-in type that takes one, from
the registries, so a type added to the language is asked about too.  The
binding sites, and `Future` inside and around another type, are cells of
``tests/test_below_head_matrix_1542.py``.
"""

from __future__ import annotations

from tests import pipeline
from vera import carriers
from vera.environment import TypeEnv
from vera.prelude import reserved_type_names
from vera.types import BUILTIN_TYPE_ARGUMENTS

POS = "type Pos = { @Int | @Int.0 > 0 };\n\n"


def _fn(name: str, params: str, ret: str, body: str, *,
        ensures: str = "true", public: bool = False) -> str:
    return (f"{'public' if public else 'private'} fn {name}({params} -> {ret})"
            f"\n  requires(true)\n  ensures({ensures})\n"
            f"  effects(<Async>)\n{{\n  {body}\n}}\n\n")


TAKE = _fn("take", "@Future<Pos>", "@Int", "await(@Future<Pos>.0)",
           ensures="@Int.result > 0")


def _binds(verified: pipeline.Verified) -> list[tuple[str, str]]:
    """(status, code) of each refinement or `Nat` row outside `take`."""
    return [(o.status, o.error_code) for o in verified.obligations
            if o.kind in ("refine_bind", "nat_bind") and o.fn_name != "take"]


def _stops(source: str) -> bool:
    ran = pipeline.run(source, "go", [-5])
    return ran.trap is not None


def _parameters() -> dict[str, int]:
    """How many type arguments each built-in type takes, for those that take
    any; a `Tuple` takes any number, and is asked about with two."""
    declared = {name: len(info.type_params or ())
                for name, info in TypeEnv().data_types.items()}
    return {name: count for name, count in
            {**declared, **BUILTIN_TYPE_ARGUMENTS, "Tuple": 2}.items() if count}


def test_repro_a_future_of_a_wider_value_is_not_proved() -> None:
    """The reported shape: the slot holds a `Future<Int>`, `take` is given it
    as a `Future<Pos>`, and `go`'s contract was proved from that."""
    source = POS + TAKE + _fn(
        "go", "@Int", "@Int",
        "let @Future<Int> = async(@Int.0);\n  take(@Future<Int>.0)",
        ensures="@Int.result > 0", public=True)
    verified = pipeline.verify(source, reconcile=True)
    assert _binds(verified) == [("tier3_unguarded", "E506")]
    assert [o.status for o in verified.obligations
            if o.kind == "ensures" and o.fn_name == "go"] == ["tier3"]
    assert _stops(source)


def test_repro_async_written_where_a_refined_future_is_expected() -> None:
    """`async(e)` puts the refinement to the solver at `e`, at an argument, a
    `let` and a return: refused where it can fail, proved where it holds."""
    forms = {
        "argument": "take(async({0}))",
        "let": "let @Future<Pos> = async({0});\n  await(@Future<Pos>.0)",
        "return": "take(mk({0}))",
    }
    mk = _fn("mk", "@Int", "@Future<Pos>", "async(@Int.0)")
    for name, form in forms.items():
        for value, code in (("@Int.0", "E505"), ("3", None)):
            source = POS + TAKE + (
                mk.replace("async(@Int.0)", f"async({value})")
                if name == "return" else "") + _fn(
                "go", "@Int", "@Int", form.format(value), public=True)
            verified = pipeline.verify(source, reconcile=True)
            codes = {d.error_code for d in verified.diagnostics}
            assert codes == ({code} if code else set()), (name, value, codes)
            assert _stops(source) == (code is not None), (name, value)


def test_repro_a_clause_binder_of_a_refined_future_is_disclosed() -> None:
    """A handler clause that binds the payload at a refined `Future` narrows
    it, and the run hands the clause a value outside the type."""
    source = POS + _fn(
        "go", "@Int", "@Int",
        "handle[Exn<Future<Int>>] {\n"
        "    throw(@Future<Pos>) -> { await(@Future<Pos>.0) }\n"
        "  } in {\n    throw(async(@Int.0))\n  }", public=True)
    verified = pipeline.verify(source, reconcile=True)
    assert _binds(verified) == [("tier3_unguarded", "E506")]
    assert pipeline.run(source, "go", [-5]).value == -5


def test_an_undecided_value_of_a_future_is_checked_where_it_is_made() -> None:
    """The solver does not decide the value: Tier 3, and the check is in the
    module, at the `async`."""
    source = POS + TAKE + _fn(
        "go", "@Int", "@Int",
        "take(async(string_length(int_to_string(@Int.0)) - 2))", public=True)
    verified = pipeline.verify(source, reconcile=True)
    statuses = [status for status, _code in _binds(verified)]
    assert "tier3" in statuses and "tier3_unguarded" not in statuses, statuses
    assert not {d.error_code for d in verified.diagnostics} & {"E541", "W004"}
    ran = pipeline.run(source, "go", [7])
    assert "Refinement violation in async value" in str(ran.trap)
    assert pipeline.run(source, "go", [777]).value == 1


def test_a_refinement_no_check_reaches_is_disclosed() -> None:
    """A `String`'s refinement at an `async`, as at any store, has no check of
    its own: it is disclosed, and no claim stands without one."""
    source = (
        "type Short = { @String | string_length(@String.0) < 3 };\n\n"
        + _fn("take", "@Future<Short>", "@Int", "1")
        + _fn("go", "@Int", "@Int", "take(async(int_to_string(@Int.0)))",
              public=True))
    verified = pipeline.verify(source, reconcile=True)
    statuses = {status for status, _code in _binds(verified)}
    assert statuses == {"tier3_unguarded"}
    assert not {d.error_code for d in verified.diagnostics} & {"E541", "W004"}
    assert pipeline.run(source, "go", [7]).value == 1


def test_both_walks_see_every_type_argument_of_every_built_in_type() -> None:
    """Every type argument of a built-in type is a position both walks list:
    a value of the type at `Int`, passed where the argument is refined or is
    `Nat`, has a row that names the position, and the row is not a proof."""
    fields = {"Tuple": ("Tuple.0", "Tuple.1"), "Option": ("Some.0",),
              "Result": ("Ok.0", "Err.0")}
    takes = _parameters()
    assert set(takes) <= reserved_type_names() and "Future" in takes
    for name, count in takes.items():
        for at in range(count):
            for narrow in ("Pos", "Nat"):
                have, want = (
                    f"@{name}<" + ", ".join(
                        ty if i == at else "Bool" for i in range(count)) + ">"
                    for ty in ("Int", narrow))
                source = (POS + _fn("take", want, "@Int", "1")
                          + _fn("go", have, "@Int", f"take({have}.0)"))
                verified = pipeline.verify(source)
                step = (fields[name][at] if name in fields
                        else carriers.ARGUMENT_POSITIONS[name][at][0])
                assert any(f"[{step}]" in o.expr_text
                           for o in verified.obligations), (want, step)
                rows = _binds(verified)
                assert "verified" not in {s for s, _c in rows}, (want, rows)


def test_every_built_in_position_has_a_construction() -> None:
    """A position of :data:`carriers.ARGUMENT_POSITIONS` is stored by an array
    literal or by a call of :data:`carriers.CONSTRUCTING_CALLS`, which the
    walks that go into a value written in place read."""
    positions = {(name, index)
                 for name, spec in carriers.ARGUMENT_POSITIONS.items()
                 for _step, index in spec}
    stored = {(call.type_name, index)
              for call in carriers.CONSTRUCTING_CALLS.values()
              for _arg, index, _site in call.stores}
    assert stored == positions - {("Array", 0)}


def test_a_value_built_in_place_is_read_the_way_it_is_built() -> None:
    """A binder at a `Nat` position of a value a built-in call builds has a
    row where the value stored there is an `Int`, and none where it is a
    `Nat` literal: what the call stores, and what its receiver holds."""
    calls = (
        ("Future<Nat>", "async({0})"),
        ("Set<Nat>", "set_add(set_new(), {0})"),
        ("Set<Nat>", "set_add(set_add(set_new(), {0}), 3)"),
        ("Map<Nat, Int>", "map_insert(map_new(), {0}, 1)"),
        ("Map<Int, Nat>", "map_insert(map_new(), 1, {0})"),
        ("Map<Int, Nat>", "map_insert(map_insert(map_new(), 1, {0}), 2, 3)"),
    )
    for ty, call in calls:
        for value, rows in (("3", []), ("@Int.0", [("tier3", "")])):
            built = call.format(value)
            for body in (f"let Tuple<@{ty}, @Int> = Tuple({built}, 1);\n  1",
                         f"match {built} {{ @{ty} -> 1 }}"):
                source = _fn("go", "@Int", "@Int", body, public=True)
                verified = pipeline.verify(source, reconcile=True)
                assert _binds(verified) == rows, (body, _binds(verified))


def test_a_nat_stored_by_an_insert_below_a_refined_alias_keeps_its_check(
        ) -> None:
    """The value inserted has no recorded target, and its component is held to
    the type the insert hands it: a join's leaf, an `async` in it, and a
    component of a `Tuple`."""
    forms = (("Future<Nat>", "async({0})"), ("Option<Nat>", "Some({0})"),
             ("Future<Option<Nat>>", "async(Some({0}))"),
             ("Tuple<Future<Nat>, Int>", "Tuple(async({0}), 0)"))
    for ty, form in forms:
        joined = (f"if @Int.0 == 7 then {{ {form.format('3')} }} "
                  f"else {{ {form.format('@Int.0')} }}")
        for value in (joined, f"Tuple({form.format('@Int.0')}, 0)"):
            held = ty if value is joined else f"Tuple<{ty}, Int>"
            source = f"type Held = {{ @{held} | true }};\n\n" + _fn(
                "go", "@Int", "@Int",
                f"let @Map<Int, Held> = map_insert(map_new(), 1, {value});\n"
                "  map_size(@Map<Int, Held>.0)", public=True)
            verified = pipeline.verify(source, reconcile=True)
            nat = [o.status for o in verified.obligations
                   if o.kind == "nat_bind"]
            assert nat and set(nat) <= {"tier3", "violated"}, (value, nat)
            assert not {d.error_code for d in verified.diagnostics} & {
                "E541", "W004"}, value
            assert _stops(source), value


def test_a_chained_insert_is_decided_at_each_value_it_stores() -> None:
    """The receiver of an insert is a value of the position's type too, so
    what an inner insert stored is put to the solver as the outer one's is."""
    chains = (("Set<Pos>", "set_add(set_add(set_new(), {0}), 3)"),
              ("Map<Pos, Int>",
               "map_insert(map_insert(map_new(), {0}, 1), 3, 1)"),
              ("Map<Int, Future<Pos>>",
               "map_insert(map_insert(map_new(), 1, async({0})), 2, "
               "async(3))"))
    for ty, chain in chains:
        for value, status in (("-5", "violated"), ("5", "verified")):
            source = POS + _fn(
                "go", "@Int", "@Int",
                f"let @{ty} = {chain.format(value)};\n  1", public=True)
            verified = pipeline.verify(source, reconcile=True)
            assert sorted(s for s, _c in _binds(verified)) == sorted(
                [status, "verified"]), (chain, value)


def test_a_construction_a_handle_yields_is_checked_and_not_proved() -> None:
    """The construction descent records nothing inside a `handle`, so what is
    stored there keeps its run-time check, for `async` as for `set_add`."""
    for ty, built in (("Future<Pos>", "async(3)"),
                      ("Set<Pos>", "set_add(set_new(), 3)")):
        source = POS + _fn(
            "go", "@Int", "@Int",
            f"let @{ty} = handle[Exn<Int>] {{\n"
            f"    throw(@Int) -> {{ {built} }}\n"
            f"  }} in {{\n    {built}\n  }};\n  1", public=True)
        verified = pipeline.verify(source, reconcile=True)
        assert [s for s, _c in _binds(verified)] == ["tier3", "tier3"], built
        assert not verified.errors, built
