"""The differential for #2158 across the call: no caller's verdict reads its
callee's body.

A function is verified against its callees' signatures and contracts, never
their bodies, and `vera/obligations/cache.py` leaves the bodies out of a
caller's key on that ground.  Where a verdict reads one all the same, a warm
session replays the verdict the old body gave.

Each cell is a program of `tests/test_held_predicates_2158.py` in which `f`
calls `g`.  Only the body of `g` is edited, through `BODIES`, and one warm
session's obligations and diagnostics after each edit are a cold session's.
"""
from __future__ import annotations

import pytest

from tests.module_fixture_helpers import resolved_module
from tests.test_held_predicates_2158 import (
    BASES, CLAUSES, FORMS, PREDICATES, fn, program_of)
from vera.obligations.session import SessionVerifyResult, VerificationSession

pytestmark = pytest.mark.matrix(decides=[
    "vera/obligations/cache.py", "vera/obligations/session.py",
    "vera/obligations/table.py", "vera/verifier.py", "vera/smt.py"])

#: What `g` does in turn: hand back what it is given, throw, return a value of
#: its own, and hand on another function's result.
BODIES = ("given", "throw", "own", "handed on")

#: A call in a clause is pure, so there `g` cannot throw.
PURE = tuple(body for body in BODIES if body != "throw")

POSITIONS = ("result", "by the program's path", *CLAUSES)


def program(base: str, form: str, position: str, predicate: str,
            body: str) -> str:
    """The program with *body* in `g`.  `g` stands on the lines it stood on,
    so nothing else moves."""
    of = BASES[base]
    pure = position in CLAUSES
    row = " ".join(e for e in (of.row, "" if pure else "Exn<Int>") if e)
    effects = f"<{row.replace(' ', ', ')}>" if row else "pure"
    source = program_of(base, form, position, predicate, "@Key.0 == 3")
    given = of.value if of.erased else "@W.0"
    of_row = f"<{of.row}>" if of.row else "pure"
    old = fn("fn g(@W -> @D)", given,
             effects=of_row if of.erased else "pure")
    assert source.count(old) == 1
    written = {"given": given, "throw": "throw(1)", "own": of.value,
               "handed on": f"other({'bring(())' if of.erased else '@W.0'})"}
    source = source.replace(
        old, fn("fn g(@W -> @D)", written[body], effects=effects)
        + fn("fn other(@W -> @D)", given,
             effects=of_row if of.erased else "pure"))
    if not pure:
        # `f` and `go` call `g`, and take its effect.
        head, tail = source.split("private fn f(")
        source = head + "private fn f(" + tail.replace(
            f"effects({of_row})", f"effects({effects})")
    return source


def told(result: SessionVerifyResult) -> list[object]:
    """What a session says of a program."""
    return [*((o.owner, o.fn_name, o.kind, o.line, o.column, o.status,
               o.error_code, o.counterexample) for o in result.obligations),
            *((d.error_code, d.severity, d.location.line, d.description)
              for d in result.diagnostics)]


def cold(source: str) -> list[object]:
    return told(VerificationSession().verify_source(source))


CELLS = [(base, form, position, predicate)
         for base in BASES for form in FORMS for position in POSITIONS
         # One that is true of every value decides nothing.
         for predicate in PREDICATES if predicate != "true"]


@pytest.mark.parametrize(("base", "form", "position", "predicate"), CELLS)
def test_an_edit_to_a_callees_body_leaves_warm_and_cold_agreeing(
    base: str, form: str, position: str, predicate: str,
) -> None:
    warm = VerificationSession()
    first, *edits = PURE if position in CLAUSES else BODIES
    warm.verify_source(program(base, form, position, predicate, first))
    for body in edits:
        source = program(base, form, position, predicate, body)
        assert told(warm.verify_source(source)) == cold(source), body


# =====================================================================
# The replays that were stale
# =====================================================================

VALUES = {"Byte": "if @Int.0 > 5 then { throw(1) } else { 7 }",
          "F": "fn(@Int -> @Int) effects(pure) { @Int.0 }"}


def _calls_mk(base: str, body: str) -> str:
    return ("type F = fn(Int -> Int) effects(pure);\n\n"
            f"type D = {{ @{base} | false }};\n\n") + fn(
        "fn f(@Int -> @String)", 'let @D = mk(@Int.0);\n  "abcdef"',
        ensures="string_length(@String.result) < 3", effects="<Exn<Int>>",
        visibility="public ") + fn(
        "fn mk(@Int -> @D)", body, effects="<Exn<Int>>")


def _stale(base: str, before: str, after: str) -> None:
    warm = VerificationSession()
    warm.verify_source(_calls_mk(base, before))
    edited = _calls_mk(base, after)
    assert told(warm.verify_source(edited)) == cold(edited)
    # `f` is replayed: the two agree because its verdict is one verdict.
    stats = warm.last_run_stats
    assert (stats.replayed_fns, stats.verified_fns) == (1, 1)


def test_repro_2158_a_byte_result_becomes_a_throw() -> None:
    _stale("Byte", VALUES["Byte"], "throw(@Int.0)")


def test_repro_2158_a_throw_becomes_a_byte_result() -> None:
    _stale("Byte", "throw(@Int.0)", VALUES["Byte"])


def test_repro_2158_a_function_result_becomes_a_throw() -> None:
    _stale("F", VALUES["F"], "throw(@Int.0)")


def test_repro_2158_a_throw_becomes_a_function_result() -> None:
    _stale("F", "throw(@Int.0)", VALUES["F"])


def test_repro_2158_an_edit_to_an_imported_body() -> None:
    """The import's source is in the key of every function, so the caller is
    verified again and says what it said."""
    source = ("import lib(mk);\n\ntype D = { @Byte | false };\n\n" + fn(
        "fn f(@Int -> @String)", 'let @D = mk(@Int.0);\n  "abcdef"',
        ensures="string_length(@String.result) < 3", effects="<Exn<Int>>",
        visibility="public "))
    warm = VerificationSession()
    for body in (VALUES["Byte"], "throw(@Int.0)", VALUES["Byte"]):
        library = [resolved_module(("lib",), (
            "type D = { @Byte | false };\n\n" + fn(
                "fn mk(@Int -> @D)", body, effects="<Exn<Int>>",
                visibility="public ")))]
        after = told(warm.verify_source(source, resolved_modules=library))
        assert after == told(VerificationSession().verify_source(
            source, resolved_modules=library))
        assert ("ensures", "tier3_unguarded") in [
            o[2:3] + o[5:6] for o in after if isinstance(o, tuple)
            and len(o) == 8]
