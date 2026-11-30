"""The queries that ask under a call's range premise (#1928), one cell a site.

A call imports its callee's facts under a guard: what the arguments owe the
parameters.  The guard's range part (an argument's i64 range, a `Nat`'s
`>= 0` inside its type) is required only by a query that asks what a type
states of a value, the ones that pass ``in_range=True`` to
``SmtContext.check_valid``: a callee's postcondition proved from its
parameter's range is not evidence of the argument's.  Each site below has a
program in which the guarded query and the unguarded one answer differently,
so dropping ``in_range=True`` at the site (``False``, ``None``, the keyword
removed) changes a row, a diagnostic or a fix:

- `_check_subtraction_obligation`: the `nat_sub` row, and its `lhs < rhs`
  re-ask over an operand that embeds an opaque shadow;
- `_check_quotient_obligation`: the quotient's `int_overflow` row;
- `_check_nat_binding_obligation_term`: a projected value's `nat_bind` row,
  and its placeholder re-ask;
- `_no_new_trap`: whether a fix may offer a `requires` holding arithmetic;
- `SmtContext._ranges`: a disclosed stand-in still states its ranges.

The callee `c` restates its parameter's range (`@Int.0 <= <max>` or
`@Int.0 >= <min>`), proved from that range; the caller passes an expression
that leaves the range at a boundary, where the run traps.
"""

from __future__ import annotations

import gc
from typing import Any

import pytest
import z3

from tests import pipeline
from vera.smt import AxiomKind, SmtContext
from vera.verifier import ContractVerifier

INT_MAX = 2**63 - 1
INT_MIN = -(2**63)
FILE = "cell.vera"

_MAX = "9223372036854775807"
_MIN = "-9223372036854775807 - 1"


def _callee(ensures: str) -> str:
    return (f"private fn c(@Int -> @Int)\n  requires(true)\n"
            f"  ensures({ensures})\n  effects(pure)\n{{\n  @Int.0\n}}\n\n")


#: `c`'s postcondition, proved from its parameter's range alone.
_BELOW_MAX = _callee(f"@Int.0 <= {_MAX}")
_ABOVE_MIN = _callee(f"@Int.0 >= {_MIN}")

_MKSUB = """\
private fn mksub(@Nat -> @Tuple<Nat, Nat>)
  requires(true)
  ensures(true)
  effects(pure)
{
  Tuple(@Nat.0, @Nat.0)
}

"""

_MKT = """\
private fn mkt(@Int -> @Tuple<Int, Int>)
  requires(true)
  ensures(true)
  effects(pure)
{
  Tuple(@Int.0, @Int.0)
}

"""

#: `mk`'s payload is narrowed from a composite it did not build: no check
#: guards it, so a value read from it is disclosed (#1406's fixture).
_DISCLOSED_MK = """\
type PosNat = { @Nat | @Nat.0 > 0 };

private fn mk(@Float64 -> @Option<PosNat>)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Option<Int> = Some(float_to_int(@Float64.0));
  @Option<Int>.0
}

"""


#: A term holding a stand-in (a random value) whose value is 0: added to a
#: call's argument, the argument's range parts mention a stand-in, and the
#: run is the stand-in-free argument's.
_STAND_IN = " + Random.random_int(0, 10) * 0"


def _k(sig: str, requires: str, body: str, effects: str = "pure") -> str:
    return (f"public fn k({sig})\n  requires({requires})\n  ensures(true)\n"
            f"  effects({effects})\n{{\n{body}\n}}\n")


def _verify(source: str) -> pipeline.Verified:
    verified = pipeline.verify(source, file=FILE)
    assert verified.ran, [d.format() for d in verified.checked.errors]
    return verified


def _rows(verified: pipeline.Verified, kind: str) -> list[tuple[str, str]]:
    return [(o.expr_text, o.status) for o in verified.obligations
            if o.fn_name == "k" and o.kind == kind]


def _trap(source: str, arg: int) -> str:
    ran = pipeline.run(source, "k", [arg], file=FILE)
    assert ran.trap is not None, ran
    return str(ran.trap).lower()


def _codes(verified: pipeline.Verified) -> set[str]:
    return {d.error_code for d in verified.diagnostics}


# =====================================================================
# `_check_subtraction_obligation`: the `nat_sub` row
# =====================================================================


def _subtraction(requires: str, stand_in: str = "") -> str:
    # `9223372036854775806 - @Nat.0` needs `@Nat.0 < <max>`, which `c`'s
    # postcondition states of `@Nat.0 + 1` only where that sum is in range.
    return _BELOW_MAX + _k(
        "@Nat -> @Nat", requires,
        f"  let @Int = c(@Nat.0 + 1{stand_in});\n"
        "  let @Nat = 9223372036854775806;\n"
        "  @Nat.0 - @Nat.1", "<Random>" if stand_in else "pure")


def test_repro_a_nat_sub_row_requires_the_range_premise() -> None:
    """At `@Nat.0 = <max>` the argument `@Nat.0 + 1` overflows and the run
    traps: the `nat_sub` row is not proved from `c`'s postcondition."""
    source = _subtraction("true")
    rows = _rows(_verify(source), "nat_sub")
    assert rows == [("@Nat.0 - @Nat.1", "violated")], rows
    assert "overflow" in _trap(source, INT_MAX)


def test_repro_a_nat_sub_row_over_a_stand_in_argument_keeps_its_guard() -> None:
    """The same attack with a stand-in in the argument: its range parts
    mention the stand-in and were stripped from the guard, so `c`'s
    postcondition proved the row (verified at 57b6e0c6, and at main)."""
    source = _subtraction("true", _STAND_IN)
    rows = _rows(_verify(source), "nat_sub")
    assert rows == [("@Nat.0 - @Nat.1", "violated")], rows
    assert "overflow" in _trap(source, INT_MAX)


def test_a_nat_sub_row_whose_premise_holds_is_proved() -> None:
    rows = _rows(_verify(_subtraction("@Nat.0 < 100")), "nat_sub")
    assert rows == [("@Nat.0 - @Nat.1", "verified")], rows


def _shadowed_subtraction(arm: str) -> str:
    # The operands embed the opaque shadows a non-literal destructure binds,
    # and `@PosNat.0`'s `> 0` is disclosed (#1406), so `lhs >= rhs` is
    # proved only with the disclosed fact.  Where `lhs < rhs` is proved the
    # row reports that disclosure (E534); where it is not, the row is the
    # shadow's plain Tier 3.
    return _BELOW_MAX + _DISCLOSED_MK + _MKSUB + _k(
        "@Float64, @Nat -> @Nat", "@Nat.0 == 1",
        "  let Tuple<@Nat, @Nat> = mksub(@Nat.0);\n"
        "  match mk(@Float64.0) {\n"
        f"    Some(@PosNat) -> {{\n{arm}\n    }},\n"
        "    None -> 0\n"
        "  }")


_SHADOWED_ROW = "@Nat.0 + @PosNat.0 - (@Nat.0 + @Nat.2)"


def test_repro_the_shadow_re_ask_requires_the_range_premise() -> None:
    """`lhs < rhs` is `@PosNat.0 < 1`, which `c`'s postcondition states of
    `@PosNat.0 + <max>` only where that sum is in range: the re-ask is not
    proved, so the row stays the shadow's Tier 3 with no E534."""
    verified = _verify(_shadowed_subtraction(
        f"      let @Int = c(@PosNat.0 + {_MAX});\n"
        f"      {_SHADOWED_ROW}"))
    rows = _rows(verified, "nat_sub")
    assert rows == [(_SHADOWED_ROW, "tier3")], rows
    assert "E534" not in _codes(verified), _codes(verified)


def test_the_shadow_re_ask_asks_lhs_below_rhs() -> None:
    """Under `@PosNat.0 <= 1`, `lhs <= rhs` holds and `lhs < rhs` does not
    (`@PosNat.0 = 1`): the re-ask is the strict one."""
    verified = _verify(_shadowed_subtraction(
        f"      if @PosNat.0 <= 1 then {{ {_SHADOWED_ROW} }} else {{ 0 }}"))
    rows = _rows(verified, "nat_sub")
    assert rows == [(_SHADOWED_ROW, "tier3")], rows
    assert "E534" not in _codes(verified), _codes(verified)


# =====================================================================
# `_check_quotient_obligation`: the quotient's `int_overflow` row
# =====================================================================


def _quotient(requires: str, stand_in: str = "") -> str:
    # `@Int.1 / -1` overflows at `<min>` alone; `c`'s postcondition states
    # `@Int.1 - 1 >= <min>` only where that difference is in range.
    return _ABOVE_MIN + _k(
        "@Int -> @Int", requires,
        f"  let @Int = c(@Int.0 - 1{stand_in});\n  @Int.1 / -1",
        "<Random>" if stand_in else "pure")


def test_repro_a_quotient_row_requires_the_range_premise() -> None:
    source = _quotient("true")
    rows = [r for r in _rows(_verify(source), "int_overflow")
            if r[0] == "@Int.1 / -1"]
    assert rows == [("@Int.1 / -1", "tier3")], rows
    assert "overflow" in _trap(source, INT_MIN)


def test_repro_a_quotient_row_over_a_stand_in_argument_keeps_its_guard(
        ) -> None:
    """Verified at 57b6e0c6 (the stripped range parts left `c`'s
    postcondition unguarded), and at main, which held no guard."""
    source = _quotient("true", _STAND_IN)
    rows = [r for r in _rows(_verify(source), "int_overflow")
            if r[0] == "@Int.1 / -1"]
    assert rows == [("@Int.1 / -1", "tier3")], rows
    assert "overflow" in _trap(source, INT_MIN)


def test_a_quotient_row_whose_premise_holds_is_proved() -> None:
    rows = [r for r in _rows(_verify(_quotient("@Int.0 > -100")),
                             "int_overflow") if r[0] == "@Int.1 / -1"]
    assert rows == [("@Int.1 / -1", "verified")], rows


# =====================================================================
# The violation queries: `_check_overflow_obligation`'s and
# `_check_quotient_obligation`'s second ask
# =====================================================================


def _constant(name: str, value: str) -> str:
    # A callee whose postcondition is a constant: its guard is the range
    # part alone, which the argument below does not meet where it leaves
    # the range.
    return (f"private fn {name}(@Int -> @Int)\n  requires(true)\n"
            f"  ensures(@Int.result == {value})\n  effects(pure)\n{{\n"
            f"  {value}\n}}\n\n")


def test_kills_1928_an_overflow_violation_asks_under_the_range_premise(
        ) -> None:
    """`cm(@Int.0 + 1) + 1`, `cm`'s result `<max>`: the row is not proved
    safe, and it is provably out of range only from `cm`'s postcondition,
    whose guard (the argument `@Int.0 + 1` in range) the violation query
    requires too.  Tier 3, no E528; asked without the range premise
    (`in_range` False, None, or the keyword removed) it is refuted (E528)."""
    source = _constant("cm", _MAX) + _k(
        "@Int -> @Int", "true", "  cm(@Int.0 + 1) + 1")
    verified = _verify(source)
    rows = [r for r in _rows(verified, "int_overflow")
            if r[0] == "cm(@Int.0 + 1) + 1"]
    assert rows == [("cm(@Int.0 + 1) + 1", "tier3")], rows
    assert "E528" not in _codes(verified), _codes(verified)
    assert "overflow" in _trap(source, 0)


def test_kills_1928_a_quotient_violation_asks_under_the_range_premise(
        ) -> None:
    """The quotient's twin: `cn(@Int.0 - 1) / -1`, `cn`'s result `<min>`."""
    source = _constant("cn", _MIN) + _k(
        "@Int -> @Int", "true", "  cn(@Int.0 - 1) / -1")
    verified = _verify(source)
    rows = [r for r in _rows(verified, "int_overflow")
            if r[0] == "cn(@Int.0 - 1) / -1"]
    assert rows == [("cn(@Int.0 - 1) / -1", "tier3")], rows
    assert "E528" not in _codes(verified), _codes(verified)
    assert "overflow" in _trap(source, 0)


# =====================================================================
# `_check_nat_binding_obligation_term`: a projected value's `nat_bind` row
# =====================================================================


def _projected(requires: str, stand_in: str = "") -> str:
    # The destructured component `@Int.1 + <max>` is `>= 0` only where
    # `@Int.1 > <min>`, which `c` states of `@Int.1 - 1` only in range.
    return _ABOVE_MIN + _k(
        "@Int -> @Nat", requires,
        f"  let @Int = c(@Int.0 - 1{stand_in});\n"
        f"  let @Tuple<Int, Int> = Tuple(@Int.1 + {_MAX}, 0);\n"
        "  let Tuple<@Nat, @Int> = @Tuple<Int, Int>.0;\n"
        "  @Nat.0", "<Random>" if stand_in else "pure")


def test_repro_a_projected_nat_bind_row_requires_the_range_premise() -> None:
    source = _projected("true")
    rows = _rows(_verify(source), "nat_bind")
    assert rows == [("@Nat", "violated")], rows
    assert "overflow" in _trap(source, INT_MIN)


def test_repro_a_projected_nat_bind_over_a_stand_in_argument_keeps_its_guard(
        ) -> None:
    """Verified at 57b6e0c6 (the stripped range parts left `c`'s
    postcondition unguarded), and at main, which held no guard."""
    source = _projected("true", _STAND_IN)
    rows = _rows(_verify(source), "nat_bind")
    assert rows == [("@Nat", "violated")], rows
    assert "overflow" in _trap(source, INT_MIN)


def test_a_projected_nat_bind_row_whose_premise_holds_is_proved() -> None:
    rows = _rows(_verify(_projected("@Int.0 > -100")), "nat_bind")
    assert rows == [("@Nat", "verified")], rows


def test_repro_the_placeholder_re_ask_requires_the_range_premise(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """The component `s - s - @Int.0` embeds a destructure's shadow `s`, and
    is negative exactly where `@Int.0 >= 1`, which `c` states of
    `<max> - @Int.0 + 1` only in range: the re-ask `term < 0` is not proved,
    so the refutation is one over a placeholder.  The row is Tier 3 either
    way (a projection is codegen-guarded); the judgement is what the range
    premise decides, so it is read off the method."""
    seen: list[bool] = []
    real = ContractVerifier._refuted_only_over_a_placeholder

    def spy(self: ContractVerifier, *args: Any, **kwargs: Any) -> bool:
        answer = real(self, *args, **kwargs)
        seen.append(answer)
        return answer

    monkeypatch.setattr(
        ContractVerifier, "_refuted_only_over_a_placeholder", spy)
    verified = _verify(_BELOW_MAX + _MKT + _k(
        "@Int -> @Nat", "true",
        f"  let @Int = c({_MAX} - @Int.0 + 1);\n"
        "  let Tuple<@Int, @Int> = mkt(@Int.1);\n"
        "  let @Tuple<Int, Int> = Tuple(@Int.0 - @Int.0 - @Int.3, 0);\n"
        "  let Tuple<@Nat, @Int> = @Tuple<Int, Int>.0;\n"
        "  @Nat.0"))
    rows = _rows(verified, "nat_bind")
    assert rows == [("@Nat", "tier3")], rows
    assert True in seen, seen


def _placeholder_judgements(
        monkeypatch: pytest.MonkeyPatch, source: str) -> list[bool]:
    """`_refuted_only_over_a_placeholder`'s answers for the `nat_bind` rows
    `_check_nat_binding_obligation` asks it of (a `let @Nat` binding)."""
    seen: list[bool] = []
    real = ContractVerifier._refuted_only_over_a_placeholder
    real_site = ContractVerifier._check_nat_binding_obligation
    inside: list[bool] = []

    def spy(self: ContractVerifier, *args: Any, **kwargs: Any) -> bool:
        answer = real(self, *args, **kwargs)
        if inside:
            seen.append(answer)
        return answer

    def site(self: ContractVerifier, *args: Any, **kwargs: Any) -> None:
        inside.append(True)
        try:
            real_site(self, *args, **kwargs)
        finally:
            inside.pop()

    monkeypatch.setattr(
        ContractVerifier, "_refuted_only_over_a_placeholder", spy)
    monkeypatch.setattr(ContractVerifier, "_check_nat_binding_obligation", site)
    rows = _rows(_verify(source), "nat_bind")
    assert rows == [("@Int.0 - @Int.0 - @Int.3", "tier3")], rows
    return seen


def test_kills_1928_a_let_nat_placeholder_re_ask_requires_the_range_premise(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """`let @Nat = s - s - @Int.0`, `s` a destructure's shadow: negative
    exactly where `@Int.0 >= 1`, which `c` states of `<max> - @Int.0 + 1`
    only in range.  The re-ask `value < 0` is not proved under the range
    premise, so the refutation is one over a placeholder (True); asked
    without it, `c`'s postcondition proves it (False)."""
    seen = _placeholder_judgements(monkeypatch, _BELOW_MAX + _MKT + _k(
        "@Int -> @Int", "true",
        f"  let @Int = c({_MAX} - @Int.0 + 1);\n"
        "  let Tuple<@Int, @Int> = mkt(@Int.1);\n"
        "  let @Nat = @Int.0 - @Int.0 - @Int.3;\n"
        "  0"))
    assert seen == [True], seen


def test_kills_1928_a_let_nat_placeholder_re_ask_is_strict(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """Under `requires(@Int.1 >= 0)` the value `s - s - @Int.3` (that
    parameter, after the destructure) is `<= 0` and `< 1`, and not `< 0`
    (at 0): the re-ask is `value < 0`, not proved, so the refutation is one
    over a placeholder."""
    seen = _placeholder_judgements(monkeypatch, _MKT + _k(
        "@Int, @Int -> @Int", "@Int.1 >= 0",
        "  let Tuple<@Int, @Int> = mkt(@Int.0);\n"
        "  let @Nat = @Int.0 - @Int.0 - @Int.3;\n"
        "  0"))
    assert seen == [True], seen


def test_kills_1928_a_let_nat_refuted_for_every_placeholder_value_is_violated(
        ) -> None:
    """`s - s - @Int.3` under `requires(@Int.1 >= 1)` is negative whatever
    the shadow `s`: the re-ask `value < 0` is proved, so the refutation is
    not one over a placeholder, and the row is `violated` (E503)."""
    verified = _verify(_MKT + _k(
        "@Int, @Int -> @Int", "@Int.1 >= 1",
        "  let Tuple<@Int, @Int> = mkt(@Int.0);\n"
        "  let @Nat = @Int.0 - @Int.0 - @Int.3;\n"
        "  0"))
    rows = _rows(verified, "nat_bind")
    assert rows == [("@Int.0 - @Int.0 - @Int.3", "violated")], rows
    assert "E503" in _codes(verified), _codes(verified)


_WRAP = """\
private fn wrap(@Int -> @Option<Int>)
  requires(true)
  ensures(@Option<Int>.result == Some(@Int.0))
  effects(pure)
{
  Some(@Int.0)
}

type NonNeg = { @Int | @Int.0 >= 0 };

"""


def test_kills_1928_a_refined_placeholder_re_ask_omits_the_range_premise(
        ) -> None:
    """A nested refinement's re-ask is a refined binding's: asked without
    the range premise.  The join holds a destructure's shadow, so its
    `wrap(0 - @Int.3)` payload's refutation is re-asked over every shadow
    value; `c` states `@Int.3 >= 1` of `<max> - @Int.3 + 1` unguarded by
    its range, so the payload `0 - @Int.3` is negative and the row is
    `violated` (E505).  Asked under the range premise it is not proved,
    and the row would be the placeholder's E506."""
    verified = _verify(_BELOW_MAX + _MKT + _WRAP + _k(
        "@Int -> @Int", "true",
        f"  let @Int = c({_MAX} - @Int.0 + 1);\n"
        "  let Tuple<@Int, @Int> = mkt(@Int.1);\n"
        "  let @Option<NonNeg> = if @Int.3 > 1000 then {\n"
        "    Some(@Int.0 - @Int.0 - @Int.3)\n"
        "  } else {\n"
        "    wrap(0 - @Int.3)\n"
        "  };\n"
        "  0"))
    rows = _rows(verified, "refine_bind")
    assert ("wrap(0 - @Int.3) [Some.0]", "violated") in rows, rows
    assert "E506" not in _codes(verified), _codes(verified)


# =====================================================================
# `_no_new_trap`: a fix's `requires` traps on no new input
# =====================================================================


def _divides(requires: str, callee: str = "") -> str:
    return callee + _k(
        "@Int -> @Int", requires,
        "  if @Int.0 < 100 then {\n    10 / (@Int.0 + 1)\n"
        "  } else {\n    0\n  }")


def _e526_fix(verified: pipeline.Verified) -> str:
    fixes = [d.fix or "" for d in verified.diagnostics
             if d.error_code == "E526"]
    assert len(fixes) == 1, _codes(verified)
    return fixes[0]


def test_repro_a_fix_clause_is_not_kept_in_range_by_a_callee() -> None:
    """`requires(@Int.0 + 1 != 0)` evaluates `@Int.0 + 1` at the entry,
    where `<max>` overflows; `c(@Int.0 + 1)`'s postcondition in the entry's
    `requires` states it in range only where it is.  The clause is not
    offered; the counterexample's is."""
    fix = _e526_fix(_verify(_divides(
        f"c(@Int.0 + 1) >= {_MIN}", _BELOW_MAX)))
    assert "requires(@Int.0 + 1 != 0)" not in fix, fix
    assert "requires(@Int.0 >= 0)" in fix, fix


def test_a_fix_clause_the_entry_keeps_in_range_is_offered() -> None:
    """Off the site's path (`@Int.0 >= 100`) the entry's `@Int.0 < 1000`
    keeps `@Int.0 + 1` in range: the site's own clause is offered."""
    fix = _e526_fix(_verify(_divides("@Int.0 < 1000")))
    assert "requires(@Int.0 + 1 != 0)" in fix, fix


# =====================================================================
# `SmtContext._ranges`: a disclosed stand-in states its ranges
# =====================================================================


def test_repro_a_disclosed_stand_in_states_its_range() -> None:
    """`float_to_int(..)` has no term, and its argument reads `mk`'s
    disclosed payload, so its stand-in is disclosed: what its type states
    beyond its base and ranges is withheld.  Its `Int` range is stated, and
    is the only fact that proves `@Int.result <= <max>`."""
    verified = _verify(_DISCLOSED_MK + (
        "public fn k(@Float64 -> @Int)\n  requires(true)\n"
        f"  ensures(@Int.result <= {_MAX})\n  effects(pure)\n{{\n"
        "  float_to_int(match mk(@Float64.0) {\n"
        "    Some(@PosNat) -> @Float64.0,\n    None -> 0.0\n  })\n}\n"))
    rows = _rows(verified, "ensures")
    assert rows == [(f"@Int.result <= {_MAX}", "verified")], rows
    assert "E534" not in _codes(verified), _codes(verified)


# =====================================================================
# `SmtContext.tag_axiom`: a tagged axiom's id is held while the context lives
# =====================================================================


def test_kills_1928_a_tagged_axioms_id_is_not_handed_to_a_later_term() -> None:
    """The tag is keyed by the ast id, and Z3 recycles the id of a term
    nothing holds.  The context holds the tagged term, so once every other
    reference is gone a fresh term never takes its id and is never read as
    a tagged axiom (without the holder, the fourth fresh term took it)."""
    smt = SmtContext()
    i = z3.Int("tagged_i")
    axiom = z3.ForAll([i], z3.Implies(i > 0, i >= 1))
    smt.tag_axiom(axiom, AxiomKind.ELEMENT, "tagged")
    noted = axiom.get_id()
    del axiom
    gc.collect()
    for n in range(200):
        term = z3.Int(f"fresh_{n}") + n
        assert term.get_id() != noted, (n, term)
        assert smt.registered_axiom(term) is None, (n, term)


# =====================================================================
# `_declared_type_facts`: a nested stand-in, and a disclosed parameter
# =====================================================================


def test_kills_1928_a_payload_stand_in_leaves_its_parameter_unrefutable() -> None:
    """`U`'s predicate has no term (`int_to_float`), so the payload's fact
    holds a stand-in and the parameter is registered as one no refutation
    may rest on, though its head holds none.  Every `U` is positive, so
    `@Int.result > 0` is true: the solver's `0` is a value the type forbids,
    and the row is undecided (E522), never violated."""
    verified = _verify(
        "type U = { @Int | int_to_float(@Int.0) > 0.0 };\n\n"
        "public data UBox {\n  UBox(U)\n}\n\n"
        "public fn k(@UBox -> @Int)\n  requires(true)\n"
        "  ensures(@Int.result > 0)\n  effects(pure)\n{\n"
        "  match @UBox.0 {\n    UBox(@U) -> @U.0\n  }\n}\n")
    assert _rows(verified, "ensures") == [("@Int.result > 0", "tier3")], (
        _rows(verified, "ensures"))
    assert "E500" not in _codes(verified), _codes(verified)


def _disclose_parameters(monkeypatch: pytest.MonkeyPatch, prefix: str) -> None:
    """Each parameter whose slot name starts with *prefix* is declared as a
    disclosed value: the condition `_declared_type_facts` asks the gate
    about, which a parameter meets where it acquires a disclosed site
    through cross-module widening, and which no single-module program
    meets."""
    declare = ContractVerifier._declare_value

    def disclosed(self: Any, smt: Any, name: str, *args: Any,
                  **kwargs: Any) -> Any:
        var = declare(self, smt, name, *args, **kwargs)
        if name.startswith(prefix) and z3.is_expr(var):
            smt._disclosed_terms.append(var)
        return var

    monkeypatch.setattr(ContractVerifier, "_declare_value", disclosed)


def _first_element(ty: str, ensures: str, body: str) -> str:
    return (("type Pos = { @Int | @Int.0 > 0 };\n\n" if "Pos" in ty else "")
            + f"public fn k(@Array<{ty}> -> @Int)\n"
            f"  requires(array_length(@Array<{ty}>.0) > 0)\n"
            f"  ensures({ensures})\n  effects(pure)\n{{\n  {body}\n}}\n")


def test_kills_1928_a_disclosed_parameter_withholds_its_nested_refinements(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The element refinement of a disclosed `@Array<Pos>` is withheld, so
    `@Int.result > 0` is not proved at Tier 1 (E534 on the second
    attempt)."""
    _disclose_parameters(monkeypatch, "@Array<")
    verified = _verify(_first_element(
        "Pos", "@Int.result > 0", "@Array<Pos>.0[0]"))
    assert _rows(verified, "ensures") == [("@Int.result > 0", "tier3")], (
        _rows(verified, "ensures"))


def test_kills_1928_a_disclosed_parameter_withholds_its_type_invariant(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """What `@Array<Nat>` states of its elements (`>= 0`) is withheld for a
    disclosed parameter, so `@Int.result >= 0` is not proved at Tier 1."""
    _disclose_parameters(monkeypatch, "@Array<")
    verified = _verify(_first_element(
        "Nat", "@Int.result >= 0", "nat_to_int(@Array<Nat>.0[0])"))
    assert _rows(verified, "ensures") == [("@Int.result >= 0", "tier3")], (
        _rows(verified, "ensures"))


# =====================================================================
# `_call_binding_facts` and `_component_type`: a component's held ranges
# =====================================================================


_BOX_CALL = (
    "public data Box {\n  Box(Nat)\n}\n\n"
    "private fn g(@Nat -> @Int)\n  requires(true)\n  ensures(true)\n"
    "  effects(pure)\n{\n  nat_to_int(@Nat.0)\n}\n\n"
    "public fn k(@Box -> @Int)\n  requires(true)\n  ensures(true)\n"
    "  effects(pure)\n{\n  match @Box.0 {\n    Box(@Nat) -> g(@Nat.0)\n  }\n}\n")


def _guard_ranges(monkeypatch: pytest.MonkeyPatch) -> list[list[str]]:
    """Record, unchanged, the range parts each call's guard keeps."""
    seen: list[list[str]] = []
    binding = ContractVerifier._call_binding_facts

    def recorded(self: Any, *args: Any, **kwargs: Any) -> Any:
        facts, ranges = binding(self, *args, **kwargs)
        seen.append([str(f) for f in ranges])
        return facts, ranges

    monkeypatch.setattr(ContractVerifier, "_call_binding_facts", recorded)
    return seen


def test_kills_1928_a_disclosed_component_keeps_its_range_in_the_guard(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """`g(@Nat.0)` passes a component of `@Box.0`; with the parameter
    disclosed, what its premise states of the component is not
    established, so the component's `<= max` is not held and stays in
    the call's guard."""
    _disclose_parameters(monkeypatch, "@Box")
    seen = _guard_ranges(monkeypatch)
    _verify(_BOX_CALL)
    assert seen, seen
    assert all(r == [f"Box$Box_0(@Box.0) <= {_MAX}"] for r in seen), seen


def _unreadable(monkeypatch: pytest.MonkeyPatch, ctor: str) -> None:
    """`_payload_field_types` answers None for *ctor*: what it documents
    for a constructor whose field types do not resolve at the
    instantiation in hand, which no program measured meets."""
    fields = ContractVerifier._payload_field_types

    def unread(self: Any, name: str, *args: Any, **kwargs: Any) -> Any:
        if name == ctor:
            return None
        return fields(self, name, *args, **kwargs)

    monkeypatch.setattr(ContractVerifier, "_payload_field_types", unread)


def test_kills_1928_an_unread_component_type_holds_no_range(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """With `Box`'s field types unread, `@Nat.0` has no component type: no
    range is held for it, and the call's guard keeps its `<= max`."""
    _unreadable(monkeypatch, "Box$Box")
    seen = _guard_ranges(monkeypatch)
    _verify(_BOX_CALL)
    assert seen, seen
    assert all(r == [f"Box$Box_0(@Box.0) <= {_MAX}"] for r in seen), seen


def test_kills_1928_an_unread_constructor_is_skipped_and_the_rest_read(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """With `A`'s field types unread, `_invariant_at` states nothing of
    `A`'s field and still states `B`'s, the constructor after it."""
    _unreadable(monkeypatch, "Two$A")
    stated: list[list[str]] = []
    declared = ContractVerifier._declared_type_facts

    def recorded(self: Any, smt: Any, ty: Any, var: Any) -> Any:
        facts = declared(self, smt, ty, var)
        if str(var) == "@Two.0":
            stated.append([str(f) for f in facts])
        return facts

    monkeypatch.setattr(ContractVerifier, "_declared_type_facts", recorded)
    _verify("public data Two {\n  None2,\n  A(Nat),\n  B(Nat)\n}\n\n"
            "public fn k(@Two -> @Int)\n  requires(true)\n  ensures(true)\n"
            "  effects(pure)\n{\n  0\n}\n")
    assert stated, stated
    for facts in stated:
        assert not any("Two$A_0" in f for f in facts), facts
        assert sum("Two$B_0(@Two.0)" in f for f in facts) == 2, facts


# =====================================================================
# `_element_instances`: a node that is no application is skipped
# =====================================================================


def test_kills_1928_the_element_instance_walk_skips_a_quantifier() -> None:
    """The kept premises are documented quantifier-free; one that is not
    is skipped whole, so an index term under its binder yields no
    instance and the ground `index(a, 3)` yields one."""
    index = z3.Function("index", z3.IntSort(), z3.IntSort(), z3.IntSort())
    a, i, j = z3.Ints("a i j")
    axiom = z3.ForAll([i], index(a, i) >= 0)
    ground = [index(a, z3.IntVal(3)) > 1, z3.ForAll([j], index(a, j + 1) > 0)]
    instances = ContractVerifier._element_instances([(axiom, "index")], ground)
    assert [str(t) for t in instances] == ["index(a, 3) >= 0"], instances


# =====================================================================
# `_type_invariant`: a stand-in's element range is tagged for the screen
# =====================================================================


def test_kills_1928_a_stand_in_element_range_keeps_an_undecided_slice_inside(
) -> None:
    """The closure's `Array<Nat>` result is a stand-in, which carries its
    type's element range through `_type_invariant_hook` as a fact of its
    own.  The recursive measure's rank axioms leave the premise screen's
    stage 1 undecided; tagged `ELEMENT`, the range is instantiated by
    stage 2 and the slice stays inside the fragment (Tier 1).  Untagged it
    is a foreign quantifier, and every row is withheld (E540)."""
    verified = _verify(
        "private data List<T> {\n  Nil,\n  Cons(T, List<T>)\n}\n\n"
        "public fn k(@List<Int>, @Int -> @Nat)\n  requires(@Int.0 > 0)\n"
        "  ensures(@Nat.result >= 0)\n  decreases(@List<Int>.0)\n"
        "  effects(pure)\n{\n"
        "  let @Array<Nat> = apply_fn(fn(@Unit -> @Array<Nat>) effects(pure)"
        " { [1, 2, 3] }, ());\n"
        "  match @List<Int>.0 {\n    Nil -> 0,\n"
        "    Cons(@Int, @List<Int>) -> if nat_to_int(@Array<Nat>.0[0]) < 0"
        " then {\n      5\n    } else {\n      1 + k(@List<Int>.0, @Int.1)\n"
        "    }\n  }\n}\n")
    assert "E540" not in _codes(verified), _codes(verified)
    assert _rows(verified, "ensures") == [("@Nat.result >= 0", "verified")], (
        _rows(verified, "ensures"))


def test_kills_1928_the_never_check_keeps_the_range_premise() -> None:
    """`let @Nat = @Int.1 + <stand-in> - <max>`: the refutation rests on the
    stand-in, so the row asks whether the value can never be a `Nat`.  That
    question is a range one too: `c`'s postcondition (`@Int.0 + 1 <= <max>`)
    holds only where its argument is in range, and with that premise the
    value can be one (at `@Int.0 = <max>`), so the row is Tier 3.  Asked
    without the range premise, `c`'s fact is unguarded, the value is never a
    `Nat`, and the row is a false E503 resting on a fact the callee's
    parameter range alone proved."""
    verified = _verify(_BELOW_MAX + _k(
        "@Int -> @Int", "true",
        f"  let @Int = c(@Int.0 + 1);\n"
        f"  let @Nat = @Int.1{_STAND_IN} - {_MAX};\n  0", "<Random>"))
    assert _rows(verified, "nat_bind") == [
        (f"@Int.1 + Random.random_int(0, 10) * 0 - {_MAX}", "tier3")], (
        _rows(verified, "nat_bind"))
    assert "E503" not in _codes(verified), _codes(verified)


# =====================================================================
# `head_facts`: an unrefined value's head states nothing
# =====================================================================


def _stated_of(monkeypatch: pytest.MonkeyPatch, name: str) -> list[list[str]]:
    """Record, unchanged, what `_declared_type_facts` states of *name*."""
    stated: list[list[str]] = []
    declared = ContractVerifier._declared_type_facts

    def recorded(self: Any, smt: Any, ty: Any, var: Any) -> Any:
        facts = declared(self, smt, ty, var)
        if str(var) == name:
            stated.append([str(f) for f in facts])
        return facts

    monkeypatch.setattr(ContractVerifier, "_declared_type_facts", recorded)
    return stated


_NAT_K = ("public fn k(@Nat -> @Int)\n  requires(true)\n  ensures(true)\n"
          "  effects(pure)\n{\n  nat_to_int(@Nat.0)\n}\n")


def test_a_nat_parameter_states_its_range(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The control for the cell below: with no disclosure, the gate
    establishes what `Nat` states, and the parameter's premise holds it."""
    stated = _stated_of(monkeypatch, "@Nat.0")
    _verify(_NAT_K)
    assert stated == [["@Nat.0 >= 0", f"@Nat.0 <= {_MAX}"]], stated


def test_kills_1928_a_disclosed_nat_parameter_states_nothing_by_its_head(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """An unrefined `@Nat` carries nothing in its head: its `>= 0` comes
    from the type's walk, through the gate, which withholds it for a
    disclosed parameter.  A head that stated the base's `>= 0` would hand
    it past the gate."""
    _disclose_parameters(monkeypatch, "@Nat")
    stated = _stated_of(monkeypatch, "@Nat.0")
    _verify(_NAT_K)
    assert stated, stated
    assert all(facts == [] for facts in stated), stated


# =====================================================================
# `_verify_fn_contracts` and `_call_binding_facts`: the held premises
# =====================================================================


def _guard_parts(monkeypatch: pytest.MonkeyPatch) -> list[list[str]]:
    """Record, unchanged, every part each call's guard keeps."""
    seen: list[list[str]] = []
    binding = ContractVerifier._call_binding_facts

    def recorded(self: Any, *args: Any, **kwargs: Any) -> Any:
        facts, ranges = binding(self, *args, **kwargs)
        seen.append([str(f) for f in (*facts, *ranges)])
        return facts, ranges

    monkeypatch.setattr(ContractVerifier, "_call_binding_facts", recorded)
    return seen


def test_kills_1928_a_parameter_passed_on_leaves_no_guard_part(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """`g(@Nat.0)` passes `k`'s own `@Nat` parameter to a `@Nat`
    parameter: every part of the guard (`>= 0`, `<= max`) is one of `k`'s
    standing premises, so the guard keeps none of them."""
    seen = _guard_parts(monkeypatch)
    _verify(
        "private fn g(@Nat -> @Int)\n  requires(true)\n  ensures(true)\n"
        "  effects(pure)\n{\n  nat_to_int(@Nat.0)\n}\n\n"
        "public fn k(@Nat -> @Int)\n  requires(true)\n  ensures(true)\n"
        "  effects(pure)\n{\n  g(@Nat.0)\n}\n")
    assert seen, seen
    assert all(parts == [] for parts in seen), seen


def test_kills_1928_a_call_guard_tags_no_element_range(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A call's guard stands under an implication, so the element range of
    `g`'s `@Array<Nat>` it builds over the argument is not tagged
    `ELEMENT` for the premise screen."""
    inside = [False]
    tagged: list[str] = []
    calls: list[int] = []
    binding = ContractVerifier._call_binding_facts
    tag = SmtContext.tag_axiom

    def recorded(self: Any, *args: Any, **kwargs: Any) -> Any:
        inside[0] = True
        calls.append(1)
        try:
            return binding(self, *args, **kwargs)
        finally:
            inside[0] = False

    def tagging(self: Any, fact: Any, *args: Any, **kwargs: Any) -> Any:
        if inside[0]:
            tagged.append(str(fact))
        return tag(self, fact, *args, **kwargs)

    monkeypatch.setattr(ContractVerifier, "_call_binding_facts", recorded)
    monkeypatch.setattr(SmtContext, "tag_axiom", tagging)
    _verify(
        "private fn g(@Array<Nat> -> @Int)\n  requires(true)\n"
        "  ensures(true)\n  effects(pure)\n{\n  0\n}\n\n"
        "public fn k(@Array<Nat> -> @Int)\n  requires(true)\n"
        "  ensures(true)\n  effects(pure)\n{\n  g(@Array<Nat>.0)\n}\n")
    assert calls, calls
    assert tagged == [], tagged
