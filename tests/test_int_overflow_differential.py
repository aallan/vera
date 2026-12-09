"""Verifier<->codegen classification differential for #798 (Stage 3, RISK 6/7).

The soundness contract: the codegen integer-overflow guard must fire at
*exactly* the sites the verifier emits an ``int_overflow`` obligation for, and
classify each site's operand type (``@Int`` i64 vs ``@Nat`` u64) *identically*
— otherwise a Tier-1-clean program traps spuriously, or (worse) a wrapping op
slips through unguarded.

A green per-combo unit suite can hide a desync between the verifier's
``_overflow_int_type`` (which reads the checker's *resolved* type) and the
codegen ``_overflow_codegen_type`` (which the pre-fix design re-derived from the
AST, mis-classifying a literal-left ``@Int`` operand as ``@Nat``).  This is the
required differential (project cross-component-soundness rule): for a corpus
exercising all five combos *and* the literal-left ambiguity, assert the
verifier's per-site (gated) classification equals the codegen's, site for site.

Both sides are driven by the SAME ``ast.span_key`` so the comparison is exact.
"""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from tests import pipeline
from tests.corpus_helpers import parseable
from vera import ast
from vera.checker import typecheck_with_artifacts
from vera.obligations.table import ObligationTable
from vera.obligations.table import build as build_table
from vera.typed import build as build_typed
from vera.parser import parse_to_ast
from vera.verifier import ContractVerifier

REPO_ROOT = Path(__file__).parent.parent
EXAMPLES_DIR = REPO_ROOT / "examples"
CONFORMANCE_DIR = REPO_ROOT / "tests" / "conformance"


def _corpus_files() -> list[Path]:
    """Examples + every verify/run-level conformance program, plus imported
    library modules swept *standalone*.

    A cross-module *consumer* (e.g. ``ch07_cross_module_contracts.vera``) cannot
    be swept in place: the verifier obligates arithmetic per-module, so an
    imported site reads as unobligated in the consumer's verification while the
    codegen guards the imported body it inlines — a category mismatch, not a
    desync (verifier ``None`` vs codegen ``Int``).  Instead we sweep the
    imported ``*_lib.vera`` modules on their own, where they typecheck cleanly
    and their sites ARE in lockstep, so cross-module arithmetic is still covered
    without that false positive (CR #809).
    """
    manifest = json.loads(
        (CONFORMANCE_DIR / "manifest.json").read_text(encoding="utf-8"),
    )
    conformance = [
        CONFORMANCE_DIR / entry["file"]
        for entry in manifest
        if entry["level"] in ("verify", "run")
    ]
    lib_modules = [
        CONFORMANCE_DIR / entry["file"]
        for entry in manifest
        if entry["level"] == "check" and entry["file"].endswith("_lib.vera")
    ]
    return parseable(sorted(EXAMPLES_DIR.glob("*.vera"))
                     + sorted(conformance) + sorted(lib_modules))


def _binary_sites(program: ast.Program) -> list[ast.BinaryExpr]:
    """Every ``+`` / ``-`` / ``*`` BinaryExpr node, in source order."""
    sites: list[ast.BinaryExpr] = []

    def walk(node: object) -> None:
        if isinstance(node, ast.BinaryExpr) and node.op in (
            ast.BinOp.ADD, ast.BinOp.SUB, ast.BinOp.MUL,
        ):
            sites.append(node)
        if isinstance(node, ast.Node):
            for v in vars(node).values():
                walk(v)
        elif isinstance(node, (list, tuple)):
            for item in node:
                walk(item)

    walk(program)
    return sites


def _verifier_gated_type(verifier: ContractVerifier, site: ast.BinaryExpr):
    """The type the verifier *obligates* this site at, mirroring the gate in
    ``_discharge_operation_rows``: classification is on the operands'
    common (coerced) type (#798 — not one operand's self-type, which a literal
    skews, nor the narrowed result), and ``@Nat`` SUB is excluded (nat_sub)."""
    ovf = verifier._overflow_arith_type(site)
    if ovf is None:
        return None
    if site.op == ast.BinOp.SUB and ovf == "Nat":
        return None
    return ovf


def _codegen_gated_type(table: ObligationTable, site: ast.BinaryExpr):
    """Whether code generation guards *site*: the obligation table lists an
    `int_overflow` row there with a check (#1695), the one decision
    `_translate_binary` reads.  The guard's sequence is the signed one for
    an `@Int` and a `@Nat` alike (a `@Nat` is the non-negative half of the
    same i64), so what the two sides must agree on is the SITE, which the
    verifier's gated type names when it is not ``None``.  A site inside a
    `State` clause's body has its rows in the clause's evaluation, one per
    operation call the clause is inlined at, so every evaluation is read."""
    rows = table.rows_of(site, "int_overflow", (), None)
    return "guarded" if any(row.guard.check for row in rows) else None


def _verifier_guards(verifier: ContractVerifier, site: ast.BinaryExpr):
    """The verifier's gate, as a site answer, for the comparison."""
    return "guarded" if _verifier_gated_type(verifier, site) else None


def _assert_in_lockstep(source: str) -> None:
    checked = pipeline.check(source)
    program = checked.program  # raises the parse or transform error
    errors = checked.errors
    assert not errors, f"typecheck errors: {[d.description for d in errors]}"
    arts = checked.artifacts

    typed = build_typed(program, [], arts)
    verifier = ContractVerifier(typed, source=source)
    table = build_table(typed)

    sites = _binary_sites(program)
    assert sites, "corpus program has no +/-/* sites"
    mismatches = []
    for site in sites:
        v = _verifier_guards(verifier, site)
        c = _codegen_gated_type(table, site)
        if v != c:
            key = ast.span_key(site)
            mismatches.append((key, site.op.name, v, c))
    assert not mismatches, (
        "verifier<->codegen overflow classification desync "
        "(span, op, verifier_type, codegen_type): " + repr(mismatches)
    )


# Corpus: all five combos, plus the literal-left ambiguity (RISK 6) in both
# Int and Nat context, plus mixed slot/literal orderings and nested arithmetic.
_CORPUS = {
    "int_add_slots": """
public fn f(@Int, @Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.1 + @Int.0 }
""",
    "int_sub_slots": """
public fn f(@Int, @Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.1 - @Int.0 }
""",
    "int_mul_slots": """
public fn f(@Int, @Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.1 * @Int.0 }
""",
    "nat_add_slots": """
public fn f(@Nat, @Nat -> @Nat)
  requires(true) ensures(true) effects(pure)
{ @Nat.1 + @Nat.0 }
""",
    "nat_mul_slots": """
public fn f(@Nat, @Nat -> @Nat)
  requires(true) ensures(true) effects(pure)
{ @Nat.1 * @Nat.0 }
""",
    "nat_sub_excluded": """
public fn f(@Nat, @Nat -> @Nat)
  requires(@Nat.1 >= @Nat.0) ensures(true) effects(pure)
{ @Nat.1 - @Nat.0 }
""",
    # RISK 6: a literal LEFT operand whose resolved type is Int.  The AST-only
    # classifier would call `5` (a non-negative IntLit) @Nat → wrong (u64)
    # range; the resolved-type lookup must keep it @Int in both sides.
    "int_literal_left_add": """
public fn f(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ 5 + @Int.0 }
""",
    "int_literal_left_sub": """
public fn f(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ 5 - @Int.0 }
""",
    "int_literal_left_mul": """
public fn f(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ 5 * @Int.0 }
""",
    # The same literal-left shape but in @Nat context — must stay @Nat.
    "nat_literal_left_add": """
public fn f(@Nat -> @Nat)
  requires(true) ensures(true) effects(pure)
{ 5 + @Nat.0 }
""",
    "nat_literal_left_mul": """
public fn f(@Nat -> @Nat)
  requires(true) ensures(true) effects(pure)
{ 5 * @Nat.0 }
""",
    # Nested arithmetic — every subexpression site must match.
    "int_nested": """
public fn f(@Int, @Int, @Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.2 * @Int.1 + @Int.0 - 7 }
""",
    "nat_nested": """
public fn f(@Nat, @Nat -> @Nat)
  requires(true) ensures(true) effects(pure)
{ @Nat.1 * @Nat.0 + 3 }
""",
    # RISK 7: an @Int add narrowed into a @Nat return slot.  The result resolves
    # to @Nat, but the addition runs at i64 — both sides must classify the
    # operands' common type (@Int), not the narrowed result type.  This drives
    # the narrowed shape through the parametrised codegen<->verifier lockstep,
    # complementing test_narrowed_result_classified_* which pins only the
    # verifier side (CR #809).
    "int_narrowed_into_nat": """
public fn f(@Int -> @Nat)
  requires(@Int.0 >= 0) ensures(true) effects(pure)
{ @Int.0 + 1 }
""",
    # Float arithmetic must be classified None on both sides (not guarded).
    "float_not_guarded": """
public fn f(@Float64, @Float64 -> @Float64)
  requires(true) ensures(true) effects(pure)
{ @Float64.1 + @Float64.0 }
""",
}


class TestVerifierCodegenOverflowDifferential798:
    @pytest.mark.parametrize("name", sorted(_CORPUS))
    def test_classification_in_lockstep(self, name: str) -> None:
        _assert_in_lockstep(_CORPUS[name])

    def test_literal_left_classified_identically_to_verifier(self) -> None:
        """The RISK-6 case: a positive-literal LEFT operand.

        The checker records a non-negative literal's own narrow type as ``@Nat``
        (``5`` alone is ``@Nat``), but ``5 + @Int.0`` as a *whole* is ``@Int``.
        Both the verifier and codegen classify on the WHOLE expression's
        resolved type (#798), so both read ``@Int`` (i64) here — in lockstep and
        at the correct range.  Reading the operand's type instead would classify
        ``@Nat`` and mis-range the site to u64.
        """
        source = _CORPUS["int_literal_left_add"]
        program = parse_to_ast(source)
        diags, arts = typecheck_with_artifacts(program, source)
        assert not [d for d in diags if d.severity == "error"]
        verifier = ContractVerifier(
            build_typed(program, [], arts), source=source,
        )
        table = build_table(build_typed(program, [], arts))
        site = _binary_sites(program)[0]
        assert isinstance(site.left, ast.IntLit) and site.left.value == 5
        v = verifier._overflow_arith_type(site)
        c = _codegen_gated_type(table, site)
        assert v == "Int" and c == "guarded", (
            f"literal-left classification: verifier={v}, table={c} "
            "(want Int, guarded)"
        )

    def test_literal_left_int_overflow_is_caught(self) -> None:
        """A literal-LEFT ``@Int`` overflow is caught — the #798 fix.

        The checker synthesises a non-negative literal's type as ``@Nat``, so an
        *operand*-type read of ``5 + @Int.0`` would classify ``@Nat`` and
        obligate the site at u64 — silently dropping an ``@Int`` overflow at
        ``[I64_MAX+1, U64_MAX]``.  Classifying on the whole expression's resolved
        type (``@Int``) closes that gap: the site is obligated, and codegen
        guards it, at the i64 range.  (Lockstep is pinned by
        ``test_literal_left_classified_identically_to_verifier``;
        ``test_int_overflow_codegen.py::TestLiteralLeftIntOverflow798`` checks
        it end-to-end at runtime.)
        """
        source = _CORPUS["int_literal_left_add"]
        program = parse_to_ast(source)
        diags, arts = typecheck_with_artifacts(program, source)
        assert not [d for d in diags if d.severity == "error"]
        verifier = ContractVerifier(
            build_typed(program, [], arts), source=source,
        )
        site = _binary_sites(program)[0]
        # The fix: classify on the operands' common type → @Int (i64), not the
        # literal left operand's @Nat self-type.
        assert verifier._overflow_arith_type(site) == "Int"

    def test_narrowed_result_classified_at_i64_not_result_type(self) -> None:
        """An @Int add returned into a @Nat slot is i64 arithmetic (#798).

        ``@Int.0 + 1`` is an @Int add whose result is *returned* into a @Nat
        slot.  Since #755, ``Int <op> Nat`` joins to the formal LUB @Int, so the
        whole-expression type is honestly @Int (not the pre-#755 @Nat) — and the
        arithmetic width the classifier obligates on (the operands' common type)
        is @Int either way.  The soundness point the classifier must never break:
        the add runs at i64, so its overflow obligation is discharged at the i64
        range, never mis-ranged to u64.
        """
        source = """
public fn f(@Int -> @Nat)
  requires(@Int.0 >= 0) ensures(true) effects(pure)
{ @Int.0 + 1 }
"""
        program = parse_to_ast(source)
        diags, arts = typecheck_with_artifacts(program, source)
        assert not [d for d in diags if d.severity == "error"]
        verifier = ContractVerifier(
            build_typed(program, [], arts), source=source,
        )
        site = _binary_sites(program)[0]
        # Post-#755 the mixed-join result is the formal LUB @Int (was @Nat), and
        # the arithmetic width is @Int — both agree on the i64-add classification.
        assert verifier._overflow_int_type(site) == "Int"     # the result type
        assert verifier._overflow_arith_type(site) == "Int"   # the i64 width

    def test_mixed_operand_classified_at_i64_not_operand_self_type(self) -> None:
        """A mixed ``@Int + @Nat`` add is i64 arithmetic (#798, #755).

        The right operand ``@Nat.0`` is a u64 value on its own, so a per-operand
        classifier that read *that* operand's self-type would obligate the site
        at u64 and drop an i64 overflow.  ``_overflow_arith_type`` combines the
        operands to the common width @Int (either operand @Int ⇒ i64 add).  This
        keeps the "don't classify on one operand's self-type" coverage that the
        sibling narrowed-result case lost once #755 made the mixed-join result
        honestly @Int.
        """
        source = """
public fn f(@Int, @Nat -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.0 + @Nat.0 }
"""
        program = parse_to_ast(source)
        diags, arts = typecheck_with_artifacts(program, source)
        assert not [d for d in diags if d.severity == "error"]
        verifier = ContractVerifier(
            build_typed(program, [], arts), source=source,
        )
        site = _binary_sites(program)[0]
        # The right operand's self-type is @Nat (u64) — the arithmetic width is
        # @Int (i64), the common type; classifying on the u64 operand drops an
        # i64 overflow.
        assert verifier._overflow_int_type(site.right) == "Nat"  # operand self
        assert verifier._overflow_arith_type(site) == "Int"      # i64 width


class TestCorpusOverflowDifferential798:
    """Corpus-wide RISK-7 sweep: across every example + verify/run conformance
    program, the verifier's gated ``int_overflow`` classification must equal
    the codegen guard's at every ``+`` / ``-`` / ``*`` site.

    The hand-written ``_CORPUS`` above pins the tricky shapes; this sweep is
    the broad safety net — a desync anywhere in real Vera code (a slot, a call
    return, a nested arithmetic tree, an aliased type) fails here.
    """

    @pytest.mark.parametrize(
        "path", _corpus_files(), ids=lambda p: p.name.removesuffix(".vera"),
    )
    def test_corpus_classification_in_lockstep(self, path: Path) -> None:
        source = path.read_text(encoding="utf-8")
        program = parse_to_ast(source)
        diags, arts = typecheck_with_artifacts(
            program, source, file=str(path),
        )
        if [d for d in diags if d.severity == "error"]:
            pytest.skip(f"{path.name}: not standalone-typecheckable")

        verifier = ContractVerifier(
            build_typed(program, [], arts), source=source,
            file=str(path),
        )
        table = build_table(build_typed(program, [], arts))

        mismatches = []
        for site in _binary_sites(program):
            v = _verifier_guards(verifier, site)
            c = _codegen_gated_type(table, site)
            if v != c:
                mismatches.append((ast.span_key(site), site.op.name, v, c))
        assert not mismatches, (
            f"{path.name}: verifier<->table overflow site desync "
            f"(span, op, verifier, table): {mismatches}"
        )
