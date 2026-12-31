"""Vera contract-driven test engine — Z3-guided input generation.

Generates test inputs from requires() clauses via Z3, executes compiled
WASM, and validates ensures() contracts at runtime.  Functions already
proved by the verifier (Tier 1) are reported as "verified"; functions
with Tier 3 contracts are exercised with generated inputs.

``distrust=True`` (``vera test --distrust``) exercises the proved functions
too.  Code generation emits a contract's runtime check whatever its tier,
wherever it can express one, so the module the trials run already carries
the checks a proof says can never fail; a trial that fails one of them refutes the proof (``"refuted"``,
E703).  See :class:`_TrapIndex` for how a trap is attributed.

See spec/06-contracts.md, Section 6.8 "Summary of Verification Tiers", and
spec/00-introduction.md, Section 0.5.6 "Contract-Driven Testing".
"""

from __future__ import annotations

import contextlib
import re
from collections.abc import Iterable, Sequence
from dataclasses import dataclass, field, replace
from functools import partial
from typing import TYPE_CHECKING

import z3

from vera import ast, literals, naming, waiting
from vera.binding import BODY_SUFFIX, SYMBOL_PREFIX
from vera.crossing import CannotCarry
from vera.errors import Diagnostic, Placed, locate, locate_at
from vera.obligations.cache import walk_nodes
from vera.obligations.core import ProofObligation
from vera.naming import EMPTY_ALIAS_ENV, AliasEnv
from vera.slots import fn_slot_scope
from vera.smt import (
    FreshSolver, SlotEnv, SmtContext, float_rem_apps, refined_check,
    solver_in_fresh_context,
)
from vera.trap_registry import TRAP_EMITTERS
from vera.types import BOOL, BYTE, FLOAT64, INT, NAT, STRING, UNIT, PrimitiveType, Type, base_type, pretty_type

if TYPE_CHECKING:
    from collections.abc import Mapping, Sequence

    from vera.codegen import CompileResult
    from vera.reconcile import EntryCall
    from vera.resolver import ResolvedModule
    from vera.trap_registry import EmittedCheck
    from vera.typed import TypedProgram
    from vera.verifier import VerifyResult


# =====================================================================
# Result types
# =====================================================================

@dataclass
class TrialResult:
    """Outcome of a single test trial."""

    fn_name: str
    #: Each argument by its slot reference, as the Vera value it is (#1768):
    #: a `Bool` is ``True`` / ``False``, not the 1 / 0 the compiled function
    #: receives.  {"@Int.0": 5, "@Bool.0": True, "@String.0": "hello"}
    args: dict[str, bool | int | float | str]
    # "pass" | "fail" | "error"; under --distrust a trial of a proved function
    # can also be "refuted" (its trap contradicts a Tier-1 proof) or
    # "unattributed" (its trap could not be pinned on an obligation).
    status: str
    message: str  # violation message or empty
    trap_kind: str = ""  # the trap's kind (WasmTrapError.kind), or empty
    # The trap's backtrace, innermost frame first (WasmTrapError.frames):
    # each frame's WASM function, and whether it is a runtime or prelude
    # function rather than the program's own.  Empty when it carried none.
    trap_frames: list[tuple[str, bool]] = field(default_factory=list)
    # --distrust only: what the trap stands for, in words (_TrapIndex).
    attribution: str = ""
    # --distrust only: the verifier's own records of the proved obligations
    # this trial's trap contradicts.  Non-empty exactly when status is
    # "refuted".
    refutes: list[ProofObligation] = field(default_factory=list)


@dataclass
class FunctionTestResult:
    """Test result for a single function."""

    fn_name: str
    category: str  # "verified" | "tested" | "failed" | "skipped" | "refuted"
    reason: str
    trials_run: int
    trials_passed: int
    trials_failed: int
    failures: list[TrialResult]
    # The verifier proved every contract of this function (Tier 1): it is
    # "verified" by default, and under --distrust it is "tested", "refuted",
    # or "verified" when no trial could be run.
    proved: bool = False
    # --distrust only: the proved contract clauses of a function trials ran
    # against that no runtime check in the module stands for, as the source
    # states them.  No trial can contradict these, so the reason names them.
    unchecked: list[str] = field(default_factory=list)


@dataclass
class TestSummary:
    """Aggregate counts across all functions."""

    verified: int = 0  # Tier 1 (proved); under --distrust, proved but not run
    tested: int = 0  # exercised: Tier 3, or (under --distrust) proved
    passed: int = 0  # tested + all trials OK
    # verifier-refuted, or tested + at least one trial failed without
    # refuting a proof
    failed: int = 0
    skipped: int = 0  # can't generate inputs
    total_trials: int = 0
    total_passes: int = 0
    total_failures: int = 0
    # Verifier errors whose target function isn't in ``functions``
    # (e.g. when ``--fn`` filters to a subset, or for private
    # functions excluded from the displayed list).  Without this
    # field a CLI consumer would have to re-run the regex
    # attribution itself to spot fail-closed cases; exposing it as
    # structured data on the summary keeps ``vera.tester``'s public
    # API surface small and ``vera/cli.py`` purely presentational.
    unlisted_errors: int = 0
    # --distrust only (always 0 otherwise): proved functions a trial
    # refuted, and proved functions with at least one trial whose trap
    # could not be attributed to an obligation.
    refuted: int = 0
    unattributed: int = 0


@dataclass
class TestResult:
    """Complete result of testing a program."""

    __test__ = False  # prevent pytest collection

    functions: list[FunctionTestResult]
    summary: TestSummary
    diagnostics: list[Diagnostic]


# =====================================================================
# Z3-supported parameter types
# =====================================================================

# Types we can encode in Z3 for input generation
_Z3_SUPPORTED = {INT, NAT, BOOL, BYTE, STRING, FLOAT64}

#: The budget of one question of the input search, in milliseconds.
_INPUTS_TIMEOUT_MS = 5000

# Verifier-error codes that cause a function to be classified as
# ``"failed"`` rather than ``"verified"`` / ``"tier3"`` / ``"skipped"``.
# Private — ``vera/cli.py`` no longer needs this set directly; the
# engine attributes errors to functions internally and exposes the
# count of unattributable / filtered-out errors as
# ``TestSummary.unlisted_errors``.
_VERIFICATION_ERROR_CODES = frozenset({"E500", "E501", "E502"})

# The obligation kinds that carry a CONTRACT the programmer wrote, and so the
# kinds whose Tier-3 status means "this clause is checked at runtime, not
# proved" — the question `_classify_functions` is asking (#1375).  Its
# complement is the per-site SAFETY family (nat_sub, nat_bind, refine_bind,
# call_pre, div_zero, index_bounds, int_overflow, float_to_int_domain,
# state_decl), where `tier3` means a
# codegen trap rather than a proof is the guard: a property of one operation,
# not a demoted contract, and not something trials can adjudicate.
# `test_every_obligation_kind_is_classified` pins the partition against the
# live ObligationKind vocabulary, so a new kind has to be placed deliberately
# rather than defaulting into whichever side happens to be written first.
_CONTRACT_KINDS = frozenset({"requires", "ensures", "decreases", "assert"})

# The internal classification for a function skipped because the input
# generator cannot model one of its input constraints (#1229).  Distinct from
# plain ``"skipped"`` only so the engine can DISCLOSE the skip as an E701
# warning as well as report it; the reported ``category`` is ``"skipped"``.
_UNTRANSLATABLE_CATEGORY = "skipped_untranslatable"


def _unsupported_type_names(param_types: list[Type]) -> list[str]:
    """Return a sorted list of type names that cannot be Z3-encoded.

    Named by the checker's own :func:`~vera.types.pretty_type`, so the skip
    reason reads in the user's vocabulary: since #1216 the types reaching
    here are the RESOLVED ones, and reporting an ADT parameter as
    ``Option<Int>`` rather than as its Python class name is what makes the
    message actionable.  Primitives keep their bare name (``pretty_type``
    agrees) — only the composite cases change spelling.
    """
    return sorted({
        t.name if isinstance(t, PrimitiveType) else pretty_type(t)
        for pt in param_types
        for t in (base_type(pt),)
        if t not in _Z3_SUPPORTED
    })


# Boundary values seeded before the diversity loop
_BOUNDARY_INT = [0, 1, -1, 2, -2, 10, -10, 100, -100]
_BOUNDARY_NAT = [0, 1, 2, 10, 100]
_BOUNDARY_BYTE = [0, 1, 127, 128, 255]
_BOUNDARY_BOOL = [True, False]
_BOUNDARY_STRING: list[str] = ["", "a", "abc", "hello world", "abc123", "\n", "\t", "   "]
# Float64 boundaries (finite).  NaN / +/-Inf are representable under the FP sort
# (#797) and the verifier reasons about them, but are exercised via contracts
# rather than seeded as test inputs here.
_BOUNDARY_FLOAT64: list[float] = [
    0.0, 1.0, -1.0, 0.5, -0.5, 2.0, -2.0, 10.0, -10.0,
    1e10, -1e10, 1e-10, -1e-10,
    # 2^53: the precision boundary where ULP reaches 2, so `x + 1.0 == x` — the
    # exact edge that made the old Real-sort model unsound (#797).
    float(2**53), -float(2**53),
]

# i64 safe range (stays within WASM i64 and JS number precision)
_I64_BOUND = 2**53

# Maximum Z3-generated string length (prevents pathologically long strings)
_MAX_STRING_LEN = 50

# Why a proved function's precondition gave the generator no input.  The
# verifier has shown it satisfiable (#1451), so an `unsat` means the bounds
# above exclude it; an `unknown` means the solver gave up within its budget.
_OUT_OF_BOUNDS = (
    "no input within the generator's bounds satisfies the precondition")
_INCONCLUSIVE = (
    "the solver's search for an input within the generator's bounds was "
    "inconclusive")


# =====================================================================
# Public API
# =====================================================================

def test(
    typed: TypedProgram,
    source: str = "",
    file: str | None = None,
    trials: int = 100,
    fn_name: str | None = None,
    alias_env: AliasEnv = EMPTY_ALIAS_ENV,
    distrust: bool = False,
) -> TestResult:
    """Test a type-checked Vera program by generating inputs from contracts.

    1. Run the verifier to classify functions as Tier 1 or Tier 3.
    2. For Tier 3 functions, generate inputs via Z3 from requires() clauses.
    3. Compile to WASM and execute each trial.
    4. Report results.

    ``distrust`` (``vera test --distrust``) runs step 2 and 3 for the Tier-1
    functions as well, and reports one whose trial contradicts a proof as
    ``"refuted"`` with an E703 error.  Without it the result is exactly the
    default one: no proved function is executed.

    *typed* is the program a clean check typed (:func:`vera.typed.build`),
    handed to BOTH the verifier (classification) and codegen (the WASM the
    tester executes), so the tester compiles the SAME guards the verifier
    obligates, an imported body's included (#986, #987).

    ``alias_env`` (#1208) is the checked program's naming environment
    (``CheckArtifacts.alias_env``), carried down to the Z3 input generator so
    the slot names it declares variables under are the checker's.
    """
    engine = _TestEngine(
        typed=typed,
        source=source,
        file=file,
        trials=trials,
        fn_name=fn_name,
        alias_env=alias_env,
        distrust=distrust,
    )
    return engine.run()


# =====================================================================
# Test engine
# =====================================================================

class _TestEngine:
    """Orchestrates classification, input generation, and execution."""

    def __init__(
        self,
        typed: TypedProgram,
        source: str,
        file: str | None,
        trials: int,
        fn_name: str | None,
        alias_env: AliasEnv = EMPTY_ALIAS_ENV,
        distrust: bool = False,
    ) -> None:
        # #986/#1679: the typed program, handed to both `verify` and
        # `codegen_compile` below so the tester's WASM carries the same
        # guards the verifier obligates.
        self.typed = typed
        self.program = typed.program
        self.source = source
        self.file = file
        self.trials = trials
        self.fn_name = fn_name
        self.resolved_modules = list(typed.modules)
        # #1208: the checked program's naming environment, threaded into the
        # Z3 input generator so its slot names are the checker's.
        self.alias_env = alias_env
        # `vera test --distrust`: exercise the proved functions too.
        self.distrust = distrust
        # The declarations a refuted record can name (`_declarations`).
        self._decls: dict[tuple[str | None, str, str], ast.FnDecl] | None = None

    def run(self) -> TestResult:
        """Execute the full test pipeline."""
        # What the solver is asked here is about inputs (#2145), but for the
        # verifier's questions, each of which says what it is about.
        with waiting.asking(waiting.Asked(
                "", "inputs", self.file, 0, 0, _INPUTS_TIMEOUT_MS)):
            return self._run()

    def _run(self) -> TestResult:
        from vera.codegen import compile as codegen_compile
        from vera.codegen import host_refusal
        from vera.verifier import verify

        # 1. Classify functions via the verifier
        verify_result = verify(
            self.typed,
            source=self.source,
            file=self.file,
        )
        classification = _classify_functions(
            self.program, verify_result.diagnostics,
            verify_result.obligations, self.alias_env, typed=self.typed,
        )

        # 2. Filter to target functions
        targets = self._get_targets(classification)
        verifier_errors = [
            d for d in verify_result.diagnostics if d.severity == "error"
        ]

        # 3. Compile (needed for execution)
        compile_result = codegen_compile(
            self.typed,
            source=self.source,
            file=self.file,
        )
        compile_errors = [
            d for d in compile_result.diagnostics
            if d.severity == "error"
        ]

        summary = TestSummary()
        results: list[FunctionTestResult] = []
        diagnostics: list[Diagnostic] = verifier_errors
        # --distrust: what a trapped trial of a proved function is read
        # against — the module's record of its checks, the verifier's of its
        # obligations, and the reconciliation's relation between the two.
        traps = (
            _TrapIndex.joined(
                verify_result, compile_result, program=self.program,
                file=self.file, resolved_modules=self.resolved_modules)
            if self.distrust else None
        )
        distrusted = traps is not None

        for fn_name, category, reason, decl, proved in targets:
            # A proved function is reported and never run, unless the run
            # distrusts its proofs: then it takes the Tier-3 path below, each
            # branch of which reads `proved`.  A proved function the generator
            # cannot serve is skipped in default mode, as before.
            if category == "verified" and traps is None:
                summary.verified += 1
                results.append(FunctionTestResult(
                    fn_name=fn_name,
                    category="verified",
                    reason=reason,
                    trials_run=0,
                    trials_passed=0,
                    trials_failed=0,
                    failures=[],
                    proved=True,
                ))
                continue

            if category == "failed":
                summary.failed += 1
                results.append(FunctionTestResult(
                    fn_name=fn_name,
                    category="failed",
                    reason=reason,
                    trials_run=0,
                    trials_passed=0,
                    trials_failed=0,
                    failures=[],
                ))
                continue

            if category == "verified":
                # #1229's question, asked here because only now can the
                # answer change an outcome: `_classify_functions` asks it of
                # Tier-3 targets alone, since an unrun proof loses nothing to
                # a constraint the generator cannot honour.  One it would not
                # honour lets the inputs violate the precondition, and the
                # entry check that then traps would read as a refuted proof.
                with _about_inputs_of(decl):
                    blockers = _untranslatable_input_constraints(
                        decl, _get_param_types(decl, self.alias_env),
                        self.alias_env, typed=self.typed,
                    )
                if blockers:
                    category = _UNTRANSLATABLE_CATEGORY
                    reason = _untranslatable_skip_reason(blockers)

            if category in ("skipped", _UNTRANSLATABLE_CATEGORY):
                _record_unrun(
                    results, summary, fn_name, reason, proved, distrusted)
                if proved and distrusted and category == "skipped":
                    # A proved function skipped for its parameters is a proof
                    # the run was asked to exercise and could not, and is
                    # disclosed as the other unexercised proofs are.
                    diagnostics.append(Diagnostic(
                        description=(
                            f"Cannot generate test inputs for '{fn_name}': "
                            f"{_ungenerable_reason(decl, self.alias_env)}, "
                            f"so its proof is not exercised."
                        ),
                        **locate_at(self.file, self.source, decl.span),
                        rationale=(
                            "Contract-driven testing generates each input "
                            "with Z3 from its parameter's type, and encodes "
                            "only `Int`, `Nat`, `Bool`, `Byte`, `String` and "
                            "`Float64` values; a type variable names no type "
                            "to generate.  So `vera test --distrust` has no "
                            "input to run this proved function on, and its "
                            "proof stands but is not exercised."
                        ),
                        fix=(
                            "Exercise the proof through a public function "
                            "whose parameters the generator encodes and which "
                            "calls this one — its trials run this function's "
                            "checks too — or with a hand-written test."
                        ),
                        spec_ref=(
                            'Chapter 0, Section 0.5.6 '
                            '"Contract-Driven Testing"'
                        ),
                        severity="warning",
                        error_code="E701",
                    ))
                if category == _UNTRANSLATABLE_CATEGORY:
                    # #1229: disclose the blocker as a diagnostic too, the way
                    # an un-encodable parameter type does.  A consumer reading
                    # only `diagnostics` would otherwise see a clean run and
                    # never learn that nothing was exercised.
                    diagnostics.append(Diagnostic(
                        description=(
                            f"Skipping test generation for '{fn_name}': "
                            f"{reason}."
                        ),
                        **locate_at(self.file, self.source, decl.span),
                        rationale=(
                            "Contract-driven testing generates inputs with Z3 "
                            "from each parameter's type, its refinement "
                            "predicate, and the function's `requires` clauses. "
                            "A constraint the SMT layer cannot translate "
                            "reaches the solver as nothing at all, so the "
                            "inputs it produces may violate it and the "
                            "compiled function traps on its own guard — which "
                            "is a limit of the generator, not a falsified "
                            "contract, so the function is skipped rather than "
                            "reported as failing."
                        ),
                        fix=(
                            "Restate the constraint in terms the SMT layer "
                            "models (for example compare a `string_length` "
                            "against a literal rather than a computed value), "
                            "or exercise this function with a hand-written "
                            "test instead."
                        ),
                        spec_ref=(
                            'Chapter 0, Section 0.5.6 '
                            '"Contract-Driven Testing"'
                        ),
                        severity="warning",
                        error_code="E701",
                    ))
                continue

            # category == "tier3", or a proved function under --distrust —
            # generate inputs and execute.  First, whether there is anything
            # to execute: not under compilation errors, and not a function
            # with no export.  `_get_targets` already filtered out private
            # declarations, so the live no-export case is #1186: a PUBLIC
            # function that codegen DROPPED — its own `[E602]`-class skip,
            # or the `[E620]` it earned by calling something skipped.
            # Reporting that as "private" told the user to fix a visibility
            # modifier that was already correct.
            unrunnable = (
                "compilation errors" if compile_errors
                else None if fn_name in compile_result.exports
                else _not_exported_reason(fn_name, compile_result, self.file)
            )
            if unrunnable is not None:
                _record_unrun(
                    results, summary, fn_name, unrunnable, proved, distrusted)
                refusal = host_refusal(compile_result, fn_name)
                if refusal is not None:
                    # #2112: the refusal every command gives, a warning here
                    # because the other functions are still tested.
                    diagnostics.append(replace(refusal, severity="warning"))
                elif proved:
                    # A proof --distrust was asked to exercise and could not
                    # run is disclosed where a diagnostics-only consumer
                    # looks, as #1229's skip is.
                    diagnostics.append(Diagnostic(
                        description=(
                            f"Cannot run '{fn_name}' to test its proof: "
                            f"{unrunnable}."
                        ),
                        **locate_at(self.file, self.source, decl.span),
                        rationale=(
                            "`vera test --distrust` executes the functions "
                            "the verifier proved, and this one has no "
                            "executable form in the compiled module, so its "
                            "proof stands but is not exercised."
                        ),
                        fix=(
                            "Run `vera compile` on the program and resolve "
                            "the error it reports, or the code generation "
                            "warning the reason names; the function then "
                            "compiles and its proof is run."
                        ),
                        spec_ref=(
                            'Chapter 0, Section 0.5.6 '
                            '"Contract-Driven Testing"'
                        ),
                        severity="warning",
                        error_code="E702",
                    ))
                continue

            # A proof is exercised through the checks that stand for what the
            # verifier proved.  When a run reaches none, no trial can
            # contradict the proof, and one that passed would read as a proof
            # that held, so it is not run.  When it reaches one, it runs: a
            # proved operation in the body, or a callee's proved contract,
            # can be refuted although no contract clause of this function has
            # a check (PR #1634 review).  The clauses no check stands for are
            # named either way.
            unchecked: list[str] = []
            if proved and traps is not None:
                _, unchecked = traps.proof_clauses(decl, self.file)
                if not traps.exercises(decl, self.file):
                    missing = (
                        _no_check_reason(unchecked) if unchecked
                        else "no runtime check a run of it reaches stands "
                        "for an obligation the verifier proved")
                    _record_unrun(
                        results, summary, fn_name, missing, proved, distrusted)
                    diagnostics.append(Diagnostic(
                        description=(
                            f"Cannot test the proof of '{fn_name}': "
                            f"{missing}."
                        ),
                        **locate_at(self.file, self.source, decl.span),
                        rationale=(
                            "`vera test --distrust` tests a proof by running "
                            "the function against the runtime checks code "
                            "generation emits for what the verifier proved: "
                            "its contract clauses, the operations in its "
                            "body, and those of the functions it calls.  A "
                            "run of this function reaches none — code "
                            "generation emits no check for a postcondition "
                            "over a `String` or `Array` result, nor for a "
                            "clause it cannot compile, and a `requires` is "
                            "met by the generated arguments — so no trial can "
                            "contradict the proof, and the function is not "
                            "run: its proof stands but is not exercised."
                        ),
                        fix=(
                            "Exercise the property through a caller whose "
                            "own contract has a check — a function returning "
                            "an `Int` computed from this one's result, with "
                            "an `ensures` over that value — or with a "
                            "hand-written test."
                        ),
                        spec_ref=(
                            'Chapter 0, Section 0.5.6 '
                            '"Contract-Driven Testing"'
                        ),
                        severity="warning",
                        error_code="E702",
                    ))
                    continue

            # Generate inputs
            param_types = _get_param_types(decl, self.alias_env)
            inputs: list[list[int | float | str]] | None
            search: z3.CheckSatResult | None = None
            if proved and all(base_type(pt) == UNIT for pt in param_types):
                # No parameter carries a value — there is none, or only
                # `@Unit`, which the ABI erases — so there is exactly one
                # input, and the generator, which models no `@Unit`, is not
                # asked for it.
                inputs = [[]]
            else:
                with _about_inputs_of(decl):
                    inputs, search = _generate_inputs_and_search(
                        decl, param_types, self.trials, self.alias_env,
                        typed=self.typed)

            if inputs is None:  # pragma: no cover — _classify_functions filters unsupported types
                # pragma: no mutate start — unreached: _classify_functions skips an unencodable parameter first; no test reaches these lines (line coverage with test contexts over every test file that runs the tester or imports vera.tester)
                unsupported_names = _unsupported_type_names(param_types)
                skip_reason = f"cannot generate {', '.join(unsupported_names)} inputs (see #440)"
                _record_unrun(
                    results, summary, fn_name, skip_reason, proved, distrusted)
                diagnostics.append(Diagnostic(
                    description=(
                        f"Cannot generate test inputs for '{fn_name}': "
                        f"parameter types are not Z3-encodable."
                    ),
                    **locate_at(self.file, self.source, decl.span),
                    rationale=(
                        "Contract-driven testing synthesises inputs with Z3 "
                        "from each parameter's type; a type Z3 cannot encode "
                        "cannot be exercised, so the function is skipped."
                    ),
                    spec_ref='Chapter 0, Section 0.5.6 "Contract-Driven Testing"',
                    severity="warning",
                    error_code="E701",
                ))
                continue
                # pragma: no mutate end

            if not inputs:
                # Precondition is unsatisfiable — or, for a proved function,
                # whose premises the verifier has shown satisfiable (#1451),
                # satisfiable only outside the generator's bounds.
                # An `unknown` is not an `unsat`: a solver that gave up has
                # not shown the precondition admits nothing in range.
                why = _OUT_OF_BOUNDS if search == z3.unsat else _INCONCLUSIVE
                _record_unrun(
                    results, summary, fn_name,
                    why if proved else
                    "precondition is unsatisfiable (no valid inputs)",
                    proved, distrusted,
                )
                if proved:
                    diagnostics.append(Diagnostic(
                        description=(
                            f"Cannot generate test inputs for '{fn_name}': "
                            f"{why}, so its proof is not exercised."
                        ),
                        **locate_at(self.file, self.source, decl.span),
                        rationale=(
                            "Contract-driven testing asks Z3 for inputs that "
                            "satisfy the precondition, drawing `@Int` and "
                            "`@Nat` from [-2^53, 2^53] and strings of at most "
                            f"{_MAX_STRING_LEN} characters.  It got none for "
                            "this function, so `vera test --distrust` has "
                            "nothing to run the proved function on."
                        ),
                        fix=(
                            "Exercise this function with a hand-written test, "
                            "or restate the precondition so it admits inputs "
                            "the generator reaches."
                        ),
                        spec_ref=(
                            'Chapter 0, Section 0.5.6 '
                            '"Contract-Driven Testing"'
                        ),
                        severity="warning",
                        error_code="E701",
                    ))
                continue

            # Run trials
            trial_results = _run_trials(
                compile_result, fn_name, inputs, param_types, decl,
                self.alias_env,
            )
            if proved and traps is not None:
                for trial in trial_results:
                    if trial.status != "pass":
                        traps.attribute(trial, decl)

            n_passed = sum(1 for t in trial_results if t.status == "pass")
            # A refutation leads the failures: it is the finding a distrust
            # run is for, and the JSON and the text list only the first few.
            refuting = [t for t in trial_results if t.status == "refuted"]
            findings = [
                t for t in trial_results if t.status not in ("pass", "refuted")
            ]
            failures = refuting + findings
            n_failed = len(failures)

            summary.total_trials += len(trial_results)
            summary.total_passes += n_passed
            summary.total_failures += n_failed
            if any(t.status == "unattributed" for t in findings):
                summary.unattributed += 1
            # A refuted function is counted there alone: `failed` keeps its
            # meaning (a contract the verifier refuted, or a trial failure
            # that refutes no proof).
            if refuting:
                summary.refuted += 1
            else:
                summary.tested += 1
                if n_failed > 0:
                    summary.failed += 1
                else:
                    summary.passed += 1

            for trial in refuting[:3]:  # limit to first 3, as for E700
                where = self._refuted_location(trial, decl)  # pragma: no mutate — decl is read only for a refuted clause in another file, which no trial attributes
                # What the proof took on trust: an `assume` in the function
                # that owns a refuted record, and whether these arguments
                # violate it, where the tester can tell.
                premise = _assumed_premise(
                    trial, decl, self._declarations(), self.alias_env,
                    typed=self.typed)
                rationale, fix = _refutation_explanation(premise)
                diagnostics.append(Diagnostic(
                    description=_refutation_description(
                        fn_name, trial, premise),
                    **where,
                    rationale=rationale,
                    fix=fix,
                    spec_ref='Chapter 0, Section 0.5.6 "Contract-Driven Testing"',
                    severity="error",  # pragma: no mutate — `Diagnostic`'s default severity is "error"
                    error_code="E703",
                ))

            # Record diagnostic for each unique failure that refutes no proof.
            # Its attribution (--distrust only) rides as a second line, so a
            # trap the run could not pin on an obligation says so here too.
            for trial in findings[:3]:  # limit to first 3
                diagnostics.append(Diagnostic(
                    description=(
                        f"Contract violation in '{fn_name}': "
                        f"{trial.message}"
                        + (f"\n  {trial.attribution}"
                           if trial.attribution else "")
                    ),
                    **locate_at(self.file, self.source, decl.span),
                    rationale=(
                        "Contract-driven testing ran the compiled "
                        "function on Z3-generated inputs satisfying its "
                        "`requires`; on a real result it either violated "
                        "an `ensures` clause or trapped at runtime."
                    ),
                    fix=(
                        "Correct the implementation so the postcondition "
                        "holds, or adjust the contract (strengthen "
                        "`requires` / weaken `ensures`) to match the "
                        "intended behaviour."
                    ),
                    spec_ref='Chapter 6, "Contracts"',
                    severity="error",  # pragma: no mutate — `Diagnostic`'s default severity is "error"
                    error_code="E700",
                ))

            results.append(FunctionTestResult(
                fn_name=fn_name,
                category="refuted" if refuting else "tested",
                reason=_trial_reason(
                    proved, len(trial_results), len(refuting), findings,
                    unchecked),
                trials_run=len(trial_results),
                trials_passed=n_passed,
                trials_failed=n_failed,
                failures=failures,
                proved=proved,
                unchecked=unchecked,
            ))

        # Count verifier errors whose target function isn't in the
        # displayed ``results`` list — happens when ``--fn`` filters
        # to a subset, or when a private helper fails verification
        # (private functions aren't displayed).  Exposing this as
        # structured data on the summary saves CLI consumers from
        # re-running the regex attribution.
        displayed_failed = {
            f.fn_name for f in results if f.category == "failed"
        }
        summary.unlisted_errors = sum(
            1 for d in diagnostics
            if d.severity == "error"
            and d.error_code in _VERIFICATION_ERROR_CODES
            and _failed_function_name(d) not in displayed_failed
        )

        return TestResult(
            functions=results,
            summary=summary,
            diagnostics=diagnostics,
        )

    def _declarations(
        self,
    ) -> dict[tuple[str | None, str, str], ast.FnDecl]:
        """Every function declaration the obligation records can name, by
        (file, owner, name) as a record names it: the program's own, their
        `where` helpers, and every resolved module's.  A helper's record
        carries its bare name and, as ``owner``, the top-level function whose
        helper it is, since two functions' helpers may share a name; a
        top-level function's owner is empty.  Built on first use, for a
        refutation."""
        if self._decls is None:
            decls: dict[tuple[str | None, str, str], ast.FnDecl] = {}

            def add(decl: ast.FnDecl, where: str | None, owner: str) -> None:
                decls.setdefault((where, owner, decl.name), decl)
                for helper in decl.where_fns or ():
                    add(helper, where, owner or decl.name)

            for tld in self.program.declarations:
                if isinstance(tld.decl, ast.FnDecl):
                    add(tld.decl, self.file, "")
            for module in self.resolved_modules:
                for tld in module.program.declarations:
                    if isinstance(tld.decl, ast.FnDecl):
                        add(tld.decl, str(module.file_path), "")
            self._decls = decls
        return self._decls

    def _refuted_location(
        self, trial: TrialResult, decl: ast.FnDecl,
    ) -> Placed:
        """Where an E703 points: the proved clause that failed when it lies
        in the file under test, and the function's declaration otherwise."""
        first = trial.refutes[0]
        placed = locate(self.file, self.source, first.line, first.column)
        if first.file == self.file and placed["source_line"]:  # pragma: no mutate — a trial refutes only a record of the file under test (a module's refutation is unattributed)
            return placed
        return locate_at(self.file, self.source, decl.span)  # pragma: no mutate — unreached: a trial refutes only a record of the file under test, which quotes its line

    def _get_targets(
        self,
        classification: dict[str, tuple[str, str, ast.FnDecl, bool]],
    ) -> list[tuple[str, str, str, ast.FnDecl, bool]]:
        """Return (name, category, reason, decl, proved) for each target
        function."""
        targets: list[tuple[str, str, str, ast.FnDecl, bool]] = []

        for tld in self.program.declarations:
            if not isinstance(tld.decl, ast.FnDecl):
                continue
            decl = tld.decl

            # Skip private functions
            if tld.visibility != "public":
                continue

            # Filter by --fn if specified
            if self.fn_name and decl.name != self.fn_name:
                continue

            if decl.name in classification:
                cat, reason, _, proved = classification[decl.name]
                targets.append((decl.name, cat, reason, decl, proved))
            else:  # pragma: no cover — all public fns are classified
                targets.append((
                    decl.name, "skipped", "not classifiable", decl, False,
                ))

        return targets


def _not_exported_reason(
    fn_name: str, compile_result: CompileResult, file: str | None,
) -> str:
    """Why *fn_name* has no WASM export, for the skip line (#1186).

    A codegen drop names the root diagnostic and where to find it — with
    the file too when the root sits in an imported module, matching the
    ``[E620]`` cross-file convention.  Everything else falls back to the
    visibility explanation, the only other way a classified target can be
    missing from the export list.
    """
    from vera.codegen import host_refusal

    if fn_name not in compile_result.dropped_fns:
        return "not exported (private)"
    diag = compile_result.dropped_fns[fn_name]
    refusal = host_refusal(compile_result, fn_name)
    if refusal is not None:
        why = ("leaves State<T> unhandled, so no handler gives its cell a "
               "first value" if refusal.error_code == "E914"
               else "takes a parameter of type Never, which has no value")
        return f"{why} — see the [{refusal.error_code}] warning"
    if diag is None:  # pragma: no cover — every drop records its diagnostic
        return "not exported (dropped by codegen)"
    where = f"line {diag.location.line}, column {diag.location.column}"
    if diag.location.file and diag.location.file != file:
        where = f"{diag.location.file}, {where}"
    return (
        f"not exported (dropped by codegen — see the "
        f"[{diag.error_code}] warning at {where})"
    )


# =====================================================================
# --distrust: what a trapped trial stands for
# =====================================================================

#: The trap kinds an obligation can stand for: those the emitter registry
#: maps to at least one obligation kind (``TrapEmitter.obligations``).  A
#: trap of any other kind — a host binding's error, an exhausted stack or
#: heap, an exception leaving the entry point, an internal ``unreachable`` —
#: checks no value an obligation describes, so it can neither refute a proof
#: nor be a refutation the attribution missed.
_OBLIGATED_TRAP_KINDS: frozenset[str] = frozenset(
    row.kind for row in TRAP_EMITTERS.values() if row.obligations
)

#: The obligation kinds whose record is the verifier's bookkeeping rather
#: than a claim a check is the runtime half of: a `requires` record is
#: ``verified`` when the clause translates, which is the clause the body
#: assumes, not a proof that any call satisfies it.  The join pairs a
#: function's `requires` check with it (and with the `call_pre` at each call
#: that reaches the function, the records that do stand for a call), so it
#: is left out of what a trap is read against.
_BOOKKEEPING_KINDS: frozenset[str] = frozenset({"requires"})


class _TrapIndex:
    """Reads a trapped trial of a proved function against the record.

    A trap names its kind (``WasmTrapError.kind``) and, through its
    backtrace, the WASM function it fired in.  The module's record of its
    checks (``CompileResult.emitted_checks``) says which checks of that kind
    that function holds, and the reconciliation's relation
    (``Reconciliation.answers``, :mod:`vera.reconcile`) says which of the
    verifier's records each check is the runtime half of, wherever the two
    sides locate them: a refined parameter's guard stands for the narrowing
    at each call's argument, a binder's for the value it takes apart, a
    refined return's for the body, an arm's for the join, a measure's for
    its evaluation at a tail call, a `requires` check for the `call_pre` at
    each call that reaches it.  So the trap refutes a proof only when EVERY
    check of its kind in that function stands for records the stream
    reports ``verified``: whichever of them fired, a proof said it could
    not.  When every one stands for records that were NOT proved, the trap
    is a Tier-3 guard doing its job — a program finding, reported exactly as
    a Tier-3 function's failing trial is.  Anything in between — a check
    the relation joins to no record, proved and unproved checks side by
    side, a check standing for a proved and an unproved record, a trap with
    no frame — cannot be pinned on either side, and is ``unattributed``:
    counted and said, never folded into either.  What stays unattributed is
    a check whose record does not exist: a call the trial can make whose
    precondition the verifier discharged, since it records no discharged
    precondition of a call into a user function, and the checks the
    reconciliation reports with no record (W004), which have none by
    definition.

    The rule holds only while the record holds every site that can raise a
    trap an obligation describes: a trap at a site it omitted would be judged
    by the checks it does hold, and a correct proof would read as refuted.
    So every signalled check is recorded where it is emitted, and every
    natively trapping instruction a program reaches names the emitter that
    records it (``vera.trap_registry``'s ``NATIVE_TRAP_SITES`` and
    ``KNOWN_TRAP_DEFECTS``, held to that at import) — the
    ``float_to_string`` truncation of #1482 among them.

    Matched by kind, never by message (#1479).  A site message quotes the
    program's text — an assertion's source, an index expression, a contract
    clause — so matching on it would let the program decide what its own
    trap was, which is how an index into the string "contract" once read as
    a contract failure; and two checks can carry the same message.

    A check a function makes on entry for the call that entered it — a
    `requires` clause, a refined parameter's guard (``Reconciliation.
    entry``) — stands for the records at the calls that reach the function,
    and in a trial for the calls the trial can make: the ones written in a
    function its run reaches (``Reconciliation.entry_calls``, read through
    :meth:`reachable`).  Another caller's record is no proof or guard of
    this run.  A reached call with no record is one whose obligation the
    verifier discharged without recording it, a proof no record names, so
    the check can stand for a proof (a run can test it) and a trap at it
    stays unattributed (PR #1754 review).  The trial's own call is not one
    of the calls: its arguments are a Z3 model of exactly those constraints,
    so the entry checks of the function under test are set aside at that
    call.  One could fail only where the model and the compiled check
    disagree, which is still a disagreement between a proof and the
    program.
    """

    def __init__(
        self,
        checks: list[EmittedCheck],
        obligations: list[ProofObligation],
        wat: str = "",
        *,
        answers: Iterable[tuple[ProofObligation, EmittedCheck]] = (),
        entry: Iterable[EmittedCheck] = (),
        entry_calls: Mapping[EmittedCheck, Sequence[EntryCall]] | None = None,
    ) -> None:
        # The module's text, read for its call graph (`reachable`): which
        # functions a call of the function under test can run.
        self._wat = wat
        self._graph: dict[str, set[str]] | None = None
        self._all_checks = checks
        self._checks: dict[tuple[str, str], list[EmittedCheck]] = {}
        for check in checks:
            self._checks.setdefault((check.function, check.kind), []).append(
                check)
        # Each record by the span it is located at, to find a clause's own
        # record (`proof_clauses`): the verifier locates it at the clause,
        # so this finds a record, never a check's.
        self._records: dict[
            tuple[str | None, int, int], list[ProofObligation]] = {}
        for record in obligations:
            self._records.setdefault(
                (record.file, record.line, record.column), []).append(record)
        # The relation, each check with the records it stands for.  Keyed by
        # the check's value: the copies of one check (a clone's, a splice's)
        # are one check, and stand for the same records.
        self._answers: dict[EmittedCheck, list[ProofObligation]] = {}
        #: The records some check stands for (`proof_clauses`).
        self._answered: set[int] = set()
        for record, check in answers:
            if record.kind in _BOOKKEEPING_KINDS:
                continue
            got = self._answers.setdefault(check, [])
            if all(r is not record for r in got):
                got.append(record)
            self._answered.add(id(record))
        self._entry: frozenset[EmittedCheck] = frozenset(entry)
        self._entry_calls: Mapping[EmittedCheck, Sequence[EntryCall]] = (
            entry_calls or {})

    @classmethod
    def joined(
        cls,
        verify_result: VerifyResult,
        compile_result: CompileResult,
        *,
        program: ast.Program,
        file: str | None,
        resolved_modules: list[ResolvedModule],
    ) -> _TrapIndex:
        """The index of one run: its checks, its records, its module text,
        and the reconciliation's relation between the two
        (:func:`vera.reconcile.join`).  A module that did not compile holds
        no check for the relation to place."""
        from vera.reconcile import join

        answers: list[tuple[ProofObligation, EmittedCheck]] = []
        entry: list[EmittedCheck] = []
        entry_calls: dict[EmittedCheck, list[EntryCall]] = {}
        if compile_result.ok:
            reconciliation = join(
                verify_result, compile_result, program=program, file=file,
                resolved_modules=resolved_modules)
            answers, entry = reconciliation.answers, reconciliation.entry
            entry_calls = reconciliation.entry_calls
        return cls(compile_result.emitted_checks, verify_result.obligations,
                   compile_result.wat, answers=answers, entry=entry,
                   entry_calls=entry_calls)

    def attribute(self, trial: TrialResult, decl: ast.FnDecl) -> None:
        """Set *trial*'s ``status``, ``attribution`` and ``refutes``.

        *decl* is the function under test.  A trap that refutes nothing and
        is not unattributed keeps the status ``_run_trials`` gave it.
        """
        kind = trial.trap_kind
        if kind not in _OBLIGATED_TRAP_KINDS:
            trial.attribution = (
                f"no obligation describes a trap of kind {kind or 'unknown'}")
            return
        if not trial.trap_frames:
            _unattributed(trial, f"{kind}, with no frame to say where it fired")
            return
        fired_in = trial.trap_frames[0][0]
        boundary = f"{decl.name}$exn_boundary"
        # A function that transfers to itself by `return_call` leaves one
        # frame for every hop, the trial's own call and each inner one alike
        # (#1851: a split function's body and its entry are shown once), so
        # its frames cannot say the trap fired at the trial's own call.
        at_entry = fired_in == decl.name and not self._transfers_to_itself(
            decl.name) and all(
            builtin or name == boundary
            for name, builtin in trial.trap_frames[1:]
        )
        checks = self._checks.get((fired_in, kind), [])
        if at_entry:
            kept = [c for c in checks if c not in self._entry]
            if checks and not kept:
                # Only an entry check of the kind is left to have fired.
                _unattributed(trial, (
                    f"{kind} at the entry of '{decl.name}', whose arguments "
                    f"satisfy its precondition in the verifier's model and "
                    f"fail the compiled check of it"
                ))
                return
            checks = kept
        if not checks:
            _unattributed(trial, (
                f"{kind} in '{fired_in}', where the module records no check "
                f"of that kind"
            ))
            return

        reach = self.reachable(decl.name)
        read = [(check, *self._read(check, reach)) for check in checks]
        if all(state == "proved" for _, state, _ in read):
            trial.status = "refuted"
            trial.refutes = _unique(r for _, _, rs in read for r in rs)
            trial.attribution = "contradicts the Tier 1 proof of " + (
                " and ".join(
                    _describe_obligation(r, decl.name) for r in trial.refutes))
            return
        if all(state == "not proved" for _, state, _ in read):
            guarded = _unique(r for _, _, rs in read for r in rs)
            trial.attribution = (
                "the runtime check of an obligation the verifier did not "
                "prove: " + " and ".join(
                    _describe_obligation(r, decl.name) for r in guarded))
            return
        spans = " or ".join(
            (f"{check.line}:{check.column}" if check.line
             else "an unlocated check") + f" ({state})"
            for check, state, _ in read)
        _unattributed(trial, f"{kind} at {spans} in '{fired_in}'")

    def _read(
        self, check: EmittedCheck, reach: set[str] | None = None,
    ) -> tuple[str, list[ProofObligation]]:
        """One check's standing: ``proved`` or ``not proved`` (with the
        records it stands for), ``proved and not proved`` when it stands for
        both, or ``no obligation recorded`` when the relation joins it to no
        record.

        A check can stand for several records — a parameter's guard for each
        call's argument, a measure's for the clause and each tail call,
        several records of one kind at one node, as for each component of a
        destructure — and is the runtime half of one of them, which no record
        says.  When some are proved and some not, the check is neither a
        proof's nor a guard's, and every record is kept (PR #1634 review).

        *reach* is the run a trial makes (:meth:`reachable`).  An entry check
        read with it stands for the calls written in those functions alone,
        and a reached call with no record makes it ``no obligation
        recorded``, or ``recorded and unrecorded`` beside records: a proof
        no record names may be what it stands for."""
        if reach is not None and check in self._entry:
            calls = [call for call in self._entry_calls.get(check, ())
                     if call.callers & reach]
            records = _unique(
                r for call in calls for r in call.records
                if r.kind not in _BOOKKEEPING_KINDS)
            if not calls or any(not call.records for call in calls):
                if not records:
                    return "no obligation recorded", []
                return "recorded and unrecorded", records
            return _standing(records)
        return _standing(self._answers.get(check, []))

    def proof_clauses(
        self, decl: ast.FnDecl, file: str | None,
    ) -> tuple[list[str], list[str]]:
        """*decl*'s proved contract clauses, split into those a runtime check
        in the module stands for and those none does, each as the source
        states it.

        The clauses are what a trial of the function can contradict: each
        `ensures` that is not `true`, the function's one `decreases`
        (`FnDecl.decreases`), each `assert` in the body, and a refined return
        type.  A clause no check stands for — an `ensures` over a `String` or
        `Array` result, which code generation cannot express, or one it
        cannot compile — fails no trial, so a run that passes says nothing
        about it.  The `requires` clauses are not among them: the arguments
        are generated to satisfy them.

        A clause's records are the ones located at the clause; whether a
        check stands for one is the relation's to say, wherever the check
        stands: a refined return's records sit at the body's value, or at
        the components and elements the function builds where it returns,
        and its guard at the return type.
        """
        checked: list[str] = []
        unchecked: list[str] = []

        def proved(node: ast.Node, kind: str) -> list[ProofObligation]:
            span = node.span
            if span is None:
                return []
            records = [
                r for r in self._records.get((file, span.line, span.column), [])
                if r.kind == kind and r.fn_name == decl.name
            ]
            return records if records and all(
                r.status == "verified" for r in records) else []

        def stands_for(records: list[ProofObligation]) -> bool:
            return any(id(r) in self._answered for r in records)

        clauses: list[tuple[ast.Node, str]] = [
            (contract, "ensures") for contract in decl.contracts
            if isinstance(contract, ast.Ensures)
            and not (isinstance(contract.expr, ast.BoolLit)
                     and contract.expr.value)
        ]
        if decl.decreases is not None:
            clauses.append((decl.decreases, "decreases"))
        clauses += [(node, "assert") for node in walk_nodes(decl.body)
                    if isinstance(node, ast.AssertExpr)]
        for node, kind in clauses:
            records = proved(node, kind)
            if records:
                (checked if stands_for(records) else unchecked).append(
                    _describe_obligation(records[0], decl.name))

        # The refined return: checked when a check stands for each place a
        # record of it sits.
        parts = [found for node in _returned_parts(decl.body)
                 if (found := proved(node, "refine_bind"))]
        if parts:
            (checked if all(stands_for(found) for found in parts)
             else unchecked).append(
                "the refinement of its return type "
                f"`{ast.format_type_expr(decl.return_type)}`")
        return checked, unchecked

    def exercises(self, decl: ast.FnDecl, file: str | None) -> bool:
        """Whether a run of *decl* can test anything the verifier proved.

        True when one of its own proved clauses has a check, or when its run
        — its body, a closure it calls, a callee, transitively — reaches any
        check that can stand for a proved obligation: one the relation joins
        to a record the stream reports ``verified``, or one it joins to no
        record outside a runtime function, whose record may be a proof the
        stream does not hold (a callee's precondition check, at a call whose
        precondition was discharged).  Left out are its own entry checks,
        which the attribution sets aside on the trial's own call because the
        arguments are generated to satisfy them; a runtime function's checks
        the relation joins to nothing; and a check joined only to records
        the verifier did not prove.  A function for which this is False can
        refute nothing, and is reported not exercised rather than run.
        """
        if self.proof_clauses(decl, file)[0]:
            return True
        reach = self.reachable(decl.name)
        for check in self._all_checks:
            if check.function not in reach or (
                    check.function == decl.name and check in self._entry):
                continue
            state, _ = self._read(check, reach)
            if state == "not proved" or (
                    state == "no obligation recorded" and check.prelude):
                continue
            return True
        return False

    def _transfers_to_itself(self, name: str) -> bool:
        """Whether the module's function *name* (its body, where it is split
        into an entry and a body) leaves by a `return_call` to itself."""
        own = {SYMBOL_PREFIX + name, SYMBOL_PREFIX + name + BODY_SUFFIX}
        transfer = re.compile(
            rf"\breturn_call \$(?:{'|'.join(map(re.escape, own))})(?=\s|$)")
        headers = list(re.finditer(r"^\s*\(func \$(\S+)", self._wat,
                                   re.MULTILINE))
        for n, header in enumerate(headers):
            if header.group(1) not in own:
                continue  # another function's tail call of this one
            end = (headers[n + 1].start() if n + 1 < len(headers)
                   else len(self._wat))
            if transfer.search(self._wat, header.end(), end):
                return True
        return False

    def reachable(self, start: str) -> set[str]:
        """The WASM functions a call of *start* can run: *start*, and every
        function it calls, directly or through the closure table, and so on
        transitively.  Without the module's text, *start* alone."""
        graph = self._call_graph()
        seen = {start}
        stack = [start]
        while stack:
            for callee in graph.get(stack.pop(), ()):
                if callee not in seen:
                    seen.add(callee)
                    stack.append(callee)
        return seen

    def _call_graph(self) -> dict[str, set[str]]:
        """Each function the module text defines, and the functions its body
        can call: every ``call`` and ``return_call`` target, and, where it
        holds a ``call_indirect``, every function in the closure table."""
        if self._graph is None:
            headers = list(_WAT_FUNC.finditer(self._wat))
            table = {
                name
                for line in self._wat.splitlines()
                if line.lstrip().startswith("(elem")
                for name in _WAT_NAME.findall(line)
            }
            graph: dict[str, set[str]] = {}
            for n, header in enumerate(headers):
                end = (headers[n + 1].start() if n + 1 < len(headers)
                       else len(self._wat))
                body = self._wat[header.end():end]
                # A split function's entry and body are one node (#1851):
                # its checks are recorded under the declaration's name.
                callees = {name.removesuffix(BODY_SUFFIX)
                           for name in _WAT_CALL.findall(body)}
                if "call_indirect" in body:
                    callees |= table
                # A declaration's `$:alloc` and the runtime's `$alloc` are
                # one node (#1694): it holds what either body calls, so a
                # reach never loses a declaration's callees.
                graph.setdefault(header.group(1).removesuffix(BODY_SUFFIX),
                                 set()).update(callees)
            self._graph = graph
        return self._graph


#: A function definition in the module text, as code generation writes one.
_WAT_FUNC = re.compile(r"^\s*\(func \$:?([^\s()]+)", re.MULTILINE)
#: A direct call, and a tail call, to a function the module defines (an
#: import's name matches too, and is in no body of the graph).
_WAT_CALL = re.compile(r"\b(?:return_call|call) \$:?([^\s()]+)")
_WAT_NAME = re.compile(r"\$:?([^\s()]+)")


def _returned_parts(expr: ast.Expr) -> list[ast.Expr]:
    """The nodes where a function's returned value is formed: *expr*, the
    value of a block, each branch of an `if` and arm of a `match`, and each
    component of a tuple or element of an array literal built there, where
    the verifier records a refined return type's predicates."""
    out: list[ast.Expr] = [expr]
    if isinstance(expr, ast.Block):
        out += _returned_parts(expr.expr)
    elif isinstance(expr, ast.IfExpr):
        out += _returned_parts(expr.then_branch)
        out += _returned_parts(expr.else_branch)
    elif isinstance(expr, ast.MatchExpr):
        for arm in expr.arms:
            out += _returned_parts(arm.body)
    elif isinstance(expr, ast.ConstructorCall) and expr.name == "Tuple":
        for arg in expr.args:
            out += _returned_parts(arg)
    elif isinstance(expr, ast.ArrayLit):
        for element in expr.elements:
            out += _returned_parts(element)
    return out


def _unattributed(trial: TrialResult, where: str) -> None:
    trial.status = "unattributed"
    trial.attribution = f"trap not attributable to an obligation: {where}"


def _standing(records: list[ProofObligation]) -> tuple[str, list[ProofObligation]]:
    """What *records*, the ones a check stands for, make of it: ``no
    obligation recorded``, ``proved``, ``not proved``, or ``proved and not
    proved`` (``_TrapIndex._read``)."""
    if not records:
        return "no obligation recorded", []
    if all(r.status == "verified" for r in records):
        return "proved", records
    if all(r.status != "verified" for r in records):
        return "not proved", records
    return "proved and not proved", records


def _unique(records: Iterable[ProofObligation]) -> list[ProofObligation]:
    """*records* without repeats, in order — by identity, since an
    obligation record is mutable and so unhashable."""
    seen: set[int] = set()
    out: list[ProofObligation] = []
    for record in records:
        if id(record) not in seen:
            seen.add(id(record))
            out.append(record)
    return out


def _describe_obligation(record: ProofObligation, tested: str) -> str:
    """One obligation, named as the source states it."""
    owner = "" if record.fn_name == tested else f" of '{record.fn_name}'"
    if record.kind in _CONTRACT_KINDS:
        return f"{record.kind}({record.expr_text}){owner}"
    return (
        f"the {record.kind} obligation on `{record.expr_text}` "
        f"(line {record.line}){owner}"
    )


def render_args(args: dict[str, bool | int | float | str]) -> str:
    """A trial's arguments in the slot form `_run_trials` names them by,
    each value as its literal (#1768): the one rendering of a trial's
    arguments, which the text report and E703 both print."""
    if not args:
        return "no arguments"
    return ", ".join(
        f"{slot} = {literals.value_text(value)}"
        for slot, value in args.items()
    )


@dataclass(frozen=True)
class _AssumedPremise:
    """The `assume` statements a refuted proof rests on (spec §6.2.6), and
    what the tester knows of them on the trial's arguments."""

    verdict: str
    """``"violated"``: these arguments violate one of them, evaluated at the
    head of the function under test.  ``"satisfied"``: they satisfy every
    one, so none is the cause.  ``"trusted"``: not known — an `assume` in a
    callee, after a binding, or inside a branch, or one whose predicate does
    not translate."""

    named: str
    """The statements, as the description names them."""


def _assumed_premise(
    trial: TrialResult,
    decl: ast.FnDecl,
    declarations: dict[tuple[str | None, str, str], ast.FnDecl],
    alias_env: AliasEnv,
    *,
    typed: TypedProgram | None = None,
) -> _AssumedPremise | None:
    """The `assume` statements in the declarations that own *trial*'s
    refuted records, or None when they hold none.

    The verifier takes an `assume` on trust (W003), so a false one lets it
    prove what the program then violates — no defect of the verifier.  The
    tester says these arguments violate one only where it evaluates it on
    them: a statement at the head of the function under test, before any
    binding, whose slots are therefore its parameters.
    """
    found: list[tuple[ast.FnDecl, ast.AssumeExpr]] = []
    for record in trial.refutes:
        owner = declarations.get((record.file, record.owner, record.fn_name))
        if owner is None:
            continue
        for node in walk_nodes(owner.body):
            if isinstance(node, ast.AssumeExpr) and not any(
                    node is seen for _, seen in found):
                found.append((owner, node))
    if not found:
        return None

    def name(owner: ast.FnDecl, node: ast.AssumeExpr) -> str:
        line = f" at line {node.span.line}" if node.span is not None else ""
        where = "" if owner is decl else f", in '{owner.name}'"
        return f"`assume({ast.format_expr(node.expr)})`{line}{where}"

    held = [
        _assume_on_arguments(decl, node, trial, alias_env, typed=typed)
        if owner is decl else None
        for owner, node in found
    ]
    violated = [entry for entry, ok in zip(found, held) if ok is False]
    if violated:
        return _AssumedPremise(
            "violated", " and ".join(name(*entry) for entry in violated))
    verdict = "satisfied" if all(ok is True for ok in held) else "trusted"
    return _AssumedPremise(
        verdict, " and ".join(name(*entry) for entry in found))


def _assume_on_arguments(
    decl: ast.FnDecl,
    assume: ast.AssumeExpr,
    trial: TrialResult,
    alias_env: AliasEnv,
    *,
    typed: TypedProgram | None = None,
) -> bool | None:
    """Whether *assume* holds on *trial*'s arguments: True, False, or None
    where it cannot be told.

    Told only for a statement at the head of *decl*'s body, after no
    binding, so that its slots are the parameters the arguments fill, and
    only when its predicate translates.
    """
    for stmt in decl.body.statements:
        if isinstance(stmt, ast.ExprStmt) and stmt.expr is assume:
            break
        if not isinstance(stmt, ast.ExprStmt):
            return None
    else:
        return None
    with _about_inputs_of(decl):
        env = _declare_param_vars(
            decl, _get_param_types(decl, alias_env), alias_env, typed=typed)
        if env is None:
            return None
        predicate = env.smt.translate_expr(assume.expr, env.slot_env)
    values = list(trial.args.values())
    if not isinstance(predicate, z3.BoolRef) or len(values) != len(env.z3_vars):
        return None
    pairs: list[tuple[z3.ExprRef, z3.ExprRef]] = []
    for var, bt, value in zip(env.z3_vars, env.var_types, values):
        if bt == BOOL:
            pairs.append((var, z3.BoolVal(bool(value))))
        elif bt == STRING:
            term = literals.string_term(str(value))
            if term is None:
                return None
            pairs.append((var, term))
        elif bt == FLOAT64:
            pairs.append((var, z3.FPVal(
                float(value),
                var.sort(),  # pragma: no mutate — equivalent: a `Float64` parameter's sort is z3's default FP sort, FPSort(11, 53), the one FPVal takes without it
            )))
        else:
            pairs.append((var, z3.IntVal(int(value))))
    answer = z3.simplify(z3.substitute(predicate, *pairs))
    return True if z3.is_true(answer) else False if z3.is_false(answer) else None


_REFUTATION_HEAD = (
    "`vera test --distrust` runs the functions the verifier proved, compiled "
    "with the runtime checks code generation emits whatever the tier.  The "
    "check that failed stands for an obligation the verifier discharged at "
    "Tier 1"
)


def _refutation_explanation(premise: _AssumedPremise | None) -> tuple[str, str]:
    """E703's rationale and fix, by what is known of an `assume` the proof
    rests on.  The verifier is blamed outright only where no `assume` is
    known to be false."""
    if premise is not None and premise.verdict == "violated":
        return (
            _REFUTATION_HEAD + ", from premises that include the `assume` "
            "the description names, which the verifier takes on trust rather "
            "than proving (W003, spec §6.2.6).  The trial's arguments satisfy "
            "the function's `requires` and violate that `assume`, so the "
            "proof was built on a premise that is false here, and this trial "
            "cannot tell whether the verifier is also wrong.",
            "Replace the `assume` with something the verifier proves or the "
            "program checks: a `requires` the callers must establish, so "
            "`vera verify` proves it at every call site, or an explicit "
            "branch on the condition.  An `assume` is for a fact the verifier "
            "cannot reach on its own; one these arguments violate is not a "
            "fact.",
        )
    if premise is not None and premise.verdict == "trusted":
        return (
            _REFUTATION_HEAD + ", from premises that include the `assume` "
            "the description names, which the verifier takes on trust rather "
            "than proving (W003, spec §6.2.6).  If the values that reach the "
            "`assume` violate it, the proof was built on a premise that is "
            "false there, and the program is wrong; if they satisfy it, the "
            "proof and the compiled program disagree, which is a soundness "
            "defect in Vera.",
            "Check the `assume` the description names against the values "
            "that reach it.  If they violate it, replace it with a `requires` "
            "the callers must establish, or an explicit branch on the "
            "condition.  If they satisfy it, this is a soundness defect in "
            "Vera: report it at https://github.com/aallan/vera/issues/new "
            "with this program and the arguments above.",
        )
    return (
        _REFUTATION_HEAD + ", and the trial's arguments satisfy the "
        "function's `requires` in the verifier's own model, so the proof and "
        "the compiled program disagree: unless an `assume` the proof rests "
        "on is false, the verifier proved something about a program other "
        "than the one that runs.",
        "If a callee this proof relies on contains an `assume`, check that "
        "first: an `assume` is taken on trust (W003), so a false one lets "
        "the verifier prove a contract the program then violates.  Otherwise "
        "this is a soundness defect in Vera, not in the program: report it "
        "at https://github.com/aallan/vera/issues/new with this program and "
        "the arguments above.  Until it is fixed, treat the obligation as "
        "checked at run time rather than proved: the compiled program "
        "carries the check, so it traps here instead of continuing past the "
        "violation.",
    )


def _refutation_description(
    fn_name: str, trial: TrialResult, premise: _AssumedPremise | None,
) -> str:
    """The E703 description: the proof, the arguments, the trap, and any
    `assume` the proof rests on."""
    one = len(trial.refutes) == 1
    what = " and ".join(
        _describe_obligation(r, fn_name) for r in trial.refutes)
    trap = trial.message.splitlines()[0] if trial.message else trial.trap_kind
    rests = ""
    if premise is not None:
        rests = {
            "violated": (
                f"; the proof rests on {premise.named}, which these "
                f"arguments violate"),
            "satisfied": (
                f"; the proof also rests on {premise.named}, which these "
                f"arguments satisfy"),
            "trusted": (
                f"; the proof rests on {premise.named}, which the verifier "
                f"takes on trust (W003)"),
        }[premise.verdict]
    return (
        f"Tier 1 proof refuted in '{fn_name}': {what} "
        f"{'was proved' if one else 'were each proved'}, but the trial on "
        f"{render_args(trial.args)} failed {'it' if one else 'one of them'} "
        f"at run time: {trap}{rests}"
    )


def _trials(n: int) -> str:
    return f"{n} trial{'' if n == 1 else 's'}"


def _no_check_reason(clauses: list[str]) -> str:
    """Why *clauses*, proved, are not exercised: no check stands for them."""
    return "code generation emits no runtime check for " + ", ".join(
        f"`{clause}`" for clause in clauses)


def _trial_reason(
    proved: bool, run: int, refuted: int, findings: list[TrialResult],
    unchecked: list[str],
) -> str:
    """The ``reason`` of a function trials ran against.  *unchecked* names
    the proved clauses no check stands for, which no trial tested."""
    if not proved:
        return "Tier 3 contract (runtime check)"
    gap = (
        f"; {_no_check_reason(unchecked)}, so no trial tests "
        f"{'it' if len(unchecked) == 1 else 'them'}"
        if unchecked else ""
    )
    if refuted:
        return f"Tier 1 proof contradicted by {refuted} of {_trials(run)}{gap}"
    if not findings:
        return f"Tier 1, the proof held under {_trials(run)}{gap}"
    unattributed = sum(1 for t in findings if t.status == "unattributed")
    return (
        f"Tier 1, {len(findings)} of {_trials(run)} failed, none on a check "
        f"shown to be proved"
        + (f" ({unattributed} unattributed)" if unattributed else "")
        + gap
    )


def _record_unrun(
    results: list[FunctionTestResult],
    summary: TestSummary,
    fn_name: str,
    reason: str,
    proved: bool,
    distrusted: bool,
) -> None:
    """Record a target no trial ran: a skip, or a proof left unexercised.

    A proved function `--distrust` cannot run keeps its Tier-1 category — the
    proof stands, untested — with the reason it was not run, rather than
    being demoted to ``"skipped"``.  By default a proved function reaches
    here only when the generator cannot serve it, and is skipped as before,
    its ``proved`` flag still set.
    """
    if proved and distrusted:
        summary.verified += 1
        results.append(FunctionTestResult(
            fn_name=fn_name,
            category="verified",
            reason=f"Tier 1, not exercised: {reason}",
            trials_run=0,
            trials_passed=0,
            trials_failed=0,
            failures=[],
            proved=True,
        ))
        return
    summary.skipped += 1
    results.append(FunctionTestResult(
        fn_name=fn_name,
        category="skipped",
        reason=reason,
        trials_run=0,
        trials_passed=0,
        trials_failed=0,
        failures=[],
        proved=proved,
    ))


def _ungenerable_reason(decl: ast.FnDecl, alias_env: AliasEnv) -> str:
    """Why the generator has no input for *decl*, a function skipped for its
    parameters: it is generic, or a parameter's type is one it does not
    encode."""
    if decl.forall_vars:
        return "it is generic"
    names = _unsupported_type_names(_get_param_types(decl, alias_env))
    return f"the generator encodes no {' or '.join(names)} value (see #440)"


# =====================================================================
# Function classification
# =====================================================================

def _classify_functions(
    program: ast.Program,
    verify_diagnostics: list[Diagnostic],
    obligations: list[ProofObligation],
    alias_env: AliasEnv = EMPTY_ALIAS_ENV,
    *,
    typed: TypedProgram | None = None,
) -> dict[str, tuple[str, str, ast.FnDecl, bool]]:
    """Classify each function as verified/tier3/skipped.

    Returns {name: (category, reason, decl, proved)}: *proved* says the
    verifier proved the function's contracts, whatever its category.

    *alias_env* is the checked program's naming environment, needed because
    the encodability question is asked of each parameter's RESOLVED type
    (#1216); the engine passes its own, and the default keeps every alias
    opaque for a caller that has none.
    """
    # #1375: read the OBLIGATION STREAM, the same source `verify --json`
    # reports and `summarize` counts from.  This was a re-derivation — a
    # hardcoded set of Tier-3 warning codes, with the function name recovered
    # by regex from the diagnostic's prose — and a re-derivation of a fact that
    # already exists goes stale the moment a code is added.  It had: E534
    # (#1363's demotion) was absent, so a contract this run demoted to
    # runtime-only truth read back as "Tier 1 (proved)" and was EXCLUDED from
    # trials — the one contract most in need of them.  Statuses carry
    # `fn_name` directly, so the regex goes with the list.
    #
    # Scoped to the CONTRACT kinds, which is what the diagnostic-keyed set
    # covered: only these emit a function-named Tier-3 warning, so only these
    # ever entered it.  The obligation stream is strictly wider — it also
    # carries the per-site SAFETY kinds (int_overflow, nat_bind, div_zero,
    # index_bounds, ...), which are `tier3` whenever a codegen trap rather
    # than a proof is the guard, and which mostly carry no diagnostic at all.
    # Those are not contract demotions: `abs_val` above has both its clauses
    # proved and one `int_overflow` site, and testing it would run trials
    # against a function whose contracts are already Tier 1 — where a trap the
    # guard fires legitimately scores as a falsified contract, the #1229
    # hazard the call below exists to avoid.  Keying on `kind` also outlasts
    # the code list it replaces: ObligationKind is a closed vocabulary, so a
    # new Tier-3 *code* on an existing kind (E534 was exactly that) is picked
    # up by construction.
    # #1451: `tier3_unguarded` belongs here for the same reason `tier3` does —
    # the contract was NOT proved, so reporting the function "VERIFIED (Tier
    # 1)" and skipping its trials states the opposite of what the run
    # established.  A premise set with no model demotes a whole slice to it,
    # and `vera test` was still calling such a function Tier 1 (#1457 review,
    # Medium 2).
    tier3_fns: set[str] = {
        o.fn_name
        for o in obligations
        if o.status in ("tier3", "timeout", "tier3_unguarded")
        and o.kind in _CONTRACT_KINDS
    }
    failed_fns: dict[str, str] = {}
    for diag in verify_diagnostics:
        if (
            diag.severity == "error"
            and diag.error_code in _VERIFICATION_ERROR_CODES
        ):
            name = _failed_function_name(diag)
            # First-hit wins: if a single function attracts multiple
            # verifier errors (e.g. ``ensures(false)`` produces E500
            # AND `@Nat - @Nat` produces E502 on the same body), the
            # displayed ``reason`` would otherwise depend on
            # diagnostic iteration order.  ``setdefault`` pins it to
            # whichever diagnostic the verifier emitted first.
            if name and name not in failed_fns:
                failed_fns[name] = diag.error_code or "verification error"

    result: dict[str, tuple[str, str, ast.FnDecl]] = {}

    for tld in program.declarations:
        if not isinstance(tld.decl, ast.FnDecl):
            continue
        decl = tld.decl

        # Skip private functions
        if tld.visibility != "public":
            continue

        # Generic → skip
        if decl.forall_vars:
            result[decl.name] = ("skipped", "generic function", decl)
            continue

        # Check parameter types
        param_types = _get_param_types(decl, alias_env)
        has_unsupported = any(
            base_type(pt) not in _Z3_SUPPORTED for pt in param_types
        )

        # Verifier-refuted contracts fail before any verified/tier3/skipped result.
        if decl.name in failed_fns:
            result[decl.name] = (
                "failed", f"verification error ({failed_fns[decl.name]})", decl,
            )
            continue

        # Unit-only params (no real params to test)
        if all(base_type(pt) == UNIT for pt in param_types):
            # If it has non-trivial contracts, still classify
            has_nontrivial = _has_nontrivial_contracts(decl)
            if not has_nontrivial:
                result[decl.name] = ("skipped", "trivial contracts only", decl)
                continue
            # Unit param + non-trivial contracts → Tier 1 or skip
            if decl.name in tier3_fns:
                result[decl.name] = (
                    "skipped",
                    "Tier 3 but no testable parameters",
                    decl,
                )
            else:
                result[decl.name] = ("verified", "Tier 1 (proved)", decl)
            continue

        # Unsupported param types → skip
        if has_unsupported:
            unsupported_names = _unsupported_type_names(param_types)
            result[decl.name] = (
                "skipped",
                f"cannot generate {', '.join(unsupported_names)} inputs (see #440)",
                decl,
            )
            continue

        # Trivial contracts only → skip
        if not _has_nontrivial_contracts(decl):
            result[decl.name] = ("skipped", "trivial contracts only", decl)
            continue

        # Tier 3 → test, unless the generator cannot honour the precondition.
        # #1229: a constraint the SMT layer defers on reaches the solver as
        # nothing at all, so the inputs may violate it, the compiled function
        # traps on its own guard, and the trial loop scores that trap as a
        # falsified contract — a generator limitation reported as a broken
        # program, which spec §0.3 forbids.  Asked only here, where the answer
        # can change an outcome: by default a Tier-1 function is never
        # exercised, so an untranslatable clause on one costs nothing and
        # demoting it to "skipped" would throw away a proof.  `--distrust`
        # exercises it, so the engine asks there — and keeps the proof,
        # reporting it "verified" and not exercised, rather than skipped.
        if decl.name in tier3_fns:
            with _about_inputs_of(decl):
                blockers = _untranslatable_input_constraints(
                    decl, param_types, alias_env, typed=typed,
                )
            if blockers:
                result[decl.name] = (
                    _UNTRANSLATABLE_CATEGORY,
                    _untranslatable_skip_reason(blockers),
                    decl,
                )
                continue
            result[decl.name] = (
                "tier3", "Tier 3 contract (runtime check)", decl,
            )
            continue

        # Has non-trivial contracts and all proved → verified
        result[decl.name] = ("verified", "Tier 1 (proved)", decl)

    # Whether the verifier proved a function's contracts is a fact of the
    # stream, read for EVERY listed function, not only the ones the generator
    # can serve (PR #1634 review): a generic function, or one with a
    # parameter type the generator does not encode, is skipped above in
    # either mode, and its proof read as no proof because of the skip.  The
    # same three facts decide the "verified" category, which is this flag on
    # a function whose inputs can be generated.
    return {
        name: (category, reason, decl,
               name not in failed_fns and name not in tier3_fns
               and _has_nontrivial_contracts(decl))
        for name, (category, reason, decl) in result.items()
    }


def _failed_function_name(diag: Diagnostic) -> str | None:
    """Extract the function responsible for a verifier error diagnostic.

    Private — used internally by ``_classify_functions`` and by the
    engine's ``unlisted_errors`` computation.  ``vera/cli.py`` reads
    the resulting structured count via ``TestSummary.unlisted_errors``
    rather than calling this helper directly.  Returns ``None`` when
    the diagnostic's description doesn't include an attributable
    function name (defensive — the verifier always emits these in
    the expected shape, but the regex match is checked).
    """
    if diag.error_code == "E501":
        # E501 text mentions both callee and caller:
        # "Call to 'callee' in function 'caller' may violate...".
        m = re.search(r"in function '(\w+)'", diag.description)
        if m:
            return m.group(1)

    # E500: "Postcondition does not hold in function 'fn'."
    m = re.search(r"in function '(\w+)'", diag.description)
    if m:
        return m.group(1)

    # E502: "@Nat subtraction in 'fn' may underflow."
    m = re.search(r"in '(\w+)'", diag.description)
    if m:
        return m.group(1)

    return None


def _has_nontrivial_contracts(decl: ast.FnDecl) -> bool:
    """Check if a function has a non-trivial requires/ensures, or a measure."""
    if decl.decreases is not None:
        return True
    for contract in decl.contracts:
        if isinstance(contract, (ast.Requires, ast.Ensures)):
            if not (
                isinstance(contract.expr, ast.BoolLit) and contract.expr.value
            ):
                return True
    return False


def _get_param_types(decl: ast.FnDecl, alias_env: AliasEnv) -> list[Type]:
    """The semantic type of each parameter, as the CHECKER resolves it (#1216).

    One resolution, :func:`vera.naming.resolve_type_expr`, against the naming
    environment of the module that declared *decl* — narrowed by the
    function's own ``forall`` variables, which shadow same-named module
    aliases exactly as they do for the checker.  The pre-#1216 derivation
    matched a parameter's SYNTACTIC head against ``PRIMITIVES``, so
    ``type Cnt = Int`` never reached ``Int``: every alias-typed signature was
    classified un-encodable and skipped (E701) although its resolved type is
    ordinary Z3-encodable ``Int``.

    Resolving is not the same as being encodable: an ADT, a function type, a
    type variable and an unresolvable expression all resolve to types
    :data:`_Z3_SUPPORTED` does not contain, and the caller still skips them —
    now by the resolved answer rather than by the spelling.
    """
    scope = fn_slot_scope(alias_env, decl.forall_vars)
    return [naming.resolve_type_expr(te, scope) for te in decl.params]


# =====================================================================
# Z3 input generation
# =====================================================================

@dataclass
class _GenEnv:
    """The Z3 declarations a function's parameters make (#1229 helper).

    Shared by :func:`_generate_inputs` and
    :func:`_untranslatable_input_constraints` so the question "can this
    constraint be translated?" is asked against exactly the declarations the
    generator will translate it against.  Answered from a second, separately
    built context, the two could disagree — and a disagreement here is a
    function reported as testable whose precondition the generator then
    ignores, which is #1229.
    """

    smt: SmtContext
    scope: AliasEnv
    slot_env: SlotEnv
    z3_vars: list[z3.ExprRef]
    var_types: list[Type]


def _about_inputs_of(
    decl: ast.FnDecl,
) -> contextlib.AbstractContextManager[None]:
    """The scope of what the solver is asked to find *decl*'s inputs."""
    return waiting.about_inputs_of(decl.name, decl.span)


def _declare_param_vars(
    decl: ast.FnDecl,
    param_types: list[Type],
    alias_env: AliasEnv,
    *,
    typed: TypedProgram | None = None,
) -> _GenEnv | None:
    """Declare one Z3 variable per parameter, range-bounded.

    Returns None if any parameter type is outside :data:`_Z3_SUPPORTED`.

    Names every variable in the function's own slot scope — the module
    environment narrowed by its ``forall`` variables (#1216), the same
    narrowing the checker applies before it binds these parameters.  The SMT
    context gets the SAME narrowed scope (#1208): it is what
    ``_translate_slot_ref`` resolves a ``requires`` clause's ``@T.n`` against,
    so handing it the un-narrowed env would look up under a key the bind side
    never pushed — exactly once a ``forall`` variable shadows a same-named
    module alias.

    A construction in a clause is a term of the sort of the type the checker
    gave it, read off *typed* (:func:`vera.verifier.construction_type`), as
    in the verifier's context (#1525); with no typed program none translates.
    """
    for pt in param_types:
        if base_type(pt) not in _Z3_SUPPORTED:
            return None

    scope = fn_slot_scope(alias_env, decl.forall_vars)
    smt = SmtContext(timeout_ms=_INPUTS_TIMEOUT_MS, alias_env=scope)
    # The inputs' ranges and the `requires` are what this context is for,
    # and its solver is queried directly, so they are asserted bare.
    smt.open_entry()
    if typed is not None:
        from vera.verifier import construction_type
        smt._constructed_type_hook = partial(construction_type, typed)
    slot_env = SlotEnv()
    z3_vars: list[z3.ExprRef] = []
    var_types: list[Type] = []  # base types for each var

    for param_te, param_ty in zip(decl.params, param_types):
        bt = base_type(param_ty)
        type_name = _type_expr_to_slot_name(param_te, scope)
        slot_idx = _count_slots(slot_env, type_name)
        z3_name = f"@{type_name}.{slot_idx}"

        if bt == NAT:
            var = smt.declare_nat(z3_name)
        elif bt == BOOL:
            var = smt.declare_bool(z3_name)
        elif bt == BYTE:
            var = smt.declare_int(z3_name)
            smt.solver.add(var >= 0)
            smt.solver.add(var <= 255)
        elif bt == STRING:
            var = smt.declare_string(z3_name)
            smt.solver.add(z3.Length(var) <= _MAX_STRING_LEN)
        elif bt == FLOAT64:
            var = smt.declare_float64(z3_name)
        else:
            # Int
            var = smt.declare_int(z3_name)

        slot_env = slot_env.push(type_name, var)
        z3_vars.append(var)
        var_types.append(bt)

    # Bound Int/Nat to i64-safe range
    for var, bt in zip(z3_vars, var_types):
        if bt == INT:
            smt.solver.add(var >= -_I64_BOUND)
            smt.solver.add(var <= _I64_BOUND)
        elif bt == NAT:
            smt.solver.add(var <= _I64_BOUND)

    return _GenEnv(
        smt=smt, scope=scope, slot_env=slot_env,
        z3_vars=z3_vars, var_types=var_types,
    )


def _conjuncts(expr: ast.Expr) -> list[ast.Expr]:
    """*expr* split at its top-level ``&&``, left to right.

    Conjunct granularity is what makes the #1229 skip reason actionable: a
    clause is untranslatable as a whole the moment ONE of its conjuncts is, so
    quoting the clause would name the translatable half as a blocker too.
    """
    if isinstance(expr, ast.BinaryExpr) and expr.op == ast.BinOp.AND:
        return _conjuncts(expr.left) + _conjuncts(expr.right)
    return [expr]


def _untranslatable_input_constraints(
    decl: ast.FnDecl,
    param_types: list[Type],
    alias_env: AliasEnv,
    *,
    typed: TypedProgram | None = None,
) -> list[str]:
    """The input-shaping constraints the SMT layer cannot translate (#1229).

    Each entry is a rendered expression the generated inputs are REQUIRED to
    satisfy and which the solver will never be told about, so any input it
    produces may violate it — and the compiled function's own entry guard then
    traps, which the trial loop scores as a contract failure.  A correct
    program reported ``19/20 passed, 1 failed`` that way.

    Two sources, one rule.  A ``requires`` conjunct is the reported one:
    ``string_length`` over a non-literal is deliberately untranslatable (#802 —
    Vera counts UTF-8 bytes, Z3's ``Length`` counts code points, and Z3's
    string theory has no byte-length operator), so ``requires(string_length(x)
    > 0)`` constrains nothing and ``_seed_boundaries`` offers ``""``.  A
    refined PARAMETER's predicate is the same defect one door over: it is part
    of the parameter's type rather than of its contract, so no clause states
    it, and codegen emits it as an entry guard all the same.

    The detection is the MECHANISM, not a list of built-ins: it asks the SMT
    layer and believes the answer.  The tester's context is deliberately bare —
    no ``_fn_lookup``, no ADT registry — so a great deal more than
    ``string_length`` defers here (every call to a user function, every
    built-in without an explicit translation branch, every quantifier), and a
    hand-maintained list would have been incomplete the day it was written.

    A constraint whose term reads a stand-in with no known value is one of
    them (#509): the solver would choose that value freely, so an input it
    produces may still violate the constraint.

    An empty list means every constraint translated — the generator can honour
    the whole precondition, and the trials it runs mean what they say.
    """
    env = _declare_param_vars(decl, param_types, alias_env, typed=typed)
    if env is None:
        # Unsupported parameter types; the `cannot generate <T> inputs` skip
        # already covers this function and names the types.
        return []

    smt = env.smt

    def stated(expr: ast.Expr, slots: SlotEnv) -> bool:
        term = smt.translate_expr(expr, slots)
        return term is not None and not smt.reads_unknown(term)

    blockers: list[str] = []
    for param_te, var in zip(decl.params, env.z3_vars):
        parts = naming.refinement_binder_parts(param_te, env.scope)
        if parts is None or parts.base_is_refinement:
            continue
        if not stated(
                parts.predicate, SlotEnv().push(parts.binder_name, var)):
            blockers.append(ast.format_expr(parts.predicate))

    for contract in decl.contracts:
        if not isinstance(contract, ast.Requires):
            continue
        for conjunct in _conjuncts(contract.expr):
            if isinstance(conjunct, ast.BoolLit) and conjunct.value:
                continue  # trivial `true` constrains nothing by design
            if not stated(conjunct, env.slot_env):
                blockers.append(ast.format_expr(conjunct))
    return blockers


def _untranslatable_skip_reason(blockers: list[str]) -> str:
    """The skip line for a function blocked by *blockers* (#1229).

    Mirrors the ``cannot generate <T> inputs (see #440)`` taxonomy: name the
    blocker, not merely the outcome.  "skipped" on its own would be no more
    actionable than the wrong FAILED it replaces.
    """
    quoted = ", ".join(f"`{b}`" for b in blockers)
    return f"cannot generate inputs satisfying {quoted} (see #1229)"


def _generate_inputs(
    decl: ast.FnDecl,
    param_types: list[Type],
    count: int,
    alias_env: AliasEnv = EMPTY_ALIAS_ENV,
    *,
    typed: TypedProgram | None = None,
) -> list[list[int | float | str]] | None:
    """Generate test inputs from requires() clauses via Z3.

    Returns None if any parameter type is unsupported.
    Returns empty list if precondition is unsatisfiable.

    Callers reach here only after :func:`_untranslatable_input_constraints`
    has come back empty, so every constraint below translates and the
    ``is not None`` guards are the belt to that braces (#1229).
    """
    return _generate_inputs_and_search(
        decl, param_types, count, alias_env, typed=typed)[0]


def _generate_inputs_and_search(
    decl: ast.FnDecl,
    param_types: list[Type],
    count: int,
    alias_env: AliasEnv = EMPTY_ALIAS_ENV,
    *,
    typed: TypedProgram | None = None,
) -> tuple[list[list[int | float | str]] | None, z3.CheckSatResult | None]:
    """:func:`_generate_inputs`, with how the search ended beside the inputs.

    The second element is the solver's answer to the last check of the
    diversity loop, or None when it never ran.  With no input at all, that
    answer says why: ``unsat`` means no input within the generator's bounds
    satisfies the precondition, while ``unknown`` means the solver gave up,
    and nothing is established either way.
    """
    env = _declare_param_vars(decl, param_types, alias_env, typed=typed)
    if env is None:
        return None, None
    smt, scope, slot_env = env.smt, env.scope, env.slot_env
    z3_vars, var_types = env.z3_vars, env.var_types

    # 3b. Refinement membership.  A refined parameter's predicate is part of
    # its TYPE, not of its contract, so no `requires` clause states it — and
    # codegen emits it as an entry guard that traps on a violating argument.
    # Since #1216 a refined alias reaches here (a refinement is unwritable in
    # parameter position, so an alias is the only way to have one), and an
    # unconstrained generator would manufacture arguments the guard rejects
    # and report the trap as a contract failure.  The binder comes from
    # `vera.naming`, so the predicate's own `@Base.n` resolves onto this
    # variable under exactly the name codegen's guard pushes it under.
    #
    # The binder is the SOLE slot in scope (spec §2.6): the checker isolates
    # the scope stack for the predicate rather than pushing onto it
    # (`_check_one_refinement_predicate`), so translating against a FRESH
    # `SlotEnv` rather than the accumulated one keeps this side to the same
    # rule.  Pushing onto the accumulated env instead let a `@Base.1` in the
    # predicate capture a sibling parameter's variable — a constraint the
    # emitted guard never checks.  The checker rejects such a predicate
    # (E130) so no check-clean program reaches it; isolating here means a
    # future scoping change cannot turn that into a silent wrong constraint.
    for param_te, var in zip(decl.params, z3_vars):
        parts = naming.refinement_binder_parts(param_te, scope)
        if parts is None or parts.base_is_refinement:
            continue
        membership = smt.translate_expr(
            parts.predicate, SlotEnv().push(parts.binder_name, var),
        )
        if membership is not None:
            smt.assume_everywhere(membership)

    # 4. Translate requires() clauses to Z3 constraints
    for contract in decl.contracts:
        if not isinstance(contract, ast.Requires):
            continue
        if isinstance(contract.expr, ast.BoolLit) and contract.expr.value:
            continue  # skip trivial requires(true)
        z3_expr = smt.translate_expr(contract.expr, slot_env)
        if z3_expr is not None:
            smt.assume_everywhere(z3_expr)
        # Untranslatable clauses never reach here: `_classify_functions` skips
        # the function first, naming the conjunct (#1229).  Dropping one
        # silently is what let the generator manufacture inputs the
        # precondition forbids and score the resulting trap as a failure.

    # What the constraints above read of a built-in's call on known values
    # (#509), which the search below, a solver of its own, is given with them.
    smt.solver.add(*smt.known_facts([]))

    # 5. Collect inputs: boundary seeding + diversity loop
    inputs: list[list[int | float | str]] = []
    seen: set[tuple[int | float | str, ...]] = set()

    # The search runs in a fresh context (#1785): each model it reads is
    # a function of the precondition, not of the terms the process freed
    # before, so the trial list is too.
    # What cannot be carried there is not searched for.
    try:
        solver = solver_in_fresh_context(smt.solver, smt._timeout_ms)
    except CannotCarry:
        return [], z3.unknown
    z3_vars = solver.crossing.there(z3_vars)
    # #1978: the `vera_f64_rem` applications a model is checked at, found
    # once.  Nothing added below holds one of its own (a seed or a blocking
    # clause equates a parameter with a constant; a refinement round states
    # an application already here, or one over constants that it equates
    # with the exact remainder, so no model can disagree there), so the set
    # is the same at every check, and a search over a function with none
    # does no walk per model.
    apps = float_rem_apps(solver.assertions())

    # Boundary seeding
    _seed_boundaries(solver, z3_vars, var_types, inputs, seen, apps)

    # Diversity loop
    search: z3.CheckSatResult | None = None
    while len(inputs) < count:
        # #1978: a model is an input only where it agrees with a symbolic
        # `Float64` `%` (`vera_f64_rem`) at the points it reads.
        result, refined = refined_check(solver, solver.check(), apps)
        search = result
        if result != z3.sat or refined is None:
            break  # unsat or unknown → stop

        model = refined
        values = _extract_values(model, z3_vars, var_types)
        key = tuple(values)
        if key not in seen:
            seen.add(key)
            inputs.append(values)

        # Add blocking clause to get diverse inputs
        block = z3.Or([
            var != model.evaluate(var, model_completion=True)
            for var in z3_vars
        ])
        solver.add(block)

    return inputs, search


def _seed_boundaries(
    solver: FreshSolver,
    z3_vars: list[z3.ExprRef],
    var_types: list[Type],
    inputs: list[list[int | float | str]],
    seen: set[tuple[int | float | str, ...]],
    apps: Sequence[z3.ExprRef],
) -> None:
    """Try boundary values for each parameter.  *apps* are the
    `vera_f64_rem` applications in *solver*'s assertions (`refined_check`)."""
    for i, (var, bt) in enumerate(zip(z3_vars, var_types)):
        if bt == STRING:
            for sval in _BOUNDARY_STRING:
                term = literals.string_term(sval)
                assert term is not None, sval  # noqa: S101 — ASCII seeds
                [term] = solver.crossing.there([term])
                solver.push()
                solver.add(var == term)
                found, model = refined_check(solver, solver.check(), apps)
                if found == z3.sat and model is not None:
                    values = _extract_values(model, z3_vars, var_types)
                    key = tuple(values)
                    if key not in seen:
                        seen.add(key)
                        inputs.append(values)
                solver.pop()
            continue

        if bt == FLOAT64:
            for fval in _BOUNDARY_FLOAT64:
                solver.push()
                # #797: Float64 is a FloatingPoint sort now, so constrain with an
                # FP literal at the var's sort (a Real literal is a sort
                # mismatch).  Structural `==` pins the exact value.
                solver.add(var == z3.FPVal(fval, fps=var.sort(), ctx=var.ctx))
                found, model = refined_check(solver, solver.check(), apps)
                if found == z3.sat and model is not None:
                    values = _extract_values(model, z3_vars, var_types)
                    key = tuple(values)
                    if key not in seen:
                        seen.add(key)
                        inputs.append(values)
                solver.pop()
            continue

        boundaries: list[int | bool]
        if bt == BOOL:
            boundaries = list(_BOUNDARY_BOOL)
        elif bt == BYTE:
            boundaries = list(_BOUNDARY_BYTE)
        elif bt == NAT:
            boundaries = list(_BOUNDARY_NAT)
        else:
            boundaries = list(_BOUNDARY_INT)

        for ival in boundaries:
            solver.push()
            if bt == BOOL:
                solver.add(var == z3.BoolVal(ival, var.ctx))
            else:
                solver.add(var == ival)

            found, model = refined_check(solver, solver.check(), apps)
            if found == z3.sat and model is not None:
                values = _extract_values(model, z3_vars, var_types)
                key = tuple(values)
                if key not in seen:
                    seen.add(key)
                    inputs.append(values)
            solver.pop()


def _extract_values(
    model: z3.ModelRef,
    z3_vars: list[z3.ExprRef],
    var_types: list[Type],
) -> list[int | float | str]:
    """Extract Python values from a Z3 model."""
    values: list[int | float | str] = []
    for var, bt in zip(z3_vars, var_types):
        val = model.evaluate(var, model_completion=True)
        if bt == BOOL:
            # Convert to 0/1 for WASM
            values.append(1 if z3.is_true(val) else 0)
        elif bt == STRING:
            values.append(literals.z3_string(val))
        elif bt == FLOAT64:
            values.append(literals.z3_float(val))
        else:
            values.append(int(str(val)))
    return values


# =====================================================================
# Test execution
# =====================================================================

def _run_trials(
    compile_result: object,
    fn_name: str,
    inputs: list[list[int | float | str]],
    param_types: list[Type],
    decl: ast.FnDecl,
    alias_env: AliasEnv,
) -> list[TrialResult]:
    """Execute test trials against the compiled WASM module.

    Labels each argument in the function's own slot scope — the module
    environment narrowed by its ``forall`` variables (#1216) — so a reported
    failure names the argument the way the source's own `@T.n` references do.
    """
    from vera.codegen import execute

    scope = fn_slot_scope(alias_env, decl.forall_vars)

    # Each parameter's label is the slot reference the source names it by:
    # `@T.0` is the LAST parameter of type `T` (De Bruijn order,
    # DE_BRUIJN.md), so a parameter's index counts the parameters of its type
    # after it (#1757).  The arguments keep the parameters' order, which
    # `_assume_on_arguments` reads by position.
    names = [_type_expr_to_slot_name(te, scope) for te in decl.params]
    labels = [
        f"@{name}.{names[k + 1:].count(name)}" for k, name in enumerate(names)
    ]

    results: list[TrialResult] = []
    bases = [base_type(pt) for pt in param_types]
    for args in inputs:
        # The function is called with the WebAssembly values; the trial
        # records the Vera values, which every report prints (#1768).
        arg_dict: dict[str, bool | int | float | str] = {
            label: bool(value) if bt == BOOL else value
            for label, value, bt in zip(labels, args, bases)
        }

        try:
            execute(compile_result, fn_name=fn_name, args=args)  # type: ignore[arg-type]
            results.append(TrialResult(
                fn_name=fn_name, args=arg_dict,
                status="pass", message="",
            ))
        except RuntimeError as e:
            # A trial fails only on a contract the program broke; any other
            # trap is an error.  Classified by the trap's kind, never by its
            # message (#1479): a site message quotes program text, so an
            # index into the string "contract" read as a contract failure.
            kind = getattr(e, "kind", "")
            status = "fail" if kind == "contract_violation" else "error"
            frames = getattr(e, "frames", None) or []
            results.append(TrialResult(
                fn_name=fn_name, args=arg_dict,
                status=status, message=str(e), trap_kind=kind,
                trap_frames=[(fr.func, fr.is_builtin) for fr in frames],
            ))
        except Exception as e:  # pragma: no cover — defensive: execute() wraps every trap  # noqa: BLE001
            results.append(TrialResult(
                fn_name=fn_name, args=arg_dict,
                status="error", message=str(e),
            ))

    return results


# =====================================================================
# Helpers
# =====================================================================

def _type_expr_to_slot_name(te: ast.TypeExpr, alias_env: AliasEnv) -> str:
    """The slot-binding name of *te*, as the checker binds it (#1208).

    Delegates to :func:`vera.naming.slot_name` against the checked program's
    naming environment, so a generated input is labelled with the slot name
    the source's own `@T.n` references resolve to (`@Option<Int>.0` for a
    parameter written `@Option<Cnt>`).  Already total: an unresolvable type
    expression renders `"?"`, which is the tester's contract.
    """
    return naming.slot_name(te, alias_env)


def _count_slots(env: SlotEnv, type_name: str) -> int:
    """Count how many slots exist for a type name."""
    stack = env._stacks.get(type_name, [])
    return len(stack)
