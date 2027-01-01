"""Vera contract verifier — Z3-backed contract checking.

Verifies that function contracts (requires/ensures/decreases) are
semantically valid using the Z3 SMT solver.  Consumes a type-checked
Program AST and produces diagnostics with counterexamples.

Tier 1: decidable fragment (QF_LIA + length + Boolean).
Tier 3: graceful fallback for unsupported constructs.

See spec/06-contracts.md for the full verification specification.
"""

from __future__ import annotations

import contextlib
import enum
import math
import re
import weakref

import z3

from collections.abc import Callable, Iterable, Iterator, Mapping
from dataclasses import dataclass, field, replace
from dataclasses import fields as ast_fields
from fractions import Fraction
from collections.abc import Sequence
from functools import lru_cache
from typing import TYPE_CHECKING, Any, ClassVar, Literal, NamedTuple, cast
from typing import TypeVar as _TypeVar

from vera import ast, binders, carriers, fold, narrowing, naming, waiting
from vera.callgraph import CallGraph, computation_calls
from vera.environment import AdtInfo, ConstructorInfo, FunctionInfo, TypeEnv
from vera.monomorphize import collect_nested_generic_decls
from vera.binding import DeclId, Linked
from vera.binding import with_linked_predicates as _with_linked_predicates

if TYPE_CHECKING:
    from vera.disclosure import (
        DisclosureSite,
        ModuleDisclosureIndex,
        ModuleManifest,
    )
    from vera.resolver import ResolvedModule
    from vera.typed import Instance, TypedProgram
from vera.errors import Diagnostic, locate, locate_at
from vera.obligations import table as obligation_table
from vera.obligations.core import (
    ObligationKind,
    ObligationStatus,
    ProofObligation,
    expr_text_for,
)
from vera.naming import (
    EMPTY_ALIAS_ENV, AliasEnv, alias_env_from_environment,
)
from vera.builtin_domains import contract_owed
from vera.slots import (
    fn_scopes,
    fn_slot_scope,
    substitute_parameters,
)
from vera.tail_position import compute_tail_call_sites
from vera.smt import (
    BOOL_OPS,
    SCREEN_TIMEOUT_MS,
    AxiomKind,
    CalleeScope,
    CallKey,
    CallNode,
    Counterexample,
    RangedValue,
    Refuted,
    RefutationStore,
    SlotEnv,
    SmtContext,
    SmtResult,
    SortKind,
    MODELLED_BASES,
    Weak,
    byte_range,
    evaluation_order,
    resolve_timeout_ms,
    strip_refinements,
)
from vera.lowering import tail_resume_arg
from vera.waiting import WatchedSolver
from vera.types import (
    BOOL,
    BYTE,
    FLOAT64,
    INT,
    NAT,
    STRING,
    UNIT,
    AdtType,
    EffectRowType,
    FunctionType,
    PrimitiveType,
    PureEffectRow,
    RefinedType,
    Type,
    TypeVar,
    UnknownType,
    base_type,
    contains_typevar,
    pretty_type,
    state_cell_decl_equal,
    substitute,
    types_equal,
)


#: Budget for #1451's FIRST premise-consistency stage, in milliseconds,
#: capped by the run's own query budget so `--timeout-ms 100` is not silently
#: widened.  Stage 1 asks the whole premise set, quantified facts included,
#: and a contradiction that propagates is refuted here in single-digit
#: milliseconds even under `decreases` rank axioms.  What it must NOT do is
#: spend the discharge budget confirming SATISFIABILITY under those axioms:
#: that needs MBQI, answers `unknown` whatever it is given, and measured
#: +90.5 s over the corpus with 10 s of it per recursive-ADT function.  Stage
#: 2 is where the budget goes instead.
_PREMISE_CHECK_TIMEOUT_MS = SCREEN_TIMEOUT_MS

#: Node budget for the quantifier scan of one premise.  A term too large to
#: scan is treated as quantified, which keeps it out of stage 2's subset --
#: the conservative direction, since a subset is only sound to refute on when
#: everything in it really is a premise.
_QUANTIFIER_SCAN_NODES = 20_000

#: Reported by :py:meth:`_uninterpreted_symbols` when the scan above ran
#: out of budget.  Not a legal Vera or SMT name, so it can never collide
#: with a symbol a program introduces, and it is read by NAME rather than
#: through a set intersection (#1457 review).
_TRUNCATED_SCAN = "\x00truncated"

# i64 range bounds for the #798 integer-overflow obligation.  @Int is a signed
# 64-bit machine integer and @Nat its non-negative half (spec §2.2), so both
# wrap at these boundaries at runtime (and, per #798, now trap).
_I64_MIN = -(2**63)
_I64_MAX = 2**63 - 1

#: The E506 reason shared by the two sub-pattern sites whose SCRUTINEE the SMT
#: layer cannot project (#1251).  Nothing about the predicate or its base is at
#: fault there — the field the predicate is about was never formed — so saying
#: "outside Z3's decidable fragment" pointed the reader at the wrong thing.
#: Why a `@Nat` narrowing refuted only over a placeholder is Tier 3 (#1480
#: review): the E504/`tier3` record's reason, beside the #1460 refinement one.
_PLACEHOLDER_NARROWING_REASON = (
    "the value being narrowed is, or embeds, a placeholder for a `let`, "
    "destructure or `match` binder the SMT layer could not translate, and "
    "some value that placeholder could take is non-negative, so the "
    "countermodel names no value the program can produce"
)

#: Its refinement twin: the E506 / `tier3` reason of a refinement narrowing
#: refuted only over a placeholder, at a projected sub-pattern bind and at a
#: payload a call argument's type refines (#1480 review).
_PLACEHOLDER_REFINEMENT_REASON = (
    "the value being narrowed is, or embeds, a placeholder for a `let`, "
    "destructure or `match` binder the SMT layer could not translate, and "
    "the predicate holds for some value that placeholder could take, so the "
    "countermodel names no value the program can produce"
)

_RECURSIVE_POSITION_REASON = (
    "a recursive position of a data type is held to its type's nested "
    "refinements at every level below it, and only a value already known to "
    "have that type there, or a construction every level of which meets "
    "it, is known to meet them"
)

_OPAQUE_SCRUTINEE_REASON = (
    "the matched value is opaque to the SMT layer, so its field could not be "
    "projected and the predicate was never given a value to reason about"
)

#: The site names of two `nat_bind` fallbacks.  `_record_nat_bind_tier3`
#: reads no site, so the names are kept out of the methods that pass them:
#: a mutation of the text inside one is equivalent by construction.
_CLOSURE_RETURN_SITE = "closure return"
_SUBPATTERN_BIND_SITE = "ADT sub-pattern bind"

def _round_half_away(value: Fraction) -> int:
    """The integer nearest to *value*, a tie away from zero: `round`'s
    rule (spec §9.6.9, #1978), exactly.  Python's own `round` takes a tie
    to the even neighbour, so it is not this."""
    magnitude = math.floor(abs(value) + Fraction(1, 2))
    return magnitude if value >= 0 else -magnitude


class _FloatConversion(NamedTuple):
    """How one built-in reaches `i64.trunc_f64_s` (#807, #1480)."""

    #: The rounding step before the truncation, over the exact value.
    #: `round` takes a tie away from zero (spec §9.6.9, #1978), which is
    #: `_round_half_away`; `int` truncates toward zero.
    rounding: Callable[[Fraction], int]
    #: That step as the compiled code spells it, for the E529 rationale.
    step: str


#: Every built-in whose translation truncates a `@Float64` with the trapping
#: `i64.trunc_f64_s` — `float_to_int`, and the three rounding built-ins after
#: their rounding instruction.  The obligation is over the value the
#: truncation receives.  `float_to_string` truncates nothing: it prints every
#: `Float64` (spec §9.6.11, #1978).
_FLOAT_CONVERSIONS: dict[str, _FloatConversion] = {
    "float_to_int": _FloatConversion(int, ""),
    "floor": _FloatConversion(math.floor, "`f64.floor` then "),
    "ceil": _FloatConversion(math.ceil, "`f64.ceil` then "),
    "round": _FloatConversion(
        _round_half_away, "rounding to the nearest integer, a tie away from zero, then "),
}


#: The Fix for an operation a refinement predicate cannot evaluate (#1480).
_PREDICATE_FIX = (
    "A refinement predicate is evaluated on any value of its base type, so "
    "each operation in it must be defined for all of them.  Evaluate the "
    "operation only where it is defined, behind the condition it needs — "
    "`{ @Int | @Int.0 != 0 && 100 / @Int.0 > 1 }` evaluates the division "
    "only where the divisor is not zero, as an `if` in the predicate "
    "evaluates only the branch its condition selects — or rewrite the "
    "predicate without it (`@Int.0 >= 1 && @Int.0 <= 50`)."
)


class BlockBindingPolicy(enum.Enum):
    """What a block's `let` does to the slot env when its RHS cannot translate.

    Every reader of a block agrees while the RHS DOES translate: the value is
    pushed under the binding's slot name, so a later expression resolves the
    slot to what the block bound and not to a same-named outer.  They diverge
    only when translation fails, and each divergence is a property of what
    that reader is FOR — so the policy is named at the call site and the
    derivation is written once, here.

    Four inline variants of this used to sit in four Block branches.  They
    agreed exactly where it did not matter and differed exactly where it did,
    which is how the construction descent came to read a block tail's slot
    against the enclosing env: it carried no variant at all (#1452 review).
    """

    HALT = "halt"
    """Stop reading the block here.

    For `_collect_top_level_assert_facts`, which harvests facts to ASSUME.
    Past an untranslatable binding the env is uncertain, and a fact assumed
    against an uncertain env is an unchecked assumption — the one direction
    that turns a missing fact into an unsound one.
    """

    OPAQUE_SHADOW = "opaque_shadow"
    """Bind a TRACKED fresh const: of the stale outer's sort when the binding
    shadows one, else of the declared type's.

    For readers that record obligations against the value (the primitive-op
    walker, and the construction descent).  A stale same-type outer is the
    dangerous case: `let @Int = random_int(...)` over a parameter carrying
    `requires(@Int.0 > 0)` would otherwise discharge the block-local value's
    predicate from the PARAMETER's bound — a Tier-1 claim about a value the
    verifier never knew.  Tracking the const as an opaque shadow is what
    routes an operand that IS one to Tier 3 instead of a false E526/E502 on
    its unconstrained value.
    """

    FRESH_VAR = "fresh_var"
    """Mint a fresh var for the binding, of whatever type it has.

    A scalar's carries the declared type's invariant.  A type with no scalar
    sort (an ADT, `Array`, `Tuple` or `Map`) takes a fresh const of the sort
    of the outer binding it shadows, which has the same slot name and so the
    same sort (#1524 review).  With no outer binding nothing is pushed,
    because no later reference can then name a wrong value.  That const is
    TRACKED as an opaque shadow, so a refinement binding refuted over it
    takes the #1460 re-ask rather than an E505 on a value the program never
    produces; the scalar var is not tracked (#1470).

    For `_discharge_binding_rows`, which needs a slot to exist for
    every binding whether or not the RHS translated, so a later `@Nat`
    narrowing obligates against the binding's own type rather than a stale
    outer's value.  Deliberately NOT seeded with the resolved source type
    beyond that invariant: a fresh var is disconnected from the value, so
    asserting more would be an unchecked assumption.

    And for `_walk_for_calls`, the `decreases` walk (#1492), which
    translates each recursive call's arguments in the env it has built: a
    binding left out of it would move every later slot of its type onto an
    outer value, and a measure proved against that value is a claim about a
    call the program does not make (`let @Nat = get(()); f(@Nat.0 - 1)`
    proved `decreases(@Nat.0)` over the PARAMETER, and the guard trapped on
    the first call).  Its consumers also record from what it found (the
    measure a tail call evaluates, #1480), so it binds under
    `_placeholders_tracked`: the scalar var is tracked too, and an
    obligation over it falls to Tier 3 rather than being refused on its
    unconstrained value.  The invariant is what the termination proof
    needs from a `@Nat` binding (`callee_measure >= 0`).
    """


@dataclass(frozen=True)
class ArmContext:
    """What one `match` arm means to a walk that descends it.

    Three things, and they are three because three separate derivations
    answer them: the slot env the arm binds (`SmtContext._bind_pattern`),
    when the arm runs (`SmtContext.arm_condition`), and the facts the arm's pattern
    ESTABLISHES (`_subpattern_source_facts`).  Carrying
    them as one value is what stops a reader taking two of the three, which
    is the #1403 shape: the walk that discharges every body `assert` bound
    the pattern and pushed the discriminant and never asked for the facts.

    Built only by :py:meth:`ContractVerifier._enter_match_arm`.
    """

    env: SlotEnv
    condition: z3.ExprRef
    facts: tuple[object, ...]

    def assuming(self, base: Sequence[object]) -> list[object]:
        """*base* plus what this arm establishes."""
        return [*base, *self.facts]


class BelowHead(NamedTuple):
    """The outcome of a refinement row below a value's head
    (`ContractVerifier._decide_below_head`)."""

    status: str
    counterexample: Counterexample | None
    #: Why a ``tier3`` one is undecided; empty for the rest.
    reason: str
    refuted: Refuted = "input"


@dataclass
class _FnFrame:
    """One function under `_verify_fn`: its declaration, the rows the table
    lists for it, and the records made for it (#1836)."""

    decl: ast.FnDecl
    rows: list[obligation_table.Row] | None
    made: list[ProofObligation] = field(default_factory=list)
    #: The value rows the binding walk reached and no step discharged,
    #: each with its node: left to their check once every position of the
    #: function is done (`_leave_hand_down_rows`).
    hand_down: list[tuple[ast.Expr, list[obligation_table.Row]]] = field(
        default_factory=list)
    #: Each site of rows below a value's head, with the value the binding
    #: walk met it at and the outcome decided there (#1542 rule 3), for the
    #: sweep that records every such row no position discharged
    #: (`ContractVerifier._sweep_below_head`).
    below_head: list[tuple[ast.Expr, list[obligation_table.Row],
                           BelowHead]] = field(
        default_factory=list)
    #: The keys of the values those rows take (computed once).
    below_head_keys: set[object] | None = None
    #: The ids of the rows below the head of a `match` arm's binders: each
    #: is decided inside its own arm, under the arm's facts
    #: (`ContractVerifier._note_arm_below_head`), not at the scrutinee.
    below_head_in_arm: set[int] = field(default_factory=set)
    #: The narrowing rows' values, by the key of the node the translation
    #: meets them at, each with the constructor steps down to the narrowed
    #: component (#1897, `ContractVerifier._note_narrowing`).
    narrowed_at: dict[
        object, list[tuple[tuple[tuple[str, int], ...], bool]]] | None = None
    #: The nodes whose term holds a narrowed value, as the translation meets
    #: them, so a built-in's result over one is narrowed too, each with
    #: whether every narrowed value it holds is established (checked).
    narrowed_nodes: dict[object, bool] = field(default_factory=dict)
    #: The term each node translated to, by the node's key and the identity
    #: of the environment it was translated under (the same node translates
    #: under several where a clause or a callee body is inlined), with that
    #: environment kept alive beside it (`ContractVerifier._holds_narrowed`).
    met: dict[tuple[object, int], tuple[SlotEnv, object]] = field(
        default_factory=dict)
    #: Whether the table holds a narrowing row with no check
    #: (`_holds_unchecked_narrowing`), computed once.
    unchecked_narrowing: bool | None = None
    #: The ids of the call results `_note_minted`'s call rule decided at the
    #: call, which a reference to the result reads as the call left them.
    linked_results: set[int] = field(default_factory=set)


class _Path(NamedTuple):
    """Where a verifier walk reads a position: the premises its rows are
    handed there and the slots in scope.  The context of the walks built on
    `vera.fold.contexts`.

    The conditions of the branches a position stands in are not here: every
    walk holds them on ``smt._path_conditions`` while it reads the position
    (`SmtContext.branch`, through `_path_if`, `_path_binary` and each walk's
    `match` transition), which is where `SmtContext._guard_fact` finds what a fact learned there holds
    under.  A walk that kept them here learned its facts bare (#2072)."""

    facts: list[object]
    env: SlotEnv
    #: How many of ``smt._path_conditions``, from the first, belong to the
    #: code around the clause or the closure body the position stands in,
    #: whose recursive calls are not proved from them (`_path_closure`).
    around: int = 0

    @staticmethod
    def fresh(around: int = 0) -> _Path:
        """THE context of a handler clause's body and `with` update and of a
        closure's body: no slots and no facts.  Such a body binds slots of
        its own over the enclosing ones (a clause the operation's arguments
        and the handler state, a closure its parameters), and a closure can
        run in another activation than the one that built it; the walks
        model none of that (#779, #1492), so the body is read with nothing
        it could prove from an enclosing binding.  Every call and every
        obligation there is still found.

        For the §6.4.3 walk (#779) a slot reference inside never resolves
        onto an outer same-named slot, which could prove a FALSE Tier-1
        against the outer function's facts: every slot-dependent obligation
        falls to the honest Tier-3 leg (codegen's unconditional traps back
        div/index, and the lifted closure's interior guards back the
        binding sites), while a literal-only shape still classifies exactly
        (a manifest `5 / 0` is a loud E526, matching direct position).
        Captured array bounds stay Tier-3 pending the Tier-2 work in #427.
        The path conditions on ``smt._path_conditions`` are not this
        context's and stay as the enclosing walk left them."""
        return _Path([], SlotEnv(), around)


class RecursiveCall(NamedTuple):
    """One recursive call site, as `_collect_recursive_calls` finds it."""

    #: The declaration the walk's *match* resolved the call to, whose
    #: measure the call is compared against.
    callee: ast.FnDecl
    args: tuple[ast.Expr, ...]
    #: ``smt._path_conditions`` as the walk held them at the call
    #: (`ContractVerifier._held_at`).
    path_conds: list[object]
    #: The slot env at the call, after the `let`s that precede it.
    env: SlotEnv
    #: The call, by its target's link name (#1694).
    node: ast.FnCall | ast.ModuleCall
    #: How many of ``path_conds`` prove nothing of the call (`_Path.around`).
    around: int


@dataclass(frozen=True)
class EvaluatedAt:
    """An evaluated position that is not the function body (#1480).

    Code generation evaluates more than a body: the `decreases` measure at
    entry and on a self-recursive tail call's captured arguments, and every
    refinement predicate at each guard of its type.  The walks that obligate
    a body's operations are run over those expressions too, and this says
    which one is being walked, so an obligation recorded there, and the
    diagnostic beside it, name the place the check actually runs.

    Set only by :py:meth:`ContractVerifier._walk_evaluated`, for the
    duration of one walk.
    """

    #: ``"measure"`` (the measure at function entry), ``"measure_call"``
    #: (the measure evaluated on a tail call's arguments, before the call),
    #: or ``"predicate"`` (a refinement predicate, at its declaration).
    position: str
    #: The recursive call, for ``"measure_call"``: an obligation discharged
    #: under that call site's facts is located there, as a call-site
    #: precondition is, so two sites stay two obligations.
    call: ast.FnCall | ast.ModuleCall | None = None
    #: The refinement type, rendered, for ``"predicate"``.
    type_text: str = ""
    #: The declaration the refinement belongs to, for ``"predicate"``.
    owner: str = ""


@dataclass(frozen=True)
class ArgumentTarget:
    """What one argument of a call binds into: its formal, resolved (#1706).

    Derived once per (argument, formal) pair by
    :py:meth:`ContractVerifier._argument_targets` and read twice: by the
    binding-obligation walk, which obligates the argument against the
    targets it NARROWS into, and by the call translation's guard, which
    assumes the callee's facts only under the argument meeting every target
    (:py:meth:`ContractVerifier._call_binding_facts`).  One derivation, so
    the guard and the obligations cannot come to read the formal two ways.
    """

    arg: ast.Expr
    #: The refinement the formal is, a generic one's instantiation included
    #: (:py:meth:`ContractVerifier._refined_binding_target`), or None.
    refined: Type | None
    #: Whether the formal is a `@Nat`, concrete or instantiated, a
    #: refinement of one included (:py:meth:`ContractVerifier._nat_binding_target`).
    nat: bool
    #: The type to read refinements written INSIDE the formal off, when it
    #: carries any (:py:meth:`ContractVerifier._nested_refinement_formal`).
    nested: Type | None
    #: The type the callee's parameter is declared at, a generic one's
    #: instantiation included (the same resolution as *nested*), or None:
    #: what the callee's proof assumed of it is the guard (#1928).
    declared: Type | None


@dataclass(frozen=True)
class ParameterPremise:
    """What a function's proof assumes of a parameter's value (#1928).

    Built by :py:meth:`ContractVerifier._parameter_premise` and read twice:
    by the function's own proof, which assumes it of the parameter
    (:py:meth:`ContractVerifier._declared_type_facts`), and by a call, which
    assumes the callee's facts only under the argument meeting all of it
    (:py:meth:`ContractVerifier._call_binding_facts`).  One function, so the
    guard cannot come to be less than what the callee assumed.
    """

    #: The head refinement's predicates, whatever the base (#1696).
    head: list[z3.ExprRef]
    #: The refinements written inside the type (#1430).
    nested: list[z3.ExprRef]
    #: What the type states at every position besides (#1814).
    invariant: list[z3.ExprRef]
    #: The ids of the *invariant* facts beyond what every query requires
    #: of an argument (#1928): what the type states of a value by
    #: representation (an `Int`'s range, a `Nat`'s upper bound) or by
    #: construction (a `Nat`'s `>= 0` inside the type, every `nat_bind` row
    #: having a check), at every position, an element quantifier holding
    #: only these included.  A head `Nat`'s `>= 0` and a refinement over a
    #: data type inside the type (whose rows can have no check, E506) are
    #: not: every query requires them, as main's guard did a nested
    #: scalar refinement.  The range parts alone are what a call omits
    #: from its guard for a component of the caller's parameter: a
    #: refinement below the head can have no check, so it is omitted only
    #: where the caller holds it literally.
    ranges: frozenset[int]

    def facts(self) -> list[z3.ExprRef]:
        """Every fact, as the function's own proof assumes them."""
        return [*self.head, *self.nested, *self.invariant]

    def range_free(self) -> list[z3.ExprRef]:
        """What a call's guard requires of an argument for every query
        (#1928): the head refinement's predicates, a head `Nat`'s `>= 0`,
        the refinements nested in the formal, a refinement over a data type
        inside it (and an element quantifier holding one).  An argument that
        reaches its
        call is a value, in range by its own evaluation and of its type
        inside by its constructions' checks; only a query asking what a type
        states of a value may not take that as given."""
        return [*self.head, *self.nested,
                *(f for f in self.invariant if f.get_id() not in self.ranges)]

    def range_parts(self) -> list[z3.ExprRef]:
        """What the type states of a value by representation or by
        construction (an `Int`'s range, a `Nat`'s upper bound, a `Nat`'s
        `>= 0` inside the type), which only a query asking that also
        requires (an `int_overflow`, `nat_sub` or `nat_bind` row's;
        :py:meth:`SmtContext.check_valid`, *in_range*)."""
        return [f for f in self.invariant if f.get_id() in self.ranges]


@dataclass(frozen=True)
class RefinementDeclaration:
    """One refinement type written in a program, and where (#1480)."""

    node: ast.RefinementType
    #: The declaration it is written in: a type alias, a `data` or effect
    #: declaration, or a function (its signature or its body).
    owner: ast.Decl
    #: For a function owner, the `where` ancestry it sits under, outermost
    #: first — the scope a call in its predicate resolves in.
    enclosing: tuple[ast.FnDecl, ...] = ()


def refinement_declarations(
    program: ast.Program,
) -> Iterator[RefinementDeclaration]:
    """Every ``{ @T | P }`` written anywhere in *program*, each once.

    Enumerated from the AST by field, not from a list of the positions a
    refinement may occupy, because spec §2.6 names a dozen of them — alias
    bodies, signatures, constructor fields, operation signatures, `let` and
    destructure annotations, match binders, quantifier binders, handler
    state, a type argument at any depth — and every one is a type some guard
    may evaluate.  A refinement nested inside another's base or predicate is
    yielded too: it is a type of its own.
    """
    for tld in program.declarations:
        yield from _refinements_in(tld.decl, ())


def _refinements_in(
    decl: ast.Decl, enclosing: tuple[ast.FnDecl, ...],
) -> Iterator[RefinementDeclaration]:
    for node in _refinement_nodes(decl):
        yield RefinementDeclaration(node, decl, enclosing)
    if isinstance(decl, ast.FnDecl):
        for helper in decl.where_fns or ():
            yield from _refinements_in(helper, (*enclosing, decl))


def _refinement_nodes(root: ast.Node) -> Iterator[ast.RefinementType]:
    """The refinement types under *root*, not descending into `where`
    helpers — each is its own declaration, with its own scope."""
    stack: list[object] = [root]
    while stack:
        item = stack.pop()
        if isinstance(item, tuple):
            stack.extend(reversed(item))
            continue
        if not isinstance(item, ast.Node):
            continue
        if isinstance(item, ast.RefinementType):
            yield item
        for f in ast_fields(item):
            if isinstance(item, ast.FnDecl) and f.name == "where_fns":
                continue
            stack.append(getattr(item, f.name))


#: A node type :meth:`ContractVerifier._as_written` hands back unchanged.
_NodeT = _TypeVar("_NodeT", bound=ast.Node)


def construction_type(typed: TypedProgram, expr: ast.Expr) -> Type | None:
    """The type the construction *expr*, a node of *typed*'s program as
    written, is modelled at in an SMT context no verifier drives (the
    tester's input generator, #1525): the checker's type of it, a type
    variable left in it at the type its position fixes, else at `Int`, as
    :meth:`ContractVerifier._constructed_type_of` models a construction of
    the program it verifies.  ``None`` for a node the check did not type."""
    own = typed.semantic_type(expr)
    if own is None:
        return None
    return _modelled_type(base_type(own), typed.target_type(expr))


def _modelled_type(own: Type, target: Type | None) -> Type:
    """*own*, the checker's type of a construction, with each type variable
    left in it at the type *target*, the type of the construction's
    position, gives that place, or at `Int` where it gives none
    (:meth:`ContractVerifier._constructed_type_of`)."""
    if isinstance(own, TypeVar):
        fixed = base_type(target) if target is not None else None
        if fixed is not None and not contains_typevar(fixed):
            return fixed
        return INT
    if isinstance(own, AdtType) and own.type_args:
        fixed = base_type(target) if target is not None else None
        if not (isinstance(fixed, AdtType) and fixed.name == own.name
                and len(fixed.type_args) == len(own.type_args)):
            fixed = None
        return AdtType(own.name, tuple(
            _modelled_type(arg, fixed.type_args[i] if fixed else None)
            for i, arg in enumerate(own.type_args)))
    return own


def _calls_in(node: object) -> Iterator[ast.Node]:
    """Every call node under *node* — the ones whose precondition the SMT
    layer checks as it translates them."""
    stack: list[object] = [node]
    while stack:
        item = stack.pop()
        if isinstance(item, tuple):
            stack.extend(item)
            continue
        if not isinstance(item, ast.Node):
            continue
        if isinstance(item, (ast.FnCall, ast.ModuleCall)):
            yield item
        for f in ast_fields(item):
            stack.append(getattr(item, f.name))


#: `@Nat` builtins that plant NO guard, and why — the CALLEE half of the guard
#: question (#1362, narrowed in #757's completion).
#:
#: The ARGUMENT half is `vera.narrowing.narrows_into_nat`, shared with codegen.
#: Both halves are needed: the same callee guards `nat_to_int(array_length(...))`
#: and guards nothing at `nat_to_int(@Nat.0)` on a handler-clause binder, so the
#: callee alone cannot settle it — and an argument that narrows is still
#: unguarded if its callee emits no check, so the argument alone cannot either.
#:
#: `string_slice` is here BY DESIGN, not as a residual: it clamps its indices to
#: `[0, len]` while still in i64 (#475), so a negative index is defined
#: behaviour rather than a trap.  Turning that into a guard would change
#: documented semantics, so the honest report is that the obligation is
#: unguarded — neutralised, not checked.  Its siblings were completed instead:
#: `nat_to_int` and `nat_to_string` now guard their narrowing arguments.
#:
#: MEASURED, not remembered: `test_nat_arg_guard_parity` derives each builtin's
#: guard from the emitted module AND from running a negative through it, and
#: fails if this set disagrees.
#: The ONE key the three `State` writes ask the guard table with — the
#: `handle` init, `put`'s argument, and a clause's `with @T = …` override
#: (#1439, R-1412 F1).  Codegen keys all three on this string; the verifier
#: recorded the first and third under names of their own, which are not in
#: the table, so both derived False and disclosed `tier3_unguarded` while
#: the guard was emitted and trapping.
#:
#: Only the GUARDEDNESS question is unified.  Each write keeps its own site
#: name in the diagnostic, because that names the position a reader has to
#: go and look at — "handler state init" tells them which of the three to
#: fix, and "State write boundary" would not.  What must not differ between
#: them is the answer about codegen, so a drop-mutation on the table entry
#: moves all three statuses with all three guards.
_STATE_WRITE_SITE = "State write boundary"

#: The three names the `State` writes carry in a DIAGNOSTIC, which is what
#: `_check_refined_binding_obligation` is handed — the guard key above is what
#: they ask the table with, and the two are deliberately different (#1439).
_STATE_WRITE_SITES = frozenset({
    _STATE_WRITE_SITE, "handler state init", "handler state update",
    "State-op argument",
})

_NAT_ARG_UNGUARDED_BUILTINS: frozenset[str] = frozenset({"string_slice"})

#: Built-ins whose ARGUMENT still crosses a prologue — the lifted closure's,
#: not the built-in's (#1430; PR #1447 review F1).
#:
#: `apply_fn` applies a closure whose parameters are compiled by
#: `_compile_lifted_closure`, and that prologue plants the same guards
#: `_compile_fn`'s does, the element walk included.  So the general rule — a
#: built-in has no prologue to guard in — has exactly this exception, and it
#: is measured rather than reasoned: for `apply_fn(fn(@Array<Pos> -> @Int) …,
#: launder([1]))` the element loop lands in `$anon_0` and a violating element
#: traps there, naming the closure's signature.
#:
#: Kept out of `_callee_guards_in_its_prologue` deliberately: that predicate
#: answers whether the CALLEE has a prologue, which is the question the sign
#: guard asks too, and `apply_fn` does not.  This names where the guard
#: actually is for the positions whose emitter follows the closure.
_ARG_GUARDED_BY_LIFTED_CLOSURE: frozenset[str] = frozenset({"apply_fn"})


def _entry_expressible(expr: ast.Expr) -> bool:
    """Whether *expr* is built only of slot references, literals and
    operators, so that reading it at a function's entry has no effect on
    the solver context (#1763).  Whether its slots mean the same there is
    the caller's test.  A division or a modulo is admitted only by a
    non-zero literal: a clause over another divisor carries an obligation
    of its own at entry (E526), which the site's path may have ruled out."""
    if isinstance(expr, (ast.SlotRef, ast.IntLit, ast.BoolLit)):
        return True
    if isinstance(expr, ast.UnaryExpr):
        return _entry_expressible(expr.operand)
    if isinstance(expr, ast.BinaryExpr):
        if expr.op in (ast.BinOp.DIV, ast.BinOp.MOD) and not (
                isinstance(expr.right, ast.IntLit) and expr.right.value != 0):
            return False
        return (_entry_expressible(expr.left)
                and _entry_expressible(expr.right))
    return False


def _plainly_int(expr: ast.Expr) -> bool:
    """Whether *expr* is `@Int` read off its own spelling: an integer
    literal (an `Int`, spec §4.2), a negation, a slot of type `Int`, or
    arithmetic other than `%` with such an operand (an arithmetic result has
    the more general operand's type).  False where it may be `@Nat` (a
    `@Nat` slot, a slot whose type is an alias, or a remainder, which is a
    `@Nat` whatever its operands) — the case that can trap below
    zero (:meth:`ContractVerifier._no_new_trap`)."""
    if isinstance(expr, ast.IntLit):
        return True
    if isinstance(expr, ast.UnaryExpr):
        return expr.op == ast.UnaryOp.NEG
    if isinstance(expr, ast.SlotRef):
        return expr.type_name == "Int" and not expr.type_args
    if isinstance(expr, ast.BinaryExpr) and expr.op in (
            ast.BinOp.ADD, ast.BinOp.SUB, ast.BinOp.MUL, ast.BinOp.DIV):
        return _plainly_int(expr.left) or _plainly_int(expr.right)
    # A remainder is a `@Nat` whatever its operands (spec §4.4, #1978), so
    # `@Int.0 % 3 - @Int.1 % 5` is the subtraction that can trap.
    return False


def _subexpressions(expr: ast.Expr) -> Iterator[ast.Expr]:
    """*expr* and every operand under it, through unary and binary
    operators: the nodes :func:`_entry_expressible` admits."""
    yield expr
    if isinstance(expr, ast.UnaryExpr):
        yield from _subexpressions(expr.operand)
    elif isinstance(expr, ast.BinaryExpr):
        yield from _subexpressions(expr.left)
        yield from _subexpressions(expr.right)


def _block_value(expr: ast.Expr) -> ast.Expr:
    """*expr*, or the value of a block that is only a value (a function's
    body ``{ @Nat.0 - 1 }``), which is the expression it stands for."""
    while isinstance(expr, ast.Block) and not expr.statements:
        expr = expr.expr
    return expr


def _mentions_a_slot(expr: ast.Expr) -> bool:
    """Whether *expr* reads a slot: a clause over constants alone says
    nothing about the inputs a precondition is for (#1763)."""
    if isinstance(expr, ast.SlotRef):
        return True
    if isinstance(expr, ast.UnaryExpr):
        return _mentions_a_slot(expr.operand)
    if isinstance(expr, ast.BinaryExpr):
        return _mentions_a_slot(expr.left) or _mentions_a_slot(expr.right)
    return False


_PARAM_SLOT = re.compile(r"@([A-Z][A-Za-z0-9_]*)\.(\d+)")


def counterexample_text(
    counterexample: Counterexample | None,
    *,
    result_name: str | None = None,
    renamed: bool = False,
) -> str:
    """The counterexample block every refutation's description carries
    (#1871): the header, then each input the refutation lists as its
    literal, then *result_name*'s value where the obligation is an
    `ensures`; empty when nothing is listed, so no header stands over
    nothing.  The one writer of the block: each emitter calls it.

    The inputs are named as the function's signature names them, the scope
    a `requires` fix is written in (spec §6.4.5).  *renamed*, where the
    diagnostic's line is in a body that binds one of those names again (a
    `let`, a `match` binder, a closure parameter), says so in the header:
    there the line reads the name as another value."""
    lines = [] if counterexample is None else counterexample.lines(result_name)
    if not lines:
        return ""
    header = ("Counterexample (the function's inputs, as its signature "
              "names them):" if renamed else "Counterexample:")
    return "\n  ".join([header, *(f"    {x}" for x in lines)])


def _param_slot_ref(name: str) -> ast.SlotRef | None:
    """The slot reference a parameter's constant is named by (``@Bool.0``),
    or ``None`` for a name with type arguments or a refinement, which a fix
    does not write from the name (#1763)."""
    match = _PARAM_SLOT.fullmatch(name)
    if match is None:
        return None
    return ast.SlotRef(match.group(1), None, int(match.group(2)))


@lru_cache(maxsize=1)
def _builtin_fn_names() -> frozenset[str]:
    """Names registered in a FRESH environment — i.e. the built-ins.

    The three-case guard rule turns on whether a callee is a builtin (whose
    translator decides) or a user function (guarded unconditionally at the call
    site), and a fresh `TypeEnv` is exactly the built-in registry.
    """
    return frozenset(TypeEnv().functions)


def _is_locally_constructed(term: object, sort: object) -> bool:
    """True when *term* is, or can be, a constructor applied HERE.

    The semantic form of the literal-scrutinee test in
    :py:meth:`ContractVerifier._subpattern_source_facts`, which asks the same
    question of the scrutinee's AST.  A `let`-bound tuple reaches the match as a
    slot reference — not syntactically a constructor call — while its Z3 term is
    still ``Tuple(@Int.0, 5)``, so only the term can answer it (#1332).

    THE BOUNDARY.  A component fact read off the declared type is sound exactly
    when something *other than the obligation under proof* established it.  A
    value produced by a call or handed in as a parameter qualifies: its own
    construction obligation was discharged in the callee's context, so its
    declared type is a fact here.  A value CONSTRUCTED in this body does not:
    its narrowing obligation is still outstanding, and assuming the fact would
    discharge that obligation with itself.

    So the question is not "is this term literally ``C(args)``" but "can this
    term be a construction performed here", and a branch joins the two: an
    ``ite`` term is a construction on whichever arm constructs.  Without the
    ``ite`` leg a branch launders the whole test — `if c then Tuple(@Int.0, 5)
    else Tuple(@Int.0, 6)` is not itself a constructor application, so the facts
    were emitted and both arms' obligations self-proved while the compiled
    program trapped (#1332 review round).

    ``any`` rather than ``all`` is a MEASURED necessity, not a preference.  The
    fact is asserted about the whole term unconditionally, so one outstanding
    arm is enough to discharge that arm's own obligation under its path
    condition.  The witness is a mixed ``ite`` over a non-generic
    single-constructor ADT — both arms genuinely share a sort, so the predicate
    is actually consulted — with the CONSTRUCTING arm in the ``else``::

        let @Box = if @Int.0 > 100 then { mk(@Int.0) } else { MkBox(@Int.0, 5) };

    Under ``all`` that verifies clean and traps at run time; under ``any`` it is
    ``violated``/E503.  The arm's position is the whole experiment: put the
    construction in the ``then`` of ``> 100`` instead and its path condition
    already implies non-negativity, so the obligation discharges legitimately
    and the shape can exhibit nothing either way.

    Its measured cost is still zero — identical shape matrix, identical corpus.

    Dropping the fact costs nothing where the other arm is grounded: whatever
    grounds it still grounds it directly.
    """
    try:
        decl = term.decl()  # type: ignore[attr-defined]
        if decl.kind() == z3.Z3_OP_ITE:
            return any(
                _is_locally_constructed(term.arg(i), sort)  # type: ignore[attr-defined]
                for i in (1, 2)
            )
        return any(
            decl == sort.constructor(i)  # type: ignore[attr-defined]
            for i in range(sort.num_constructors())  # type: ignore[attr-defined]
        )
    except (AttributeError, z3.Z3Exception):
        return False


def _is_built_here(term: object) -> bool:
    """True when *term* is, or is read out of, a construction performed here
    (#1897): :py:func:`_is_locally_constructed` widened through the
    accessors a nested pattern or a nested ``match`` reads with.

    A ``match`` on a binder of a ``let``-bound construction has a scrutinee
    like ``Link_1(Link(5, Link(@Int.0 - 1, End)))``: an accessor applied to a
    construction, which is neither a constructor application nor an ``ite``,
    so :py:func:`_is_locally_constructed` answers no.  Yet the value it reads
    is that construction's component, whose narrowing obligations are still
    outstanding, and a field fact read off its declared type reduces by the
    accessor axioms to those obligations' own goals (``Link_0(Link_1(...))
    >= 0`` IS ``@Int.0 - 1 >= 0``).  Asserted with no owner, it proved the
    field's own narrowing.

    The term is simplified before the accessor is followed, so an accessor
    of a construction is the component it names: a parameter wrapped here
    and read back out (``Link_1(Link(5, @Chain.0))``) is the parameter,
    whose facts stand, and a component that is itself a construction is
    answered as one.  Only what simplification leaves an accessor of
    something else is followed down to its argument, and an ``ite`` on
    either arm, as :py:func:`_is_locally_constructed` takes it.

    It answers yes wherever :py:func:`_is_locally_constructed` does, so it
    only withholds more.
    """
    try:
        if _is_locally_constructed(term, term.sort()):  # type: ignore[attr-defined]
            return True
        simple: Any = z3.simplify(term)
        if _is_locally_constructed(simple, simple.sort()):
            return True
        decl = simple.decl()
        if decl.kind() == z3.Z3_OP_DT_ACCESSOR:
            # An accessor simplification could not resolve: of a variable,
            # or of an `ite` whose arms differ.  It reads a value built here
            # exactly when its argument is one.
            return _is_built_here(simple.arg(0))
        if decl.kind() == z3.Z3_OP_ITE:
            return any(_is_built_here(simple.arg(i)) for i in (1, 2))
    except (AttributeError, z3.Z3Exception):
        return False
    return False


def _decl_applications(
    facts: Sequence[z3.ExprRef], decl: z3.FuncDeclRef,
) -> list[z3.ExprRef]:
    """Every application of *decl* inside *facts*, each once, in the order
    a walk from the first fact meets them (#1930: the `refines_K` atoms a
    level states)."""
    found: list[z3.ExprRef] = []
    seen: set[int] = set()
    stack: list[z3.ExprRef] = list(reversed(facts))
    while stack:
        e = stack.pop()
        if e.get_id() in seen:
            continue
        seen.add(e.get_id())
        if z3.is_app(e) and e.decl() == decl:
            found.append(e)
        stack.extend(reversed(e.children()))
    return found


def _mentions_decl(
    facts: Sequence[z3.ExprRef], decl: z3.FuncDeclRef,
) -> bool:
    """Whether *decl* is applied anywhere inside *facts*."""
    return bool(_decl_applications(facts, decl))


def _linked_alias_maps(
    program: ast.Program,
) -> tuple[dict[str, ast.TypeExpr], dict[str, tuple[str, ...]]]:
    """*program*'s own type aliases, bodies and parameters, by name."""
    aliases: dict[str, ast.TypeExpr] = {}
    params: dict[str, tuple[str, ...]] = {}
    for tld in program.declarations:
        decl = tld.decl
        if isinstance(decl, ast.TypeAliasDecl):
            aliases[decl.name] = decl.type_expr
            if decl.type_params:
                params[decl.name] = decl.type_params
    return aliases, params


# =====================================================================
# Public API
# =====================================================================

@dataclass
class VerifySummary:
    """Counts of contracts by verification outcome.

    Derived from the reified obligation stream (see :func:`summarize`) rather
    than accumulated by hand, so the fields cannot drift out of step with the
    obligations a consumer reads (#967).  ``assumptions`` is the exception to
    that sentence and is derived the same way for the same reason: no
    obligation kind maps to it, so it counts W003 diagnostics in the assembled
    stream (#1345).  It read a constant ``0`` while the code that would have
    incremented it did not exist; once §6.2.6's MUST-warning was emitted, a
    hand-kept counter promptly drifted between the warm and cold paths, so it
    is computed from the diagnostics rather than accumulated.
    """

    tier1_verified: int = 0
    tier3_runtime: int = 0
    assumptions: int = 0
    total: int = 0


def disclosed_key(name: str, owner: str) -> str:
    """The name a disclosure is recorded under: bare, or scoped to its owner.

    ONE spelling, shared by the two halves of the disclosed set — the
    obligation-derived :func:`disclosed_fn_names` and the result-derived
    ``_result_disclosed_fns`` — because the set is consulted as their UNION
    and a key spelled two ways is a member the lookup cannot find.

    A top-level name is its own key: it is visible program-wide.  A ``where``
    helper's is qualified by its top-level owner, because its bare name means
    a DIFFERENT function in every owner, and a bare key made one owner's
    tainted helper demote another owner's clean caller (#1418 review F3).
    That defect was latent in the obligation-derived half from the start and
    only became reachable when a helper first carried a disclosing obligation
    of its own; #1420 widened the reachable set to forwarding helpers, which
    is what turned the F3 cell red, but the isolated shape reproduces on
    `release/v0.2.0` before #1420 too.

    Scoping cannot LOSE a demotion that was needed, which is the direction
    that would matter.  A helper is reachable only through its owner's
    lexical chain (`_scope_fn_names`), and #1383 refuses a bare call to an
    imported module's helper, so every caller of a helper sits inside the
    owner and looks it up under this same key.  The residual is unchanged and
    still errs toward demotion: two helpers of one name under ONE owner share
    a key.
    """
    return f"{owner}\x1fwhere\x1f{name}" if owner else name


def disclosed_fn_names(
    obligations: "list[ProofObligation]",
) -> frozenset[str]:
    """Functions carrying an obligation that is neither proved nor guarded.

    ONE derivation, read by the cold `verify_program` fixpoint and by the warm
    `VerificationSession` alike (#1363, PR review).  The warm path assembles
    its stream from cached per-function slices and never called this at all,
    so `_scrutinee_is_disclosed_call` answered False and warm proved at Tier 1
    from facts cold withheld — a warm/cold divergence in the one direction
    that matters, the warm answer being the more generous.

    Two statuses qualify:

    * ``tier3_unguarded`` — the honest bucket for a site nothing guards
      (#1362 having stopped an unguarded site from claiming ``tier3``); and
    * ``tier3`` carrying ``E534`` — an obligation this mechanism demoted,
      because it held only from a disclosed fact.

    A plain ``tier3`` does not qualify: it is genuinely runtime-guarded, and a
    guard makes the declared type true at run time, which is exactly what a
    consumer may lean on.  Nor does one carrying ``E544`` (#2074): the fact it
    rests on was established, only not where the row stands, and the row's own
    check is what a consumer leans on.  Missing the second was a KEY MISMATCH — R1 demotes
    to ``tier3``, so a function demoted by this very mechanism did not count as
    disclosed and the taint stopped one hop short.
    """
    return frozenset(
        disclosed_key(o.fn_name, o.owner)
        for o in obligations if fact_not_established(o)
    )


def fact_not_established(obligation: "ProofObligation") -> bool:
    """Whether one obligation leaves its function's declared-type fact
    UNESTABLISHED, so a caller may not assume it.

    Factored out of :func:`disclosed_fn_names` so a consumer that needs the
    obligation ITSELF — the per-module manifest, which cites the culprit's
    location in the importer's diagnostic (#1399) — selects it by the same
    predicate rather than by a restatement of it.  Two derivations of "which
    obligation disclosed this" would be one more pair that can drift.
    """
    return (
        obligation.status == "tier3_unguarded"
        or (obligation.status == "tier3" and obligation.error_code == "E534")
        # ... and REFUTED, which the first version of this predicate missed
        # (#1415 review, G2).  A fact whose establishing obligation the run
        # proved FALSE is not merely unproved — a caller reading it proves
        # from a premise the same run disproved, which is how a `div_zero`
        # came to read `verified` beside its producer's `refine_bind`
        # /`violated`/E505.  "Could not establish" and "established the
        # opposite" are different messages but the same decision here.
        or obligation.status == "violated"
        # ... and TIMED OUT (#1415 review, H2).  A budget that ran out is not
        # a fact either: the run reached no verdict, so a caller reading it
        # proves from something nobody decided.  The three cases differ in
        # what the reader should do — raise the budget, fix the producer, or
        # plant a guard — which is why `unestablished_reason` keeps them
        # apart while this predicate treats them alike.
        or obligation.status == "timeout"
    )


def unestablished_reason(obligation: "ProofObligation") -> str | None:
    """WHY an obligation left its fact unestablished, or ``None`` if it did
    not (#1415 review, H1/H2).

    The demotion's wording turns on this: "could neither prove nor guard" is
    untrue of a refutation, where the run decided and decided against, and
    equally untrue of a timeout, where the budget ran out before it decided
    anything.  One classifier so the local and the imported paths cannot
    describe the same status differently.
    """
    if obligation.status == "violated":
        return "refuted"
    if obligation.status == "timeout":
        return "undecided"
    if obligation.status == "tier3_unguarded" or (
        obligation.status == "tier3" and obligation.error_code == "E534"
    ):
        return "disclosed"
    return None


#: Wording for each reason, shared by the local and imported paths.
UNESTABLISHED_PHRASE: dict[str, str] = {
    "disclosed": "a fact this run could neither prove nor guard",
    "refuted": "a fact this run proved FALSE",
    "undecided": "a fact this run could not decide within the budget",
    # #1897: a fact read off a type a narrowing in this function gave the
    # value, which only that narrowing's own obligation establishes.
    "narrowed": "a fact a narrowing in this function states and does not "
                "establish",
}


#: Why an obligation proved only from a fact whose last point is past is not
#: Tier 1 (#2074), as a clause a diagnostic's rationale splices in, and what
#: to write instead: the one wording of both.
_ENDED_REASON = (
    "the only proof available leans on a fact learned inside a handled "
    "body, a handler's clause or a closure, which the program may have left, "
    "or never entered, before learning it"
)
_ENDED_FIX = (
    "Establish the fact where it is needed: test it there with an `if`, "
    "state it in the function's `requires`, or call the function whose "
    "`ensures` promises it outside the handled body."
)


def unestablished_reasons(
    obligations: "list[ProofObligation]",
) -> dict[str, str]:
    """Each function's reason, for the message that cites it.

    A function with several unestablished obligations takes the most decided
    one — a refutation says more than a timeout, which says more than a
    disclosure — so a caller is told the strongest thing the run knows rather
    than whichever obligation happened to come first.

    Keyed by :func:`disclosed_key`, the same spelling
    :func:`disclosed_fn_names` uses, because the two are read TOGETHER: the
    set answers "is this producer disclosed" and this map answers "and why",
    and a key spelled two ways makes the second question miss for exactly
    the names the first one found — a ``where`` helper, whose bare name means
    a different function under every owner (#1418 review F3).
    """
    rank = _REASON_RANK
    out: dict[str, str] = {}
    for o in obligations:
        reason = unestablished_reason(o)
        if reason is None:
            continue
        key = disclosed_key(o.fn_name, o.owner)
        prev = out.get(key)
        if prev is None or rank[reason] > rank[prev]:
            out[key] = reason
    return out


#: How decided an unestablished reason is (`unestablished_reasons`): a
#: refutation says more than a timeout, which says more than a disclosure.
_REASON_RANK = {"refuted": 3, "undecided": 2, "disclosed": 1}


@dataclass(frozen=True)
class PassContext:
    """Everything one pass of the disclosure fixpoint verifies under that an
    earlier pass decided (#2017): the functions disclosed, and the reason
    each was not established (`unestablished_reasons`), which the
    diagnostics that cite a disclosed producer read.

    Built by :class:`DisclosureFixpoint` alone and set on a verifier by
    :meth:`apply` alone, so the cold fixpoint (`vera verify`) and the warm
    one (the language server) cannot verify a pass under different state:
    a piece of state one of them carries and the other forgets is a field
    here or it is a bug.  The reasons are a sorted tuple so the context is
    hashable and its :meth:`cache_key` is stable."""

    disclosed: frozenset[str] = frozenset()
    unestablished: tuple[tuple[str, str], ...] = ()

    def apply(self, verifier: ContractVerifier) -> None:
        """Set this context on *verifier*, before a pass."""
        verifier._disclosed_fns = self.disclosed
        verifier._unestablished = dict(self.unestablished)

    def cache_key(self) -> str:
        """What a verification slice cached by the warm session depends on
        here: empty for the first pass's context, so a program that
        discloses nothing keys its slices as before."""
        if not self.disclosed and not self.unestablished:
            return ""
        return f"{sorted(self.disclosed)!r}\x1f{self.unestablished!r}"


class DisclosureFixpoint:
    """The ONE derivation of what the next pass of the disclosure fixpoint
    verifies under, from the pass just run (#2017), for the cold fixpoint
    (`ContractVerifier._rerun_until_disclosure_settles`) and the warm one
    (`VerificationSession._verify_source_fixpoint`) alike, and the one
    store of what its passes refuted (#2013).

    :meth:`begin` sets a pass up on a verifier: the context, and the
    :class:`~vera.smt.RefutationStore` every solver context of the pass
    reads, so a question an earlier pass answered with a counterexample is
    answered the same way where that counterexample is still one.
    :meth:`next_pass` reads the functions the pass's obligations disclose
    (`disclosed_fn_names`, and those that hand on a disclosed value,
    `result_disclosed`, #1407), and returns the context the next pass runs
    under, or None where the pass changed neither the disclosed set nor any
    reason and the fixpoint is settled.  The last pass's streams are the
    ones reported, unchanged.

    The disclosed set only GROWS: the next pass runs under the union of
    every set a pass produced.  A function a pass found unestablished (a
    timeout, say) that a later pass happens to establish stays disclosed,
    since handing its facts back would let a later pass assume more than an
    earlier one.  A function's reason is kept the same way, and where two
    passes give two, the more decided one wins (`_REASON_RANK`); a reason
    that climbs is a change of context like a new name, and runs another
    pass, so a diagnostic citing it is written under the reason the run
    ends with.  So the loop terminates: every pass but the last adds a name
    (bounded by the program's functions) or raises a reason's rank (at most
    twice per name, three ranks)."""

    def __init__(self, start: PassContext | None = None) -> None:
        self.context = start if start is not None else PassContext()
        self.refutations = RefutationStore()

    def begin(self, verifier: ContractVerifier) -> None:
        """Set the pass under way up on *verifier*, before it runs."""
        self.context.apply(verifier)
        verifier._refutations = self.refutations

    def next_pass(
        self,
        obligations: list[ProofObligation],
        result_disclosed: Iterable[str],
    ) -> PassContext | None:
        """The next pass's context, from the pass's *obligations* (None
        where the fixpoint is settled)."""
        found = disclosed_fn_names(obligations) | frozenset(result_disclosed)
        # The reasons merge BEFORE the convergence test: a pass that
        # discloses no new name can still decide more about one it had
        # (undecided, then refuted), and the diagnostics citing that reason
        # were written under the weaker one, so another pass runs under it.
        reasons = dict(self.context.unestablished)
        for key, reason in unestablished_reasons(obligations).items():
            prev = reasons.get(key)
            if prev is None or _REASON_RANK[reason] > _REASON_RANK[prev]:
                reasons[key] = reason
        following = PassContext(
            disclosed=self.context.disclosed | found,
            unestablished=tuple(sorted(reasons.items())))
        if following == self.context:
            return None
        self.context = following
        self.refutations.next_pass()
        return self.context


def summarize(
    obligations: list[ProofObligation],
    diagnostics: Sequence[Diagnostic] = (),
) -> VerifySummary:
    """Derive a :class:`VerifySummary` from the reified obligation stream.

    The single source of truth for the tier counts, replacing ~50 hand-written
    counter increments once scattered through :class:`ContractVerifier` (#967).
    The status → counter mapping mirrors :mod:`vera.obligations.core`:

    - ``verified`` → ``tier1_verified`` (discharged statically at Tier 1);
    - ``tier3`` / ``timeout`` → ``tier3_runtime`` (falls to a runtime check);
    - ``violated`` / ``tier3_unguarded`` → excluded from every count (surfaced
      as an error / warning diagnostic instead).

    ``total`` is exactly ``tier1_verified + tier3_runtime`` — the count of
    obligations that discharged to *some* tier — so the summary is internally
    arithmetic-consistent by construction.

    The three buckets PARTITION the stream, which is the other half of the
    contract ``verify --json`` documents (#1242): a consumer reproduces the
    counts by filtering on ``status``, never by taking the array's length, and
    the full accounting is ``len(obligations) == total + violated +
    tier3_unguarded``.  Read as ``len == total`` instead, a program with one
    refuted contract looks like a summary that disagrees with its own stream
    (``ch08_transitive_module_import_base``: three obligations, ``total`` 2).
    ``tests/test_obligations.py`` asserts both directions over every corpus
    program the verifier runs on.
    """
    tier1 = sum(1 for o in obligations if o.status == "verified")
    tier3 = sum(1 for o in obligations if o.status in ("tier3", "timeout"))
    return VerifySummary(
        tier1_verified=tier1,
        tier3_runtime=tier3,
        total=tier1 + tier3,
        # #1345: `assume` is counted BESIDE the tiers, never inside them.  It
        # discharges no obligation — it is the escape hatch that skips one —
        # so folding it into a tier would inflate exactly the number a reader
        # uses to judge how much was proved.  Kept out of the obligation
        # stream for the same reason: the documented partition
        # (`len(obligations) == total + violated + tier3_unguarded`) is a
        # statement about obligations, and an assumption is not one.
        #
        # DERIVED from the assembled diagnostic stream rather than from a
        # counter, for the same reason the tiers are derived from the
        # assembled obligation stream: the warm session builds its result out
        # of cached per-function slices, and anything accumulated on the
        # verifier instead of assembled from those slices drifts between the
        # two paths.  A counter did exactly that, and the warm==cold oracle
        # caught it — warm 0, cold 1.
        assumptions=sum(
            1 for d in diagnostics if d.error_code == "W003"
        ),
    )


@dataclass
class VerifyResult:
    """Result of contract verification."""

    diagnostics: list[Diagnostic]
    summary: VerifySummary
    # #222 Phase A: reified obligations, one per discharge site, in
    # discharge order.  Empty-list default keeps existing constructors
    # (tests, tooling) source-compatible.
    obligations: list[ProofObligation] = field(default_factory=list)
    #: The functions this run found to be handing on a disclosed value,
    #: mapped to the import sites behind each.  NOT derivable from
    #: `obligations`: a forwarder whose declared return is the same refined
    #: type as its callee's NARROWS nothing, so #1412 obligates it nothing,
    #: so a consumer reading only the obligation stream misses it.
    #: `vera/disclosure.py`'s manifest is such a consumer, and without this
    #: an importer calling that forwarder proved at Tier 1 what the same
    #: program in one file demotes (#1418 review J1).
    result_disclosed: dict[str, list[DisclosureSite]] = field(
        default_factory=dict)
    #: The obligation table the records discharge (#1695): what
    #: `vera.reconcile.join` pairs a record's rows with the module's checks
    #: by.  ``None`` for a result built outside a verifier run.
    table: obligation_table.ObligationTable | None = None


def verify(
    typed: TypedProgram,
    source: str = "",
    file: str | None = None,
    timeout_ms: int | None = None,
) -> VerifyResult:
    """Verify the contracts of a typed program (:mod:`vera.typed`).

    Returns a VerifyResult with diagnostics and a verification summary.
    *typed* is the program a clean check typed (:func:`vera.typed.build`):
    linked once, every instance it needs built once, and the checker's type
    and target of every node by its identity.  Its modules' preconditions
    are checked at call sites; their postconditions are assumed (C7d).  Each
    generic is verified at the instances the typed program holds, the ones
    code generation emits.
    """
    verifier = ContractVerifier(
        typed, source=source, file=file,
        timeout_ms=resolve_timeout_ms(timeout_ms),
    )
    verifier.verify_program(typed.program)
    return verifier.result()


# =====================================================================
# Contract verifier
# =====================================================================


#: The obligation kinds the table lists (#1695); a record of another kind
#: (`state_decl`) is no row's and is kept as it is.
_TABLE_KINDS = frozenset({
    "requires", "ensures", "decreases", "nat_sub", "nat_bind", "refine_bind",
    "call_pre", "div_zero", "index_bounds", "int_overflow", "assert",
    "float_to_int_domain",
})

#: The disclosure code of a row neither proved nor guardable, by kind.
_DISCLOSURE_CODES: dict[str, str] = {
    "nat_bind": "E504", "refine_bind": "E506",
}

_DISCLOSED_WHAT: dict[str, str] = {
    "nat_bind": "The @Nat narrowing",
    "refine_bind": "The refinement narrowing",
    "ensures": "The postcondition",
    "requires": "The precondition",
    "decreases": "The termination measure",
}

#: The warnings a disclosure replaces (each claims a runtime check), and the
#: disclosures a guarded row's record replaces.
_RUNTIME_CLAIM_CODES = frozenset({
    "E504", "E506", "E520", "E521", "E522", "E523", "E524", "E525", "E532",
    "E544",
})
_DISCLOSURE_WARNINGS = frozenset({"E504", "E506"})

#: What a warning says of a narrowing left to its own check.
_NARROWING_GUARDS = "The narrowing will be checked at runtime."

#: What a warning says of an operation left to its own trap.
_TRAP_GUARDS = (
    "The operation's own runtime trap (§6.4.3) is what guards it.")

#: The refusals of a function's premises (#1451): a record withheld from
#: both tiers because no call can reach the body, or none is known to.  Its
#: status is the premise's verdict, not a guard's, so the row's guard
#: neither confirms nor replaces it.
_PREMISE_CODES = frozenset({"E538", "E539", "E540"})


def _no_input_text(
    refuted: Literal["always", "unreached", "assumed"], what: str,
) -> str:
    """The sentences that say no input makes a *what*, a call or a value,
    right (#509), and that no run reaches it where that is so."""
    text = f"No input makes this {what} right."
    if refuted == "unreached":
        text += " It stands in code that never runs."
    return text


def _no_input_fix(
    refuted: Literal["always", "unreached", "assumed"], what: str,
    correct: str,
) -> str:
    """The two ways out of a *what* no input makes right: *correct* it, or
    delete the code that holds it (#509).  Where an `assume` may be what says
    that the code does not run, it is no dead code to delete."""
    if refuted == "assumed":
        return (f"Correct {correct}, and check each `assume` before it: "
                f"one may contradict a value the program computes.")
    if refuted == "unreached":
        return (f"Delete the branch that holds this {what}, which never runs, "
                f"or correct {correct}.")
    return (f"Correct {correct}, or delete the branch that holds this {what} "
            f"if it is never meant to run.")


def _site_span(node: ast.Node) -> ast.Span | None:
    """Where an obligation about *node*, and a diagnostic about it, stands:
    a piped call's stage, where the call is written (#1641), else the
    node's span (the obligation table's rows stand at the same place).
    The rule is :func:`vera.ast.report_span`'s."""
    return ast.report_span(node, about_the_call=True)


def _narrowed_at(
    frame: _FnFrame,
) -> dict[object, list[tuple[tuple[tuple[str, int], ...], bool]]]:
    """*frame*'s narrowing rows (#1897): each ``refine_bind`` row below the
    head, by the key of the value it takes, with the constructor steps down
    to the narrowed component (none for a row at the value itself) and
    whether code generation checks the row (``row.guard.check``).  A
    checked row's check runs where the narrowing gives the value its type,
    before any reader of that type, so the facts a reader takes off it are
    established; an unchecked row's are established only by its own proof,
    which is discharged without them."""
    if frame.narrowed_at is None:
        at: dict[object, list[tuple[tuple[tuple[str, int], ...], bool]]] = {}
        for row in frame.rows or ():
            if row.kind != "refine_bind" or not row.path:
                continue
            if row.source is None:
                at.setdefault(
                    obligation_table.ObligationTable._key(row.node), []
                ).append(((), row.guard.check))
            else:
                at.setdefault(
                    obligation_table.ObligationTable._key(row.source.value),
                    [],
                ).append((row.source.steps, row.guard.check))
        frame.narrowed_at = at
    return frame.narrowed_at


def _holds_unchecked_narrowing(frame: _FnFrame) -> bool:
    """Whether *frame*'s table holds a narrowing (a ``refine_bind`` or a
    ``nat_bind`` row) that code generation does not check (#1897): the
    static form, known before any term is minted, of "a value in this
    function may carry a type only that row's proof establishes"."""
    if frame.unchecked_narrowing is None:
        frame.unchecked_narrowing = any(
            row.kind in ("refine_bind", "nat_bind") and not row.guard.check
            for row in frame.rows or ())
    return frame.unchecked_narrowing


def _minted(term: object, smt: SmtContext) -> bool:
    """Whether *term* is a value the solver minted (#1897): an uninterpreted
    symbol that is not one of the function's inputs, a stand-in or a
    binder (0-ary), or a call's result (a non-generic callee's, applied to
    its arguments)."""
    if not (isinstance(term, z3.ExprRef) and z3.is_app(term)
            and term.decl().kind() == z3.Z3_OP_UNINTERPRETED):
        return False
    tid = term.get_id()
    return all(var.get_id() != tid for _, var, _ in smt._inputs)


def _source_component(source: obligation_table.Source) -> ast.Node | None:
    """The written expression a binder row's *source* names: its value,
    taken apart along the steps through constructor applications written
    in place (``let Tuple<@Nat, @Int> = Tuple(@Int.0, 2)`` binds
    ``@Int.0``); ``None`` where a step takes apart a value not built there."""
    node: ast.Node = source.value
    for _ctor, i in source.steps:
        if isinstance(node, ast.ConstructorCall) and i < len(node.args):
            node = node.args[i]
        else:
            return None
    return node


def _walked_evaluation(row: obligation_table.Row) -> bool:
    """Whether the binding walk is where *row* is evaluated: the body, or a
    handler clause's copy (the clause's body is walked once, and a record
    there names every copy's row; #1542 rule 3)."""
    return row.evaluation[:1] in (obligation_table.BODY, ("clause",))


def _below_head_rows(frame: _FnFrame) -> list[obligation_table.Row]:
    """*frame*'s refinement rows below a value's head that the binding walk
    evaluates (#1542 rule 3)."""
    return [r for r in frame.rows or ()
            if r.kind == "refine_bind" and r.path and _walked_evaluation(r)]


def _same_constructor(written: str, modelled: str) -> bool:
    """Whether a path's step names the constructor the solver's sort calls
    *modelled* (which may carry its data type's name before a ``$``)."""
    return modelled == written or modelled.endswith("$" + written)


def _project_components(
    term: object, steps: tuple[str, ...],
) -> tuple[z3.ExprRef, list[z3.ExprRef]] | None:
    """*term*'s component along *steps* (``Ctor.i``), with the recognizer
    of each step whose sort has several constructors; ``None`` where a step
    is a carrier's element or names no field of the term's sort."""
    guards: list[z3.ExprRef] = []
    cur = term
    for step in steps:
        m = re.fullmatch(r"(.+)\.(\d+)", step)
        if m is None:
            return None
        name, i = m.group(1), int(m.group(2))
        try:
            sort = cur.sort()  # type: ignore[attr-defined]
            n = sort.num_constructors()
        except (AttributeError, z3.Z3Exception):
            return None
        k = next((j for j in range(n)
                  if _same_constructor(name, sort.constructor(j).name())),
                 None)
        if k is None or i >= sort.constructor(k).arity():
            return None
        if n > 1:
            guards.append(sort.recognizer(k)(cur))
        cur = sort.accessor(k, i)(cur)
    return cast(z3.ExprRef, cur), guards


def _construction_skeleton(expr: ast.Expr) -> Iterator[ast.Expr]:
    """The nodes a requirement on *expr*'s value reaches by the table's
    hand-down: each value leaf (:func:`narrowing.value_leaves`) and, below a
    construction, each component the construction stores (a constructor's
    fields, an array literal's elements, what a call of
    :data:`carriers.CONSTRUCTING_CALLS` stores), read the same way."""
    for leaf in narrowing.value_leaves(expr):
        yield leaf
        parts: tuple[ast.Expr, ...] = ()
        if isinstance(leaf, ast.ConstructorCall):
            parts = leaf.args
        elif isinstance(leaf, ast.ArrayLit):
            parts = leaf.elements
        elif isinstance(leaf, ast.FnCall) and (
                call := carriers.constructing_call(leaf)) is not None:
            parts = tuple(leaf.args[i] for i, _arg, _site in call.stores)
        for part in parts:
            yield from _construction_skeleton(part)


def _handle_value_skeleton(expr: ast.Expr) -> Iterator[ast.Expr]:
    """The construction skeleton (:func:`_construction_skeleton`) of every
    value a `handle` among *expr*'s joins yields: what the hand-down reaches
    inside a handle, where the verifier's construction descent records
    nothing of its own."""
    arms = narrowing.flow_arms(expr)
    if arms is None:
        return
    for arm in arms:
        if isinstance(expr, ast.HandleExpr):
            yield from _construction_skeleton(arm)
        else:
            yield from _handle_value_skeleton(arm)


class ContractVerifier:
    """Walks the AST, generates VCs, and submits them to Z3."""

    #: #1208: the DEFINING module's naming env while an imported generic's
    #: clone is under verification, ``None`` (this program's env) otherwise.
    #: A CLASS default as well as an instance field, so the property below
    #: answers for an instance built without ``__init__`` too.
    _decl_alias_env: AliasEnv | None = None

    #: #1220: the DEFINING module's source text over the same scope — the
    #: buffer a clause of the declaration under verification is quoted from.
    #: Class default for the same reason.
    _decl_source: str | None = None

    #: ... and its file name, which every location raised over that scope
    #: carries, so a line number and the file it numbers cannot disagree.
    _decl_file: str | None = None

    #: #1241: ... and its FUNCTION REGISTRY, the namespace a bare call in the
    #: declaration under verification resolves in.  The fourth half of "which
    #: file is this?", travelling with the other three: a clone body reading
    #: the importer's registry calls the importer's same-named function, so
    #: the module's contract is proved against a body it never mentions —
    #: verify-clean, and the run produces the other function's answer.  Class
    #: default for the same reason as its three siblings.
    _decl_fn_scope: CalleeScope | None = None

    def __init__(
        self,
        typed: TypedProgram,
        source: str = "",
        file: str | None = None,
        timeout_ms: int | None = None,
        shared_smt: SmtContext | None = None,
    ) -> None:
        # #1679: the typed program, the one input this verifier reads a
        # type, an instantiation or a clone from.
        self._typed = typed
        # #1695: the obligation table, which lists every obligation of the
        # typed program and decides which a runtime check can guard; this
        # verifier discharges its rows (`_settle_rows`) and lists none.
        self._table = obligation_table.build(typed)
        # #1928: for each operation call, the handler clauses that may
        # answer it (`_answering_clauses`), built on first use.
        self._answers: tuple[dict[object, tuple[ast.HandlerClause, ...]],
                             dict[str, tuple[ast.HandlerClause, ...]]] | None = None
        self.env = TypeEnv()
        self.errors: list[Diagnostic] = []
        # #222 Phase A: reified obligations in discharge order.
        self.obligations: list[ProofObligation] = []
        # #1363: functions whose own obligations were disclosed rather
        # than discharged.  Empty on the first pass; populated for the
        # second when pass one found any (see `verify_program`).
        self._disclosed_fns: frozenset[str] = frozenset()
        # #1430: monotone counter for generated quantifier binder names, so an
        # element goal stated twice in one query — or at two depths of a
        # nested carrier — prints a distinguishable binder in a
        # counterexample.
        self._quantifier_seq = 0
        # #1930: the data type each `refines_K` symbol stands for, by the
        # symbol's name and sort, so a construction a goal asks it of can
        # be given the level that type states (`_recursive_earnings`).
        self._refines_types: dict[tuple[str, str], AdtType] = {}
        # Construction-position obligations already recorded, keyed by
        # (function, expression span, site).  Two entry points reach the
        # typed descent for the same node — an array literal that carries
        # its own recorded target, and the enclosing `let`'s declared type
        # (which is the only source for the shapes where the target table
        # has erased the refinement) — and without this the overlap recorded
        # one obligation twice, inflating `len(obligations)` on the flat
        # `let @Array<Refined> = [...]` that already worked.
        self._construction_obligated: set[
            tuple[int, tuple[int, int, int, int] | None, str]
        ] = set()
        # #1415 G2/H2: of those, WHY each one's fact is unestablished —
        # disclosed, refuted, or undecided — because the demotion's wording
        # turns on it and only one of the three is "could neither prove nor
        # guard".
        self._unestablished: dict[str, str] = {}
        # #1399: the same question for an IMPORTED callee, whose obligations
        # never enter this run's stream and so can never appear in the set
        # above.  Answered from each module's own verification through
        # `ModuleDisclosureIndex`, built lazily (below) because a program that
        # imports a module but never matches on one of its calls must not pay
        # for verifying it.
        self._disclosure_index: ModuleDisclosureIndex | None = None
        # #1399: `where`-helper names visible from the body under
        # verification, refreshed per function beside the scoped lookup.
        self._scope_fn_names: frozenset[str] = frozenset()
        # #1399: the imported disclosures whose facts were withheld from the
        # function under verification, so a demotion can name what caused it.
        # Same lifetime as `SmtContext._tainted_facts`, which is what they
        # describe: per function, cleared with the scope set below.
        self._tainted_sites: list[DisclosureSite] = []
        # #1407: functions whose own obligations are all fine but whose RESULT
        # is a disclosed value — a forwarding wrapper, a `where` helper.  They
        # carry no failed obligation, so
        # `disclosed_fn_names` cannot see them; they are recorded here as each
        # body is translated, and unioned in by `DisclosureFixpoint.next_pass` so the
        # existing fixpoint carries the taint one hop further per pass.
        # Mapped to the citation sites BEHIND each one, so a demotion reached
        # through a forwarder can still name the import at the far end of it
        # (#1399's citation, carried across #1407's hop).  Empty list = the
        # forwarder hands on a purely local disclosure, which needs no
        # citation: its own E504/E506 is in this run's output.
        self._result_disclosed_fns: dict[str, list[DisclosureSite]] = {}
        # #2013: what the earlier passes of the disclosure fixpoint refuted,
        # read by every solver context this verifier makes
        # (`DisclosureFixpoint.begin`); None outside a fixpoint.
        self._refutations: RefutationStore | None = None
        # #1418 review F3: the TOP-LEVEL owner whose lexical scope the
        # function under verification sits in — itself, or the outermost
        # ancestor of a `where` helper.  A helper's forwarding is keyed under
        # it (`_result_disclosed_key`), so two helpers of the same bare name
        # in different top-level functions no longer share an entry: one
        # forwarding a disclosed producer used to demote the other's clean
        # caller.  Set beside `_scope_fn_names`, from the same `(decl,
        # enclosing)`, so visibility and keying cannot disagree.
        self._scope_owner: str = ""
        # Whether that owner is a PARENT (a helper is under verification) or
        # the function's own name (a top-level one is) — `_scope_owner` alone
        # cannot say, being the function's own name in the top-level case.
        self._scope_is_helper: bool = False
        # ... and the REASONS the facts withheld from THIS function were
        # unestablished.  Same lifetime as the sites.
        self._tainted_reasons: set[str] = set()
        # #1451/#1457 F1: the first top-level `assume` of the function under
        # verification, so a premise contradiction can be reported at the line
        # that contributed it rather than at a blameless `requires`.
        self._first_assume_node: ast.Node | None = None
        # #680 review: fresh consts pushed to shadow a stale outer slot when an
        # untranslatable let/destructure rebinds it.  A div/sub operand that IS
        # one falls to Tier-3 (the shadowed value is unknown).  Reset per fn.
        self._opaque_shadows: list[z3.ExprRef] = []
        # #1480 review: while a position #1480 obligates is walked for its
        # narrowings (a `requires`, an `ensures`, a measure, a predicate),
        # every placeholder `_fresh_slot_var` mints is tracked there too, so
        # a narrowing refuted only over one is Tier 3 rather than a refusal.
        # The body's narrowing walk leaves its `let` placeholders untracked,
        # as it did before #1480 (their refutations are #1470's).
        self._track_fresh_placeholders = False
        # #1480: the evaluated position a walk is running over when it is not
        # the body — see `EvaluatedAt`.  None outside `_walk_evaluated`.
        self._evaluated_at: EvaluatedAt | None = None
        # #1480: every call node written inside a refinement predicate, by
        # identity.  A predicate is obligated once, at its declaration, so a
        # call-site precondition checked while a USE site translates the
        # predicate (a refined parameter's assumption, a refine_bind goal) is
        # a repetition of that one obligation, not a second one.  Built in
        # `register_program`.
        self._predicate_call_ids: frozenset[int] = frozenset()
        # #1480: each recorded `call_pre` -> the precondition it is about, by
        # identity (see `_call_pre_recorded`).  Keyed by the record's `id`,
        # with a WEAK reference to the record beside the precondition: an
        # entry cannot answer for a later record that reuses a discarded
        # one's `id` (its reference is dead, or is to a record that is not
        # the one asked about), and it keeps no discarded record alive.
        #: The premise refusal (#1451) of the function being verified, set
        #: by :meth:`_demote_function_obligations`: a record its rows'
        #: discharge makes after the demotion takes the refusal too.
        self._premise_code: str | None = None
        self._call_pre_contracts: dict[
            int, tuple[weakref.ref[ProofObligation], ast.Node]
        ] = {}
        #: #1695: the node each record was made at (the expression it
        #: discharges, the node it is located at, and the tail call of a
        #: measure's evaluation), by which :meth:`_settle_rows` keys it to
        #: the row at that node.
        #: #1695: the record of each refinement predicate's operation at its
        #: declaration (#1480), by the operation's node: the one record of
        #: that written site, which every guard's copy of the predicate in a
        #: function shares, the declaration's discharge (under the base
        #: type's facts alone) holding at every guard.
        self._predicate_records: dict[object, ProofObligation] = {}
        #: The records keyed, where they were made, to the rows at several
        #: of a value's leaves (one record each, A3), by the record.
        self._value_leaf_records: dict[int, weakref.ref[ProofObligation]] = {}
        #: The function each `_verify_fn` in progress verifies, innermost
        #: last: its declaration, its rows (`None` for a function the table
        #: lists nothing of) and the records made for it, each keyed to the
        #: rows it discharges where it is made (#1836).
        self._fn_frames: list[_FnFrame] = []
        #: Whether the last `_rows_discharged` keyed a value's leaf rows.
        self._leaf_rows_branch = False
        #: Why a Tier 3 record was not discharged statically (#1251), by the
        #: record: a disclosure of its row states it beside the row's reason
        #: for having no check, so the two causes are both named.
        self._static_reasons: dict[int, tuple[
            weakref.ref[ProofObligation], str]] = {}
        # Warm-session hook: when provided (by
        # obligations.session.VerificationSession), _verify_fn calls
        # shared_smt.reset() per function instead of constructing a
        # fresh SmtContext — reusing one z3.Solver across the whole
        # program.  None (the default) preserves the historical
        # fresh-context-per-function cold path exactly.
        self._shared_smt = shared_smt
        # #1208: the naming environment for THIS verifier's module — alias
        # bodies, alias parameters, and declared-ADT names, as
        # :mod:`vera.naming` renders against.  Built from `self.env` once
        # registration has populated it (see `register_program`); empty until
        # then, because there is nothing to name before the aliases register.
        self._alias_env: AliasEnv = EMPTY_ALIAS_ENV
        # #1208: the naming environment of each RESOLVED MODULE, built in
        # `_register_modules` from that module's own registration.  Aliases are
        # module-scoped (spec §8.4.1), so an imported callee's contract and an
        # imported generic's body have to be rendered against the env of the
        # module that DECLARED them — the importer's env names a different
        # namespace, and two modules that spell the same alias differently then
        # merge or split parameter stacks the checker kept apart.
        self._module_alias_envs: dict[tuple[str, ...], AliasEnv] = {}
        # #1220: each RESOLVED MODULE's source text, recorded beside its env in
        # `_register_modules` and read through the same origin walk — the
        # buffer a clause DECLARED in that module is quoted from.
        self._module_sources: dict[tuple[str, ...], str] = {}
        # ... and its FILE NAME, which travels with the buffer: a location that
        # named the entry file while carrying a line number from another one
        # sent a reader to the wrong file's wrong line (PR #1239 review).
        self._module_files: dict[tuple[str, ...], str | None] = {}
        # #1241: ... and its own function-resolution scope (naming env +
        # registry), so a body DECLARED in that module resolves its bare
        # calls where it wrote them.  The same `CalleeScope` pinned per
        # `FunctionInfo` in `_fn_origins` below, keyed by module instead of
        # by callee — the contract-READING pin (#1225) and this body-WALKING
        # pin are one value, so the two cannot come to disagree about what a
        # module's namespace is.
        self._module_scopes: dict[tuple[str, ...], CalleeScope] = {}
        # #1208/#1225: the scope a harvested `FunctionInfo`'s own contract is
        # READ in — its declaring module's naming env AND function registry —
        # keyed by object identity.  `FunctionInfo` is an unhashable mutable
        # dataclass and carries no origin of its own, so identity is the join
        # — sound because the value pins the info object itself, keeping it
        # (and hence its id) alive for as long as the map is.  A callee absent
        # from here is declared in whatever module is under verification.
        self._fn_origins: dict[int, tuple[FunctionInfo, CalleeScope]] = {}
        # #1208: the origin module of each IMPORTED generic, keyed by the same
        # discovery key `_instances` / `generic_decls` use.  A key absent from
        # here is a main-file generic.
        self._generic_origins: dict[str, tuple[str, ...]] = {}
        # #1679: the typed instance whose clone is under verification,
        # innermost last: a `where` helper of a generic is verified at the
        # instances the typed program built under its parent's.
        self._verifying: list[Instance] = []
        # See the class-level defaults: the DEFINING module's env (#1208) and
        # source + file (#1220) while an imported generic's clone is verified,
        # `None` otherwise.
        self._decl_alias_env = None
        self._decl_source = None
        self._decl_file = None
        self._decl_fn_scope = None
        self.source = source
        self.file = file
        # #1350: None means "nobody chose", so consult env then default.
        self.timeout_ms = resolve_timeout_ms(timeout_ms)
        # #1694: the modules as the checker saw them, and (once `link` has
        # run) as `vera.binding.link_program` links them.  Everything this
        # verifier registers, discovers and verifies is the LINKED program,
        # the one code generation compiles: every declaration under its link
        # name, so a call's name is its declaration's and a lookup by name
        # is exact.  The checked modules stay for what verifies a module on
        # its own (the disclosure index).
        self._source_modules: list[ResolvedModule] = list(typed.modules)
        self._resolved_modules: list[ResolvedModule] = list(
            self._source_modules)
        self._linked: Linked | None = None
        self._linked_source: ast.Program | None = None
        self._linked_program: ast.Program | None = None
        #: Each node `link` rebuilt, by id, to the node it was rebuilt from
        #: (:func:`vera.binding.source_twins`): what a message quotes.
        self._twins: dict[int, ast.Node] = {}
        #: The same pairs read the other way (:func:`vera.binding.
        #: linked_twins`): the node of the linked program a node of the
        #: program as written became, which is what a predicate in a type
        #: the checker recorded is read as (`_linked_type`).
        self._linked_twins: dict[int, ast.Node] = {}
        #: `_linked_type`'s answers, by the checker type's id, the type kept
        #: beside its answer so the id is never another type's.
        self._linked_types: dict[int, tuple[Type, Type]] = {}
        #: Each function declaration's link name to its identity: the module
        #: a call of an imported function names (#1399's manifest consult).
        self._decl_of_link: dict[str, DeclId] = {}
        # #747 site 4: imported data constructors, harvested in
        # _register_modules so _lookup_constructor_info resolves an
        # imported ctor's field types.  The @Nat-narrowing obligation falls
        # on the local @Int argument, so no imported-ADT SMT sort is needed
        # — this is a flat fallback registry consulted only after the local
        # constructor lookups.
        self._module_constructors: dict[str, ConstructorInfo] = {}
        # #1525: every data type each module declares, under its link name,
        # for the SMT registry: a construction of an imported type is a term
        # of the sort its checked type has, as a local one is.
        self._module_data_types: dict[str, AdtInfo] = {}
        # #747/#1679: the checker's type and target of every expression by
        # node identity (`TypedProgram.semantic` / `.target`): the entry's
        # nodes, a module's and a clone's, which identity tells apart.
        self._expr_types: dict[int, Type] = typed.semantic
        self._expr_target_types: dict[int, Type] = typed.target
        # #732: the instances of each generic, from the typed program, read by
        # register_program (so both the cold verify_program path and the warm
        # incremental session see the same instantiation set).  Maps a generic
        # function name to the set of concrete type-name tuples it is
        # instantiated at; empty when the program has no generics.
        self._instances: dict[str, set[tuple[str, ...]]] = {}
        # #991: lexically-scoped where-helper resolution.  ``env.functions``
        # is flat and last-wins, so a bare call to a same-named helper in a
        # different parent tree (the diamond shape) resolved to the WRONG
        # helper's contract — a false E500.  `_top_level_fn_infos` pins each
        # top-level function's own info, and `_scoped_fn_info_cache` memoizes
        # per-helper infos built on demand for the scoped lookup
        # (`_scoped_fn_lookup`), keyed (id, visibility) so a hit never returns
        # another visibility's info.  Since #1307 `register_fn` keeps helpers
        # out of the flat registry entirely — they cannot clobber a top-level
        # entry, and this on-demand construction is the only way to reach
        # one's contract, from inside its parent's scope alone.
        #: The lexical lookup for the declaration under verification, set by
        #: `_bind_smt_scope` and read by `_fn_in_scope` (#1455).  None
        #: outside a function's verification, where the flat registry is the
        #: only table there is.
        self._fn_lookup_in_scope: Callable[[str], FunctionInfo | None] | None = None
        self._top_level_fn_infos: dict[str, FunctionInfo] = {}
        self._scoped_fn_info_cache: dict[
            tuple[int, str | None], FunctionInfo
        ] = {}
        # #820: raw type-alias TypeExprs (populated in `register_program`),
        # so the closure-argument obligations can recover a
        # `SlotRef` closure's formal types via `resolve_fn_type_alias` — the
        # same terminal-FnType resolution codegen's `_closure_arg_param_types`
        # uses, keeping the two sides in lockstep at the closure boundary.
        self._closure_type_aliases: dict[str, ast.TypeExpr] = {}
        self._closure_type_alias_params: dict[str, tuple[str, ...]] = {}
        # #774: module generic decls the importer must verify at its own
        # instantiations (their bodies live in another module, unreached by
        # the `program.declarations` verify loop).  Link name → module
        # FnDecl as the checker saw it (`_collect_instantiations`).
        self._imported_generic_verify_decls: dict[str, ast.FnDecl] = {}
        # #1569: the call graph's declaration each clone being verified was
        # cloned from, by the clone's id.  A clone is a copy the call graph
        # never saw, and one verified through an importer is named by its
        # `mod$…` discovery key, which no declaration has, so its name cannot
        # find its cycle.
        self._clone_source: dict[int, ast.FnDecl] = {}
        # PR #972 review (pre-existing): the instance's TypeVar → concrete-Type
        # mapping while a monomorphized clone is being verified, None otherwise.
        # The #747 side-tables are SPAN-keyed and clone nodes keep their source
        # spans, so a lookup inside a clone returns the GENERIC type
        # (`Option<T>`); `_resolved_type_of` / `_target_type_of` substitute
        # through this mapping so the clone sees its instantiated types
        # (`Option<Nat>`) — without it, `is_some_g<Nat>` matching `Some(@T)`
        # E503'd with the impossible counterexample `Some(-1)`.
        self._instance_subst: dict[str, Type] | None = None
        # #1767: every function the program writes, by identity, with the
        # type parameters in scope over it (`_parameter_slots`).
        self._source_fns: dict[int, tuple[ast.FnDecl, tuple[str, ...]]] | None = None
        # The nat-binding walker's handled-effect context: effect NAMES
        # of the `handle[...]` expressions enclosing the current walk
        # position, innermost last.  The bare-`put` side-table fallback
        # resolves WHICH effect's `put` a call targets through this
        # stack first (mirroring the checker's innermost-handler-first
        # rule) — `lookup_effect_op` alone searches the fn's declared
        # row and then ALL registered effects in registration order, so
        # a pure fn handling a user effect named `put` picked up the
        # builtin State's op and claimed its guard (round-8 review).
        self._walk_handled_effects: list[str] = []

    # -----------------------------------------------------------------
    # #747: checker-provided expression types (by node identity, #1679)
    # -----------------------------------------------------------------

    def _resolved_type_of(self, expr: ast.Expr) -> Type | None:
        """The checker's synthesised *result* type for *expr* (#747), by
        the node's identity (#1679).

        ``None`` for a node the checker did not type (one built after the
        check) — callers treat that as "unknown" and fall back to the
        pre-#747 static checks, never as a positive @Nat answer.
        """
        key = expr.node_id
        ty = self._expr_types.get(key) if key is not None else None
        return self._substitute_instance(self._linked_type(ty))

    def _target_type_of(self, expr: ast.Expr) -> Type | None:
        """The instantiated *expected* type *expr* was checked against
        (#747) — the @Nat target at a generic call / construction site;
        ``None`` semantics as :py:meth:`_resolved_type_of`.
        """
        key = expr.node_id
        ty = self._expr_target_types.get(key) if key is not None else None
        return self._substitute_instance(self._linked_type(ty))

    def _constructed_type_of(self, expr: ast.Expr) -> Type | None:
        """The type the construction *expr* is modelled at (#1525): the type
        the checker gave it, a type variable left in it at the type its
        position fixes there (its target, a `let`'s or a formal's), else at
        `Int`, as a value of a type variable is declared: `None`'s `T` where
        nothing fixes it, a generic template's own in
        :meth:`_check_generic_refined_return`.  The SMT layer's sort for it
        is this type's (`SmtContext._constructed_sort`)."""
        own = self._resolved_type_of(expr)
        if own is None:
            return None
        return _modelled_type(base_type(own), self._target_type_of(expr))

    def _linked_type(self, ty: Type | None) -> Type | None:
        """*ty*, a type the checker recorded over the program as written,
        with each refinement predicate in it read as the linked program's
        node it became (#1694).

        The checker keeps a refinement's predicate as the node the program
        writes, and this verifier verifies the linked program: there a call
        in the predicate names the declaration its own namespace binds it
        to, and the predicate's calls are the nodes `_predicate_call_ids`
        holds.  Read as written, a module type's `pos(@Int.0)` would be
        looked up by its bare name, and a call the predicate's declaration
        obligates would be obligated again where the type is checked."""
        if ty is None or not self._linked_twins:
            return ty
        seen = self._linked_types.get(id(ty))
        if seen is not None and seen[0] is ty:
            return seen[1]
        linked = _with_linked_predicates(ty, self._linked_twins)
        self._linked_types[id(ty)] = (ty, linked)
        return linked

    def _substitute_instance(self, ty: Type | None) -> Type | None:
        """Apply the in-flight clone's TypeVar → concrete-Type mapping.

        The side-tables record the GENERIC types at the generic body's spans
        (the checker checks a generic once, abstractly), while clone nodes
        keep those source spans — so under `_verify_generic_instances` a raw
        lookup answers `Option<T>` for a scrutinee the clone types as
        `Option<Nat>`.  Substituting the instance mapping restores the
        clone's view (PR #972 review; pre-existing).  Outside clone
        verification (`_instance_subst is None`) this is the identity.
        """
        if ty is None or not self._instance_subst or not contains_typevar(ty):
            return ty
        return substitute(ty, self._instance_subst)

    def _nat_binding_target(
        self, arg: ast.Expr, formal: Type | None
    ) -> bool:
        """True if *arg* narrows into a binding slot whose declared or
        *instantiated* type is @Nat.

        A concretely-@Nat *formal* / field obligates without the
        side-table, exactly as #552.  When *formal* is generic (a
        ``TypeVar`` constructor field, effect-op formal, or function
        formal fixed to @Nat at this call site) it is not statically
        @Nat, so we consult the checker's recorded *instantiated target*
        for *arg* (#747).  A concretely-typed non-@Nat formal is never
        second-guessed via the table, so the #552 concrete sites keep
        their table-independent behaviour exactly.
        """
        if formal is not None and self._is_nat_type(formal):
            return True
        if formal is not None and not contains_typevar(formal):
            return False
        target = self._target_type_of(arg)
        return target is not None and self._is_nat_type(target)

    def _refined_binding_target(
        self, arg: ast.Expr, formal: Type | None
    ) -> "Type | None":
        """The user ``RefinedType`` *arg* narrows into, or None (#746).

        The refinement analogue of :py:meth:`_nat_binding_target`, returning
        the target *type* (the discharge needs its predicate) rather than a
        bool.  A concretely-refined *formal* obligates without the side-table;
        a generic (``TypeVar``) formal instantiated to a ``RefinedType`` at
        this call site — or a bare effect operation's argument, where
        ``formal`` is ``None`` — is recovered from the checker's recorded
        *instantiated target* for *arg* (#747).  A concretely-typed non-refined formal is
        never second-guessed via the table, so concrete sites stay
        table-independent.
        """
        if formal is not None and self._is_refined_type(formal):
            return formal
        if formal is not None and not contains_typevar(formal):
            return None
        target = self._target_type_of(arg)
        if target is not None and self._is_refined_type(target):
            return target
        return None

    def _argument_targets(
        self,
        args: Sequence[ast.Expr],
        formals: Sequence[Type | None],
    ) -> list[ArgumentTarget]:
        """What each argument of a call binds into, one entry per (argument,
        formal) pair in order (#1706).

        THE derivation of a call's argument targets: the binding-obligation
        walk obligates an argument against the ones it narrows into, and the
        call translation's guard (:py:meth:`_call_binding_facts`) requires
        every one, so the obligations and the guard read each formal through
        the same three resolutions.
        """
        targets: list[ArgumentTarget] = []
        for arg, formal in zip(args, formals):
            nested = self._nested_refinement_formal(arg, formal)
            targets.append(ArgumentTarget(
                arg=arg,
                refined=self._refined_binding_target(arg, formal),
                nat=self._nat_binding_target(arg, formal),
                nested=nested if self._has_nested_refinement(nested) else None,
                declared=nested,
            ))
        return targets

    def _call_binding_facts(
        self,
        call: ast.FnCall | ast.ModuleCall,
        callee: FunctionInfo,
        terms: Sequence[z3.ExprRef | None],
        smt: SmtContext,
    ) -> tuple[list[z3.ExprRef], list[z3.ExprRef]]:
        """The SMT layer's hook (``SmtContext._call_binding_hook``): the facts
        *call*'s arguments owe *callee*'s parameters, over *terms*, the
        arguments as the call's translation translated them (#1706), in two
        parts: what every query requires (main's guard: the head
        refinement, a head `Nat`'s `>= 0`, the nested refinements), and the
        rest of the premise, which only a query asking what a type states of
        a value requires (#1928; :py:meth:`ParameterPremise.range_free`).
        A part the caller already holds as a standing premise is omitted
        from both (:py:meth:`_premise_held`); where the argument is a
        component of one of the caller's parameters
        (:py:meth:`_component_type`), a range part the caller's premise
        states of that component is omitted besides.  A refinement part is
        not: a narrowing below the head can have no check (E506), so the
        component's refinement is not true at every depth.

        Per argument, what the callee's own proof assumed of the parameter,
        read off the one function that proof reads it off
        (:py:meth:`_parameter_premise`, #1928), over the argument's term:
        the head refinement's predicates, the refinements nested in the
        formal, and what the type states at every position (an `Int`'s
        range, a `Nat`'s, at the head and inside).  A guard short of the
        premise let a postcondition the callee proved from a parameter's
        range stand as a fact over the argument's term, and the argument's
        own `int_overflow` row was proved from it while the run trapped.
        For every argument, whether or not it narrows
        at this call, because a fact over the argument's TERM is a fact over
        whatever produced it — a `let` whose slot it is, a constructor field
        inside it.  A statically fitting argument's guard discharges where the
        solver holds the argument's own type facts (a parameter, a call
        result, a `match` binder).  Where it holds none, an `Array<Nat>`
        element or a `State<T>` read's value, the guard does not discharge
        and the callee's facts are lost to the proofs after the call: the
        caller is refused what it cannot show, never granted what it has not
        shown.  The facts are taken raw rather than through
        :py:meth:`_established_facts`: the guard has to be at least what the
        callee assumed, and the callee's own parameter carries no
        disclosure.  A refinement predicate the solver reads only in part is
        assumed in part, its untranslatable rest a stand-in, and the guard
        requires the same part.
        """
        formals = getattr(callee, "param_types", None)
        if formals is None:
            return [], []
        facts: list[z3.ExprRef] = []
        ranges: list[z3.ExprRef] = []
        for target, term in zip(
                self._argument_targets(call.args, formals), terms):
            if term is None or target.declared is None:
                continue
            premise = self._parameter_premise(
                smt, target.declared, term,
                standing=False,  # pragma: no mutate — equivalent: *standing* is read only for its truth (`_type_invariant`'s `if standing and ...`), and None is as false as False; measured (full digest SAME with `bool(standing)` logged)
            )
            self._earn_ranges(smt, target.declared, term)
            # #1928: what the caller's premise states of the argument by
            # representation or construction where the argument is a
            # component of one of its parameters: its range parts alone.  A
            # refinement below the head can have no check (E506), so it is
            # not held at every depth and is omitted only where the caller
            # holds it literally.
            component = self._component_type(smt, term)
            held: list[z3.ExprRef] = []
            if component is not None:
                held = [f for f in self._established_facts(
                    self._parameter_premise(
                        smt, component, term,
                        standing=False,  # pragma: no mutate — equivalent: *standing* only tags facts for the premise screen, and these are built with a fresh bound name, so no premise it reads shares an id with them; measured (digest SAME with the standing argument left out of the log)
                    ).range_parts(),
                    source=None, term=term, smt=smt) if z3.is_expr(f)]
            component_keys = frozenset(smt.alpha_key(f) for f in held)
            facts.extend(f for f in premise.range_free()
                         if not self._premise_held(smt, f))
            ranges.extend(f for f in premise.range_parts()
                          if not self._premise_held(smt, f, component_keys))
        return facts, ranges

    def _component_type(
        self, smt: SmtContext, term: z3.ExprRef,
    ) -> Type | None:
        """The declared type at *term*'s position where *term* is an
        accessor path into one of the caller's parameters
        (``SmtContext.standing_parameters``, #1928), read off the
        PARAMETER's declared type through each constructor's field types;
        else None.  What the parameter's type states by representation or
        by construction (its range parts: an `Int`'s range, a `Nat`'s
        bounds, every `nat_bind` row having a check) is true of its value at
        every depth, so of each component at the component's declared type;
        a refinement is not (a narrowing below the head can have no check,
        E506), and :py:meth:`_call_binding_facts` reads the range parts
        alone.  A value that is no such path (a stand-in, a call's result, a
        construction) has none."""
        path: list[tuple[z3.DatatypeSortRef, int, int]] = []
        node = term
        while (z3.is_app(node) and node.num_args() == 1
               and isinstance(node.arg(0).sort(), z3.DatatypeSortRef)):
            sort = node.arg(0).sort()
            step = next(((i, j) for i in range(sort.num_constructors())
                         for j in range(sort.constructor(i).arity())
                         if sort.accessor(i, j).eq(node.decl())), None)
            if step is None:
                # A step that is no accessor (a call's or a recognizer's
                # application) leaves a node no parameter is: a parameter
                # is a constant.
                return None
            path.append((sort, *step))
            node = node.arg(0)
        ty = next((t for var, t in smt.standing_parameters if var.eq(node)),
                  None)
        for sort, i, j in reversed(path):
            if ty is None:
                return None
            fields = self._payload_field_types(
                sort.constructor(i).name(), self._strip_refinements(ty))
            if fields is None or len(fields) != sort.constructor(i).arity():
                return None
            ty = fields[j]
        return ty

    @staticmethod
    def _premise_held(
        smt: SmtContext, fact: z3.ExprRef,
        component: frozenset[int] = frozenset(),
    ) -> bool:
        """Whether *fact*, a part of a call's guard, is one of the caller's
        own standing premises (``SmtContext.standing_premises``, #1928), or
        one of *component*, the keys (``SmtContext.alpha_key``) of the range
        parts of what the caller's premise states of the argument where it
        is a component of one of its parameters
        (:py:meth:`_component_type`).

        The one place a guard part is omitted: where the caller's proof
        already assumes the same fact, as of its own parameter passed on to
        a parameter the callee assumes the same of, `A and (A implies F)` is
        `A and F` in every query, so the omission loses nothing.  A
        component's range parts are held at every depth (by representation,
        or by a check at every construction), where the solver holds one
        level of them; its refinements are not (a narrowing below the head
        can have no check, E506), so the caller passes the range parts alone
        as *component*.  Decided by
        the premise itself, up to the names of its bound variables (each
        element quantifier is built with a fresh one), not by the shape of
        the argument: a fact the caller holds of a different type's premise
        (a `Nat`'s upper bound, guarding an `Int` parameter) is omitted
        alone, and every other part stays."""
        return (smt.holds_as_premise(fact)
                or smt.alpha_key(fact) in component)

    def _call_result_facts(
        self,
        callee: FunctionInfo,
        call: ast.FnCall | ast.ModuleCall,
        result: z3.ExprRef,
        smt: SmtContext,
    ) -> list[z3.ExprRef]:
        """The SMT layer's hook (``SmtContext._call_result_facts_hook``): the
        refinements written inside *callee*'s return type, as facts about
        the call's *result*, where this run established them (#1706).

        The head refinement already travels with the result (the SMT layer's
        refined-return assumption, #746); these are the positions inside it,
        an ADT payload or a tuple component, which the callee's return slot
        was obligated for in the same way (#1410).  Read in the callee's
        namespace, as its contract is (#1208), and asked of
        :py:meth:`_established_facts` in the caller's, which withholds them
        where the callee disclosed that obligation instead of discharging
        it, so a goal that needs them is Tier 3, never Tier 1.
        """
        ret_ty = getattr(callee, "return_type", None)
        if ret_ty is None:
            return []
        # The callee's guarantee holds under what it assumed of its
        # arguments; in a function with an unchecked narrowing, one may be
        # that narrowing's value, and the result is noted so before this is
        # asked (`SmtContext._call_result_note_hook`).
        facts: list[z3.ExprRef] = []
        with smt._callee_namespace(callee):
            if self._has_nested_refinement(ret_ty):
                nested, _ = self._nested_refinement_facts(smt, ret_ty, result)
                facts.extend(nested)
            # #1963: and what the return type states of the result at every
            # position (an `Int`'s range, a `Nat` inside it, a refinement
            # over a data type inside it; `_invariant_facts`, #1814), as a
            # stand-in carries it: a run past the call holds a value the
            # callee returned, which its return position and its
            # representation made one of the type.  Through the same gate
            # as the nested refinements, so a disclosed callee's result
            # (#1406) and an unestablished one (#1897) state them only to a
            # second attempt.  A result declared at a sort its return type
            # does not have (the `declare_int` fallback) states none.
            if result.sort() == smt._value_sort(ret_ty):
                stated = smt._invariant_facts(result, ret_ty)
                if any(smt._mentions_stand_in(fact) for fact in stated):
                    smt._taint(result, stated)
                facts.extend(stated)
        return cast("list[z3.ExprRef]", self._established_facts(
            list(facts), source=call, term=result, smt=smt))

    # -----------------------------------------------------------------
    # Diagnostics
    # -----------------------------------------------------------------

    def _error(
        self,
        node: ast.Node,
        description: str,
        *,
        rationale: str = "",
        fix: str = "",
        spec_ref: str = "",
        error_code: str = "",
    ) -> None:
        """Record a verification error."""
        node = self._evaluation_site(node)
        at = self._evaluated_at
        if at is not None and at.position == "predicate":
            # #1480: a type has no `requires` and no call site to guard; the
            # remedy for every operation a predicate cannot evaluate is the
            # same edit, made in the predicate.
            fix = _PREDICATE_FIX
        self.errors.append(Diagnostic(
            description=description + self._evaluation_note(),
            **locate_at(self._current_file, self._current_source,
                        _site_span(node)),
            rationale=rationale,
            fix=fix,
            spec_ref=spec_ref,
            severity="error",
            error_code=error_code,
        ))

    def _evaluation_site(self, node: ast.Node) -> ast.Node:
        """Where a record about *node* is located (#1480).

        The node itself, except while the measure is walked on a tail call's
        arguments: that evaluation is discharged under the CALL SITE's facts,
        so it is located at the call, the way a call-site precondition is —
        the obligation and its diagnostic land on the one line whose change
        fixes it, and two call sites stay two obligations.
        """
        at = self._evaluated_at
        if at is not None and at.call is not None:
            return at.call
        return node

    def _located_at(self, node: ast.Node) -> ast.Span | None:
        """THE place of the obligation about *node*: its record's location
        (:meth:`_record_obligation`), and which obligation the solver is said
        to be working on (:meth:`_about`)."""
        return _site_span(self._evaluation_site(node))

    def _evaluation_note(self) -> str:
        """The sentence saying where a check outside the body is evaluated.

        Empty for the body: every diagnostic about a body already names the
        function and points at the expression.
        """
        at = self._evaluated_at
        if at is None:
            return ""
        if at.position == "measure":
            return (
                "\n  In the `decreases` measure, which the compiled function "
                "evaluates on entry, after its `requires` are checked."
            )
        if at.position == "measure_call" and at.call is not None:
            return (
                f"\n  In the `decreases` measure, which the compiled "
                f"function evaluates on this recursive call's arguments "
                f"before the call is made: "
                f"`{self._written(at.call)}`."
            )
        return (
            f"\n  In the refinement predicate of `{at.type_text}`"
            + (f" (declared in '{at.owner}')" if at.owner else "")
            + ", which every guard of the type evaluates, on any value of its "
            "base type."
        )

    def _warning(
        self,
        node: ast.Node,
        description: str,
        *,
        rationale: str = "",
        spec_ref: str = "",
        fix: str = "",
        error_code: str = "",
        tier: int | None = None,
    ) -> None:
        """Record a verification warning (Tier 3 fallback).

        *fix* is optional here where it is mandatory on an error: a Tier-3
        fallback usually has no corrected form to show, because the program is
        not wrong.  Where there IS one — an unsatisfiable precondition has
        exactly one, weaken it (#1451) — carrying it costs nothing and
        `check_diagnostic_fields` accepts it on a warning.
        """
        node = self._evaluation_site(node)
        self.errors.append(Diagnostic(
            description=description + self._evaluation_note(),
            **locate_at(self._current_file, self._current_source,
                        _site_span(node)),
            rationale=rationale,
            fix=fix,
            spec_ref=spec_ref,
            severity="warning",
            error_code=error_code,
            tier=tier,
        ))

    def _record_obligation(
        self,
        fn_name: str,
        kind: ObligationKind,
        node: ast.Expr | ast.Contract | ast.TypeExpr | ast.Pattern,
        status: ObligationStatus,
        *,
        error_code: str = "",
        counterexample: Counterexample | None = None,
        span_node: ast.Node | None = None,
        rows: tuple[int, ...] | None = None,
        expr_text: str | None = None,
        components: bool = False,
    ) -> None:
        """Reify one obligation at its discharge site.

        A record claims only the rows its query decided (#1542).  Keyed
        where it is made (no *rows*), a ``refine_bind`` or ``nat_bind``
        record names the rows of the value's head alone (no ``path``): its
        query decides the declared type's own predicate and nothing below
        it.  *components* says the query decided the refinements below the
        head as well (the nested-refinement discharge), so the record names
        those rows too.  A row below the head no record names is recorded
        from its own outcome (:meth:`_sweep_below_head`).

        Called at the moment an obligation's outcome is known, never
        altering discharge order or solver state.  The reified obligation
        stream is the source of truth for the tier counts: the
        :class:`VerifySummary` is *derived* from it by :func:`summarize`
        (#967), so recording an obligation here is what moves the counters
        — there are no separate counter increments to keep in step.  The
        differential tests in test_obligations.py pin the mapping.

        *span_node* overrides where the obligation is located when that
        differs from where its expression text comes from — call-site
        preconditions render the callee's contract expression but are
        located at the call site, so two calls violating the same
        precondition stay distinct obligations.

        The FILE that line number belongs to travels with it, from the same
        ``_current_file`` a diagnostic raised here would carry (#1220, PR
        #1239 review): the two halves of ``verify --json`` are joined on
        ``(file, line, column)``, so an obligation whose file was assumed
        to be the entry program could not be joined to the diagnostic it
        shares a site with — and, for an imported clone, named a line the
        entry file does not have.
        """
        site = self._located_at(span_node if span_node is not None else node)
        line = site.line if site else 0
        column = site.column if site else 0
        end_line = site.end_line if site else 0
        end_column = site.end_column if site else 0
        self.obligations.append(ProofObligation(
            fn_name=fn_name,
            kind=kind,
            expr_text=(expr_text if expr_text is not None or isinstance(
                node, (ast.TypeExpr, ast.Pattern))
                else expr_text_for(self._as_written(node))) or "",
            status=status,
            line=line,
            column=column,
            error_code=error_code,
            counterexample=(counterexample.as_dict()
                            if counterexample is not None else None),
            file=self._current_file,
            # An obligation belongs to the scope that records it: every one
            # of this method's call sites passes the `decl.name` of the
            # function `_verify_fn` is verifying, so `fn_name` IS the scope's
            # own name.  A guard comparing the two was written here and
            # removed: it never differed, over 919 cells and 251 example and
            # conformance programs, which makes it a term no test could
            # distinguish rather than a safety net.
            owner=self._scope_owner if self._scope_is_helper else "",
            end_line=end_line,
            end_column=end_column,
        ))
        record = self.obligations[-1]
        at = self._evaluated_at
        if at is not None and at.position == "predicate":
            # Keyed by the node a guard's copy row stands at: the node, or
            # the site it is located at (a call's precondition is recorded at
            # its contract and stands at the call).
            for n in (node, span_node):
                if n is not None:
                    self._predicate_records.setdefault(
                        (obligation_table.ObligationTable._key(n), kind), record)
        if kind == "call_pre":
            # #1480: which precondition this record is about, by identity —
            # see `_call_pre_recorded` and `_call_pre_contract_of`.
            self._call_pre_contracts[id(record)] = (weakref.ref(record), node)
        frame = self._fn_frames[-1] if self._fn_frames else None
        if frame is not None:
            frame.made.append(record)
            if rows is not None:
                record.rows = rows
            elif kind in _TABLE_KINDS and frame.rows is not None:
                # #1836: the record is keyed to the rows it discharges where
                # it is made, never afterwards.
                hit = self._rows_discharged(
                    kind, node, span_node, at.call if at is not None else None,
                    frame.rows, frame.decl,
                    contract=node if kind == "call_pre" else None)
                if hit and not components and kind in (
                        "refine_bind", "nat_bind"):
                    hit = [r for r in hit if not r.path]
                record.rows = tuple(row.id for row in hit or ())
                if hit and len({(r.content_key, r.path) for r in hit}) > 1 and (
                        self._leaf_rows_branch):
                    # Discharged once for the whole value, whose rows stand
                    # at several of its leaves: one record names them all
                    # where it is decided (`_settle_rows`).
                    self._value_leaf_records[id(record)] = weakref.ref(record)

    def _call_pre_contract_of(self, record: ProofObligation) -> ast.Node | None:
        """The precondition a `call_pre` *record* is about, or None when
        this verifier recorded no such record."""
        entry = self._call_pre_contracts.get(id(record))
        if entry is None or entry[0]() is not record:
            return None
        return entry[1]

    @staticmethod
    def _contract_kind(contract: ast.Contract) -> ObligationKind:
        """Map a function's contract clause to its obligation kind.

        Each kind is named, so a clause of any other is an error here and
        never taken for the measure (#2156).  ``Invariant`` (the fourth
        Contract subclass) is a data-decl contract (#686, unimplemented)
        and never appears in ``FnDecl.contracts``.
        """
        if isinstance(contract, ast.Requires):
            return "requires"
        if isinstance(contract, ast.Ensures):
            return "ensures"
        if isinstance(contract, ast.Decreases):
            return "decreases"
        raise TypeError(
            f"no obligation kind for a {type(contract).__name__} clause")

    # -----------------------------------------------------------------
    # Registration pass
    # -----------------------------------------------------------------

    def _register_all(self, program: ast.Program) -> None:
        """Register all declarations (lightweight pass for forward refs).

        Every type a declaration writes is read off the typed program
        (:meth:`_written_type`), so the order the declarations come in
        decides nothing: an alias declared further down is the type the
        checker resolved it to (#1552)."""
        for tld in program.declarations:
            decl = tld.decl
            if isinstance(decl, ast.FnDecl):
                self._register_fn(decl, visibility=tld.visibility)
            elif isinstance(decl, ast.DataDecl):
                self._register_data(decl)
            elif isinstance(decl, ast.EffectDecl):
                self._register_effect(decl)
            elif isinstance(decl, ast.TypeAliasDecl):
                self._register_alias(decl)
            elif isinstance(decl, ast.AbilityDecl):
                self._register_ability(decl)

    def _register_fn(
        self, decl: ast.FnDecl, visibility: str | None = None,
    ) -> None:
        """Register a function signature and its contracts."""
        from vera.registration import register_fn
        register_fn(
            self.env, decl,
            self._written_type, self._resolve_effect_row,
            visibility=visibility,
        )

    def _fn_info_for_decl(
        self, decl: ast.FnDecl, visibility: str | None = None,
    ) -> FunctionInfo:
        """Build (memoized) the :class:`FunctionInfo` for a specific FnDecl,
        bypassing the flat, last-wins ``env.functions`` registry (#991).

        Used by the scoped lookup so a same-named ``where``-helper resolves to
        the exact decl in scope, not whichever one registered last.  Reuses the
        shared ``build_fn_info`` so a helper's resolved signature is byte-for-byte
        what ``register_fn`` would have stored.  Keyed on ``(id, visibility)``
        so a cache hit can never return an info built for another visibility
        (Greptile PR #1013 review — latent today, since each decl object is
        looked up under one visibility, but cheap to make impossible).
        """
        key = (id(decl), visibility)
        info = self._scoped_fn_info_cache.get(key)
        if info is None:
            from vera.registration import build_fn_info
            info = build_fn_info(
                self.env, decl,
                self._written_type, self._resolve_effect_row,
                visibility=visibility,
            )
            self._scoped_fn_info_cache[key] = info
        return info

    def _scoped_fn_lookup(
        self, decl: ast.FnDecl, enclosing: tuple[ast.FnDecl, ...],
    ) -> Callable[[str], FunctionInfo | None]:
        """The ``fn_lookup`` the SMT translator reads *decl*'s calls with.

        A call of the linked program names its declaration by its link name
        (#1694), so no rule decides which declaration a name means: the
        registry answers for a function, and a ``where`` helper is the one
        of that name on *decl*'s chain, ``decl``'s own first and then each
        enclosing parent's.  The chain is read first for what it holds,
        not to choose among declarations: in a generic's clone, a helper is
        the clone's own instantiated copy of it (#991).
        """
        visible_groups = (decl, *reversed(enclosing))

        def _lookup(name: str) -> FunctionInfo | None:
            for group in visible_groups:
                for wfn in group.where_fns or ():
                    if wfn.name == name:
                        return self._fn_info_for_decl(wfn)
            return self.env.lookup_function(name)

        return _lookup

    def _register_data(self, decl: ast.DataDecl) -> None:
        """Register an ADT with constructor info for SMT translation."""
        # #1208: same shared declaration-index stamp as the checker's
        # registration pass, allocated before anything resolves.
        decl_index = self.env.next_decl_index()
        ctors: dict[str, ConstructorInfo] = {}
        for ctor in decl.constructors:
            field_types = None
            if ctor.fields is not None:
                field_types = tuple(
                    self._written_type(f) for f in ctor.fields)
            ctors[ctor.name] = ConstructorInfo(
                name=ctor.name,
                parent_type=decl.name,
                parent_type_params=decl.type_params,
                field_types=field_types,
            )
        self.env.data_types[decl.name] = AdtInfo(
            name=decl.name,
            type_params=decl.type_params,
            constructors=ctors,
            decl_index=decl_index,
        )

    def _register_effect(self, decl: ast.EffectDecl) -> None:
        """Register an effect declaration.

        Populates an ``OpInfo`` per declared operation (mirroring
        :py:meth:`_register_ability`) so the binding-site walker's
        ``lookup_effect_op`` sees user-effect signatures — a user effect's
        @Nat-parameter narrowing is obligated just like built-in
        ``IO.sleep`` (#552 / PR #748 review).
        """
        from vera.environment import EffectInfo, OpInfo
        ops: dict[str, OpInfo] = {}
        for op in decl.operations:
            param_types = tuple(
                self._written_type(p) for p in op.param_types)
            ret_type = self._written_type(op.return_type)
            ops[op.name] = OpInfo(op.name, param_types, ret_type,
                                  decl.name)
        self.env.effects[decl.name] = EffectInfo(
            name=decl.name,
            type_params=decl.type_params,
            operations=ops,
        )

    def _register_alias(self, decl: ast.TypeAliasDecl) -> None:
        """Register a type alias, at the type the checker resolved its body
        to: a parameterised alias's own parameters are type variables in it
        (#1237), and an alias its body names is resolved whatever order the
        two are declared in (#1552)."""
        from vera.environment import TypeAliasInfo
        decl_index = self.env.next_decl_index()
        self.env.type_aliases[decl.name] = TypeAliasInfo(
            name=decl.name,
            type_params=decl.type_params,
            resolved_type=self._written_type(decl.type_expr),
            body=decl.type_expr,
            decl_index=decl_index,
        )

    def _register_ability(self, decl: ast.AbilityDecl) -> None:
        """Register an ability declaration."""
        from vera.environment import AbilityInfo, OpInfo
        ops: dict[str, OpInfo] = {}
        for op in decl.operations:
            param_types = tuple(
                self._written_type(p) for p in op.param_types)
            ret_type = self._written_type(op.return_type)
            ops[op.name] = OpInfo(op.name, param_types, ret_type,
                                  decl.name)
        self.env.abilities[decl.name] = AbilityInfo(
            name=decl.name,
            type_params=decl.type_params,
            operations=ops,
        )

    # -----------------------------------------------------------------
    # Cross-module registration (C7d)
    # -----------------------------------------------------------------

    def _register_modules(self, program: ast.Program) -> None:
        """Register every module's declarations for cross-module verification.

        The modules are the linked ones (#1694): every declaration is named
        by its link name, which no other declaration of the program has, and
        every call names the declaration the resolver pass bound it to
        (:mod:`vera.binding`).  So each module is registered on its own, as
        it registers itself, for the naming environment its contracts are
        read in, and every function it declares joins the one registry every
        call of the program is looked up in: a call names only what it was
        bound to, so no name in the registry can stand for another.
        """
        if not self._resolved_modules:
            return
        builtin_fn_names = set(TypeEnv().functions)
        for mod in self._resolved_modules:
            temp = ContractVerifier(self._typed, source=mod.source)
            # #1694: a type the module declares reads its refinement
            # predicates as the linked program's nodes, as this verifier's
            # do, so a call in one names the declaration its module binds
            # it to, not a same-named function of the importer.
            temp._linked_twins = self._linked_twins
            temp._register_all(mod.program)
            # #1208: this module's naming environment, from the same
            # registration its contracts are harvested from: the env every
            # rendering of one of ITS declarations happens under.
            mod_alias_env = alias_env_from_environment(temp.env)
            self._module_alias_envs[mod.path] = mod_alias_env
            self._module_sources[mod.path] = mod.source
            self._module_files[mod.path] = str(mod.file_path)
            # #1208/#1225/#1241: the scope a contract or a body this module
            # declares is read in: its own naming env, and the registry.
            mod_scope = CalleeScope(mod_alias_env, self.env.lookup_function)
            self._module_scopes[mod.path] = mod_scope
            for fn_name, fn_info in temp.env.functions.items():
                if fn_name in builtin_fn_names and fn_info.span is None:
                    continue
                self._fn_origins[id(fn_info)] = (fn_info, mod_scope)
                self.env.functions.setdefault(fn_name, fn_info)
            # #747 site 4: the module's data constructors, so an imported
            # constructor's `@Nat` field resolves its field types.
            own_types = {
                tld.decl.name for tld in mod.program.declarations
                if isinstance(tld.decl, ast.DataDecl)
            }
            for adt_name, adt in temp.env.data_types.items():
                if adt_name in own_types:
                    self._module_data_types.setdefault(adt_name, adt)
                    for ctor_name, ctor_info in adt.constructors.items():
                        self._module_constructors.setdefault(
                            ctor_name, ctor_info)

    def _fn_in_scope(self, name: str) -> FunctionInfo | None:
        """THE resolution of a bare function NAME in the declaration under
        verification (#1455).

        `_scoped_fn_lookup`'s chain — this declaration's helpers, each
        enclosing parent's, the declaring module's, the top level, the flat
        registry — recorded by :meth:`_bind_smt_scope`.  Every reader that
        answers a question about a call goes through it, because a reader
        that answers differently for one function depending on how the call
        is SPELLED is the #1378 omission whether or not today's consumers
        notice: measured, `_declared_ret_type_name` went `Nat` -> None,
        `_is_nat_typed` True -> False, and
        `narrows_into_nat` and `_call_arg_nat_guarded` False -> True, between
        a `where` helper and its top-level twin, with no observable
        difference in the obligation stream or the emitted guards (R-1465
        review).  No observable difference today is not a property; one
        answer is.
        """
        lookup = self._fn_lookup_in_scope
        if lookup is None:
            return self.env.lookup_function(name)
        found: FunctionInfo | None = lookup(name)
        return found

    def _callee_in_scope(
        self, expr: ast.FnCall | ast.ModuleCall, smt: SmtContext,
    ) -> FunctionInfo | None:
        """THE declaration a call in the body under verification names (#1455).

        A parameter list is a binder position, and an argument narrows into
        it, so every obligation the call boundary raises is derived from the
        callee's formals — which first requires knowing which declaration the
        name reaches from HERE.  ``env.functions`` cannot answer that: it is
        the program-wide flat namespace, and since #1378 a ``where`` helper is
        deliberately absent from it (spec §5.8 — a helper is local to its
        parent, and publishing it let a sibling's bare call resolve onto it).
        Asking the flat registry therefore returned ``None`` for every helper
        call, ``param_types`` was ``None``, and the formal loop never ran: a
        `@Pos` or `@Nat` parameter of a helper took a refuted argument with
        NOTHING in the obligation stream while codegen guarded it anyway, so
        `vera verify` reported Tier 1 on a program that traps.

        ``smt._fn_lookup`` is the scope the declaration is read in
        (:meth:`_scoped_fn_lookup`, bound by :meth:`_bind_smt_scope`), which
        is the same chain the checker resolves the call through and codegen
        mangles it against — helpers of this declaration, then each enclosing
        parent's, then the declaring module's, then the top level, then the
        flat registry.  Reading it here is what makes a helper's parameter
        obligated at the call boundary exactly as a top-level one is, rather
        than a helper being a special case anywhere.

        A qualified call is a plain call of its target's link name in the
        linked program (#1694), so it is read the same way.
        """
        lookup = smt._fn_lookup
        if lookup is None:  # pragma: no cover — every walk binds a scope
            return self.env.lookup_function(expr.name)
        found: FunctionInfo | None = lookup(expr.name)
        return found

    def _declare_value(
        self, smt: SmtContext, z3_name: str, ty: Type,
    ) -> z3.ExprRef:
        """A Z3 constant for a value of type *ty*, of the sort *ty* carries.

        The one dispatch from a Vera type to its declaration — a parameter's
        (:py:meth:`_declare_parameters`) and a refinement predicate's binder (#1480) —
        so the two cannot come to model one type two ways.  The `_is_*_type`
        helpers see through a refinement to its base, so a refined value is
        declared at its base's sort; its predicate is a separate fact
        (:py:meth:`_declared_type_facts`).
        """
        if self._is_nat_type(ty):
            return smt.declare_nat(z3_name)
        if self._is_bool_type(ty):
            return smt.declare_bool(z3_name)
        if self._is_string_type(ty):
            return smt.declare_string(z3_name)
        if self._is_float64_type(ty):
            return smt.declare_float64(z3_name)
        if self._is_array_type(ty):
            # #667 — Array<T> gets a proper uninterpreted sort
            # so `arr[i]` and `[a, b, c]` translate to typed
            # `index_<T>` / array constants rather than falling
            # back to `declare_int` (which made IndexExpr and
            # ArrayLit in contracts return None and drop the
            # predicate to Tier 3).
            array_var = self._declare_array_var(smt, z3_name, ty)
            return (array_var if array_var is not None
                    else smt.declare_int(z3_name))
        if carriers.projected_carrier_name(ty) is not None:
            # #1430 — a `Map` or `Set` reached no sort branch at all and
            # fell through to `declare_int`, an unconstrained integer with
            # no elements to quantify over, so an element refinement on
            # one could only ever be disclosed.  The `Array` arm above
            # takes precedence: it IS its own element sequence.
            coll_var = self._declare_collection_var(smt, z3_name, ty)
            return (coll_var if coll_var is not None
                    else smt.declare_int(z3_name))
        if self._is_adt_type(ty):
            adt_var = smt.declare_adt(z3_name, ty)
            return adt_var if adt_var is not None else smt.declare_int(z3_name)
        return smt.declare_int(z3_name)

    def _declare_parameters(
        self, smt: SmtContext, decl: ast.FnDecl, types: list[Type],
        env: AliasEnv,
    ) -> tuple[SlotEnv, list[tuple[str, object]], list[object]]:
        """*decl*'s parameters, of the written *types*, declared in *smt*:
        the scope that binds them, each one's name and constant, and what
        their types state.

        The one place a function's parameters are declared, for the main path
        (`_verify_fn` step 1) and for a generic's refined return
        (:py:meth:`_check_generic_refined_return`), so the two hold the same
        premises.  Each constant is named by the slot reference the source
        binds the parameter to, which a counterexample shows (#1767).  Its
        predicate is assumed as the matched half of the call-site discharge
        (#746, R1).  A parameter of a type variable is an `Int` stand-in, of
        which a proof is told nothing.
        """
        slot_env = SlotEnv()
        declared: list[tuple[str, object]] = []
        facts: list[object] = []
        for param_te, ty, name in zip(
                decl.params, types, self._parameter_slots(decl, env),
                strict=True):
            var = self._declare_value(smt, name, ty)
            smt.declare_input(name, var, ty)
            slot_env = slot_env.push(
                self._type_expr_to_slot_name(param_te, env), var)
            facts.extend(self._declared_type_facts(
                smt, ty, var, checked=self._table_guards_refinement(ty)))
            declared.append((name, var))
        return slot_env, declared, facts

    def _declared_type_facts(
        self, smt: SmtContext, ty: Type, var: z3.ExprRef, *,
        checked: bool = False,
    ) -> list[object]:
        """What a value's DECLARED type says about it, as solver facts.

        #746: a refined value satisfies its predicate — for a parameter, the
        matched half of the call-site discharge (R1).  A predicate with a
        sub-expression the solver has no term for states its translatable
        part, and the value is then one no refutation may rest on (#1696):
        sound, never over-assumed.  A predicate over a base the solver does
        not model is asked of a refutation alone, and there only where the
        value is *checked* against it at run time (#2158), which a caller
        reads from the obligation table.  Which base is which is
        `SmtContext._type_facts`'s to say.

        #1430: and the refinements written INSIDE the type — an
        `Array<PosInt>` element, an ADT payload — under the same R1 licence.
        Every producer is obligated to discharge them at the position that
        gives a value this type (#1410's `refine_bind`), so assuming them
        closes the same modular loop the value's own refinement uses.  Facts
        are assumed even when the walk reports itself INCOMPLETE: each fact
        returned is true of the value, and a partial set is a weaker
        assumption, never an over-assumption.

        Through the ONE gate every reader of a declared-type fact asks
        (#1363, #1406, #1413).  A parameter has no producer inside its
        function, so the gate answers "established" for every program
        measured — but it is asked rather than assumed, because the rule this
        file holds is that a reader of these facts is a call to the gate or
        it is a bug, and a term can acquire a disclosed site through
        cross-module widening.
        """
        premise = self._parameter_premise(smt, ty, var, checked=checked)
        # #1696: the head refinement's predicates over any base, and the
        # value registered as one no refutation may rest on where a
        # predicate of its type holds a stand-in (#1470).
        facts: list[object] = list(smt.declared_facts(
            var, premise.head, premise.nested))
        facts.extend(self._established_facts(
            list(premise.nested), source=None, term=var, smt=smt))
        # #1814: and what the type states at every position that neither
        # walk above states, through the same gate.  The caller's argument
        # rows and the composite-coercion guards at the call (#1818), or an
        # exported function's entry guard, establish it before the body runs.
        facts.extend(self._established_facts(
            list(premise.invariant), source=None, term=var, smt=smt))
        smt.note_type_facts(var, [f for f in facts if z3.is_expr(f)])
        return facts

    def _parameter_premise(
        self, smt: SmtContext, ty: Type, term: z3.ExprRef, *,
        standing: bool = True, checked: bool = False,
    ) -> ParameterPremise:
        """What a function's proof assumes of a parameter of type *ty* whose
        value is *term* (#1928): THE source of both the function's own
        premise (:py:meth:`_declared_type_facts`) and the guard a call puts
        on the callee's facts (:py:meth:`_call_binding_facts`), the second
        over the argument's term.  `_declare_value`'s `Nat` range is the
        head of :py:meth:`_type_invariant`'s walk.  A guard's facts stand
        under an implication, not as premises of their own, so they are
        built with *standing* False: the same facts, no element tagged for
        the premise screen.  Nor is a guard *checked*, which would add the
        predicates only a refutation is asked (`SmtContext._type_facts`),
        since the callee's proof rests on none."""
        nested, _ = self._nested_refinement_facts(smt, ty, term)
        ranges: set[int] = set()
        return ParameterPremise(
            head=smt.head_facts(term, ty, checked=checked),
            nested=list(nested),
            invariant=list(self._type_invariant(
                smt, ty, term, standing=standing, ranges=ranges)),
            ranges=frozenset(ranges))

    def _fresh_smt(self, scope: CalleeScope) -> SmtContext:
        """A solver context for one declaration, read in *scope*.

        The prologue every declaration check shares — a function's
        (`_verify_fn`) and a refinement predicate's (#1480): the warm
        session's shared context reset or a fresh cold one, the scope bound,
        the verifier's hooks installed, and every ADT registered.
        """
        if self._shared_smt is not None:
            # Warm session (#222 Phase A): reuse one z3.Solver across
            # functions.  reset() clears all per-function state (vars,
            # assertions, sorts, path conditions, uninterpreted-fn
            # caches) while the ADT registry persists; the scope is rebound
            # because it closes over this verifier's env.
            smt = self._shared_smt
            smt.reset()
        else:
            smt = SmtContext(timeout_ms=self.timeout_ms)
        self._bind_smt_scope(smt, scope)
        # CR PR-review: let the SMT match translation assume a constructor
        # pattern's refined / @Nat sub-pattern SOURCE facts while checking the
        # arm body's call PRECONDITIONS — the E501 path the narrowing-walk fact
        # carry never reaches.  Stateless, so safe on the warm (shared) smt too.
        smt._subpattern_fact_hook = self._subpattern_source_facts
        # #1930: and a destructure's binder of a recursive data type the
        # level its type states of it, as an arm's binder reads it.
        smt._destructure_reading_hook = self._destructure_readings
        # #1406/#1407: and let it record a DISCLOSED call's result term, so
        # the taint follows the value into every binding, projection and
        # branch that value reaches.  The terms it causes to be recorded are
        # per-function state, which `SmtContext.reset()` clears — so the warm
        # (shared) smt is safe for the same reason `_tainted_facts` is.
        smt._disclosed_call_hook = self._disclosed_call_for_value
        # #1706: and let a call's translation assume the callee's facts only
        # under what its arguments owe the parameters, read off the same
        # argument targets the binding-obligation walk obligates.  Stateless,
        # so safe on the warm (shared) smt too.  The result's own nested
        # refinements come with it, through the disclosure gate.
        smt._call_binding_hook = self._call_binding_facts
        smt._call_result_facts_hook = self._call_result_facts
        # #1731: and let the solver read a construction's own level of the
        # ranges its type states.  The record of what is related is the
        # context's own, so safe on the warm (shared) smt too.
        smt._construction_hook = self._read_ranges
        # #1897: and note a call's result before the callee's facts about
        # it are assumed, so they follow the note (`_note_minted`).
        smt._call_result_note_hook = self._note_minted
        # ... and record the narrowing as the reason when the callee's facts
        # about such a result are withheld, so an E534 the withholding
        # causes names it (`_disclosed_demotion_rationale`).
        smt._narrowed_withheld_hook = self._record_narrowed_reason
        # #1897: and let the translation record each value a narrowing row of
        # the function under verification gives a type its own does not
        # state, so a fact read off that type is withheld from the
        # narrowing's own obligation (`_established_facts`).
        smt._narrowing_hook = self._note_narrowing
        # #1814: and let a stand-in carry what its type states at every
        # position.  Stateless but for the process-wide recursive-function
        # cache, so safe on the warm (shared) smt too.
        smt._type_invariant_hook = (
            lambda ctx, ty, term: self._type_invariant(ctx, ty, term))
        # #1928: and let a stand-in hold back what its type states beyond
        # the ranges where a row producing its value has no check.
        smt._type_ranges_hook = (
            lambda ctx, ty, term: self._invariant_at(
                ctx, ty, term,
                head=True,  # pragma: no mutate — equivalent: `_invariant_at` reads *head* only when *ranged* or *ranges* is given, and this hook passes neither; measured (full digest SAME)
            ))
        smt._unchecked_producer_hook = self._produces_unchecked
        # #2013: and answer a question an earlier pass of the disclosure
        # fixpoint refuted as it was answered, where that still holds.
        smt.refutations = self._refutations
        # #2158: and let a refutation hold a call's result to a refinement
        # the solver does not model where a check guards the type.
        smt._guarded_type_hook = self._table_guards_refinement
        # #1468: and let a generic call's precondition be read off the clone
        # it calls, at its instantiation.  Stateless (reads the typed
        # program), so safe on the warm (shared) smt too.
        smt._generic_callee_hook = self._generic_callee_info
        # #1858: and let a refuted call ask for E501's clause in the entry's
        # terms where it is refuted, under the call's own premises.
        smt._violation_clause_hook = self._call_violation_clause
        # #2145: and say which call's precondition a question is about.
        # Reads this verifier's live scope, so safe on the warm (shared) smt.
        smt._about_call_hook = self._about_call
        # #1525: a construction is a term of the sort of the type the checker
        # gave it, and an opaque stand-in of its recorded type's.  Stateless
        # (reads the live `_instance_subst` per clone), so safe on the warm
        # (shared) smt too.
        smt._recorded_type_hook = self._resolved_type_of
        smt._constructed_type_hook = self._constructed_type_of
        # #1480 review: and let a call-site check ask whether its goal rests
        # on a placeholder one of the walks bound.  A bound method, so it
        # reads the live `_opaque_shadows`, which each walk resets.
        smt._placeholder_hook = self._contains_opaque_shadow
        # #1480 review: and let the SMT `match` translation bind an arm's
        # guarded refined binders the way the walks do (`_enter_match_arm`).
        smt._guarded_binder_hook = self._guarded_binder_values
        # Register all known ADTs with the SMT context, each module's too
        # (#1525).  Idempotent on the warm path (same AdtInfo re-registered
        # into the persistent registry); kept per-function so cold and warm
        # stay identical.
        for adt_info in self._program_data_types():
            smt.register_adt(adt_info)
        return smt

    def _program_data_types(self) -> Iterator[AdtInfo]:
        """Every data type the program declares: this namespace's, and each
        module's under its link name."""
        yield from self.env.data_types.values()
        yield from self._module_data_types.values()

    def _bind_smt_scope(self, smt: SmtContext, scope: CalleeScope) -> None:
        """Hand *smt* the scope the declaration under verification is read in.

        The one place the verifier tells the SMT layer where it is: the naming
        env and the function registry go over together, as the :class:`~vera.
        smt.CalleeScope` pair a callee swap also travels as, and the callee
        hook goes with them.  A warm ``VerificationSession`` context outlives
        the program that built it, so this is per function on that path as much
        as on the cold one — and being one call, the two paths cannot come to
        bind different halves.
        """
        smt._apply_scope(scope)
        # #1455: and on the verifier, for the readers that answer a question
        # about a CALL without an `smt` in hand — the three type oracles
        # below.  Recorded HERE because this is the one place the verifier
        # says where it is, so the answer those readers get and the answer
        # the SMT layer resolves a call with cannot come from different
        # scopes.
        self._fn_lookup_in_scope = scope.fn_lookup
        smt._callee_scope_lookup = self._callee_scope

    def _generic_callee_info(
        self, generic: FunctionInfo, call: ast.Node,
    ) -> FunctionInfo | None:
        """The info of the clone the generic call *call* calls (#1468): the
        typed program's instance of the call, so its contract is *generic*'s
        at the type arguments the check inferred there, read in the scope
        *generic*'s own contract is read in.  ``None`` for a call no instance
        answers, a generic template's own."""
        inst = self._typed.call_target(call)
        if inst is None or inst.clone is None:
            return None
        info = self._fn_info_for_decl(inst.clone)
        pinned = self._pinned_scope(generic)
        if pinned is not None and self._pinned_scope(info) is None:
            self._fn_origins[id(info)] = (info, pinned)
        return info

    def _pinned_scope(self, callee_info: object) -> CalleeScope | None:
        """The scope pinned to *callee_info* at module registration, or None.

        THE read of ``_fn_origins`` — both consumers below go through it, so
        the naming env one of them takes and the whole scope the other takes
        can never come from different entries.  Identity is only meaningful for
        the very object that was pinned; the ``is`` re-check rules out an id
        reused after a collection.
        """
        found = self._fn_origins.get(id(callee_info))
        if found is not None and found[0] is callee_info:
            return found[1]
        return None

    def _callee_scope(
        self, callee_info: object, current: CalleeScope,
    ) -> CalleeScope:
        """How *callee_info*'s own contract is READ (#1208, #1225).

        The SMT layer's hook (``SmtContext._callee_scope_lookup``): the
        declaring module's naming env and function registry for a callee this
        importer harvested, *current* — the scope in force at the call — for
        one it did not.

        A callee's ``requires`` / ``ensures`` is written in ITS module, so both
        lookups belong there.  Rendered in the importer's namespace, an
        obligation either merges two parameter stacks the callee kept apart
        (the precondition attaches to the wrong argument, or vanishes: a false
        Tier-1) or splits one it merged (a spurious E501).  Resolved through
        the importer's registry, a bare name the contract CALLS picks up the
        importer's same-named function and the contract is interpreted against
        a body the callee never mentions — verify-clean, and the run traps.

        The unpinned fallback is the scope in force rather than the entry
        program's (PR #1224 review), and that is why the SMT layer passes it
        in: a callee reached from INSIDE another callee's contract — a module's
        private helper, or a builtin — is declared in the module being read,
        not in whatever function the verifier happens to be walking.
        """
        pinned = self._pinned_scope(callee_info)
        return current if pinned is None else pinned

    def _callee_alias_env(self, callee_info: object) -> AliasEnv:
        """The naming env *callee_info*'s own contract renders against (#1208).

        The RENDERING-side read of the same pin the translation scope rides:
        the E501 message substitutes the callee's slots with the call's actual
        arguments, and a table keyed in the wrong namespace silently misses, so
        the message falls back to its generic wording.  Outside any translation
        there is no scope in force to fall back to, so an unpinned callee takes
        the module under verification — where, its clone being what is under
        verification, an imported generic's own `where`-helper is declared.
        """
        pinned = self._pinned_scope(callee_info)
        return self._current_alias_env if pinned is None else pinned.alias_env

    @property
    def _current_alias_env(self) -> AliasEnv:
        """The naming env of the module that DECLARED what is being verified.

        This program's env, except while an IMPORTED generic's clone is under
        verification — then the defining module's, entered by
        :meth:`_declaring_module_scope` (#1208).  Codegen names the very same
        clone under the very same env (``_clone_alias_env``), so a slot the
        verifier proves about is the slot the emitted code reads.
        """
        return (
            self._alias_env if self._decl_alias_env is None
            else self._decl_alias_env
        )

    @property
    def _current_source(self) -> str:
        """The source text of the module that DECLARED what is being verified.

        This program's, except while an IMPORTED generic's clone is under
        verification — then the defining module's, entered by the same
        :meth:`_declaring_module_scope` that swaps the naming env (#1220).  A
        clause quoted out of the wrong buffer names a line that file does not
        have: the clone's helper contracts sit past the end of a shorter
        importer, so the ``Precondition:`` line vanished from the message.
        """
        return self.source if self._decl_source is None else self._decl_source

    @property
    def _current_file(self) -> str | None:
        """The file name of the module that DECLARED what is being verified.

        Travels with :py:attr:`_current_source` so a diagnostic's line number
        and the file it names always come from one buffer (#1220).
        """
        return self.file if self._decl_file is None else self._decl_file

    @contextlib.contextmanager
    def _declaring_module_scope(
        self, origin: tuple[str, ...] | None,
    ) -> Iterator[None]:
        """Verify the enclosed declarations as module *origin* wrote them.

        Every half of "which file is this?" rides this one scope: the naming
        env its slots render against (#1208), the source buffer its clauses are
        quoted from, the file name its diagnostics point at (#1220), and the
        function registry its bare calls resolve in (#1241).  ``None`` is a
        main-file declaration and keeps this program's.  Entered and left
        together, so a clone named in one module can never quote another's
        text, send a reader to another's line number, or call another's
        same-named function.
        """
        saved = (self._decl_alias_env, self._decl_source, self._decl_file,
                 self._decl_fn_scope)
        self._decl_alias_env = self._alias_env_for_module(origin)
        self._decl_source = self._source_for_module(origin)
        self._decl_file = self._file_for_module(origin)
        self._decl_fn_scope = (
            None if origin is None else self._module_scopes.get(origin)
        )
        try:
            yield
        finally:
            (self._decl_alias_env, self._decl_source,
             self._decl_file, self._decl_fn_scope) = saved

    def _alias_env_for_module(self, origin: tuple[str, ...] | None) -> AliasEnv:
        """Module *origin*'s naming env; this program's for ``None`` or an
        unregistered path (#1208)."""
        if origin is None:
            return self._alias_env
        return self._module_alias_envs.get(origin, self._alias_env)

    def _source_for_module(self, origin: tuple[str, ...] | None) -> str:
        """Module *origin*'s source text; this program's for ``None`` or an
        unregistered path (#1220)."""
        if origin is None:
            return self.source
        return self._module_sources.get(origin, self.source)

    def _file_for_module(self, origin: tuple[str, ...] | None) -> str | None:
        """Module *origin*'s file name; this program's for ``None`` or an
        unregistered path (#1220)."""
        if origin is None:
            return self.file
        return self._module_files.get(origin, self.file)

    @staticmethod
    def _fn_naming_scope(
        env: AliasEnv,
        decl: ast.FnDecl,
        enclosing: tuple[ast.FnDecl, ...] = (),
    ) -> AliasEnv:
        """*env* narrowed by every ``forall`` variable in scope over *decl*.

        A type parameter SHADOWS a same-named module alias for the whole
        signature and body (``_check_fn`` binds it first), and a ``where``
        helper inherits its ancestors' as well as its own — the same
        accumulation :func:`~vera.slots.fn_scopes` performs.  Rendering a
        generic's parameters against the bare module env instead merges two
        parameter stacks the checker kept apart, so the two conjuncts of one
        ``requires`` land on one slot and the premises go unsatisfiable — which
        proves anything (#1208 review, probe ``v01``).
        """
        return fn_slot_scope(env, (
            *(v for e in enclosing for v in e.forall_vars or ()),
            *(decl.forall_vars or ()),
        ))

    def _alias_env_for_generic(self, key: str | None) -> AliasEnv:
        """The naming env a generic registered under *key* was DECLARED in.

        ``None`` or an unrecorded key is a main-file generic and renders against
        this program's env; an imported one renders against its own module's
        (#1208), which is what codegen's ``_clone_alias_env`` gives the same
        clone.  The De Bruijn recount in ``monomorphize_fn`` and the clone's
        re-declaration in ``_verify_fn`` must agree on it, or the verifier
        proves a body codegen never emits.
        """
        return self._alias_env_for_module(self._origin_module_for_generic(key))

    def _origin_module_for_generic(
        self, key: str | None,
    ) -> tuple[str, ...] | None:
        """The module a generic registered under *key* was DECLARED in, or
        ``None`` for a main-file generic.

        The single walk behind every per-generic origin question — the naming
        env (:meth:`_alias_env_for_generic`) and the source buffer its clauses
        quote from (:meth:`_source_for_module`) resolve the same key the same
        way, so the two cannot answer for different modules.

        *key* may be a lexical CHAIN (``parent$where$helper``), and the origin
        registry holds whichever ancestor the harvest recorded: an imported
        top-level generic under its bare or ``mod$…`` name, an imported
        generic nested under a non-generic function under the qualified chain
        that names it (``mod$ng$outer$where$mid``).  So the chain is probed
        whole and then one ``$where$`` segment shorter at a time, and the
        FIRST recorded ancestor wins — the most specific one, and a lexical
        descendant is declared in the same module as its ancestor either way.
        Taking only the outermost segment instead missed the nested-key case
        entirely (``mod$ng$outer`` is never a recorded key), so a helper
        beneath an imported nested generic recounted in the IMPORTER's
        namespace (#1208 round 2, probe ``m4``).
        """
        probe = key
        while probe is not None:
            origin = self._generic_origins.get(probe)
            if origin is not None:
                return origin
            ancestor, sep, _ = probe.rpartition("$where$")
            probe = ancestor if sep else None
        return None

    # -----------------------------------------------------------------
    # The types the program writes, read off the typed program (#1525)
    # -----------------------------------------------------------------

    def _written_type(self, te: ast.TypeExpr) -> Type:
        """The type the type expression *te* resolves to, as the checker
        resolved it (#1525): the typed program's entry for *te*'s identity,
        a clone's under its instance's substitution (:func:`vera.typed.build`),
        each refinement predicate in it read as the linked program's node.

        The verifier resolves no type of its own, so an alias, a type
        parameter and a data type of another module are each the type the
        program was checked against.  A type expression the check did not
        type is a defect of the table, never a type to guess."""
        ty = self._linked_type(self._typed.semantic_type(te))
        if ty is None:
            raise ValueError(
                f"the type expression {ast.format_type_expr(te)!r} at "
                f"{te.span} has no type in the typed program: the checker "
                f"types every type expression the verifier reads (#1525)")
        return ty

    def _resolve_effect_row(self, eff: ast.EffectRow) -> EffectRowType:
        """Resolve an effect row."""
        from vera.types import ConcreteEffectRow, EffectInstance
        if isinstance(eff, ast.PureEffect):
            return PureEffectRow()
        if isinstance(eff, ast.EffectSet):
            effects = []
            for e in eff.effects:
                if not isinstance(e, ast.EffectRef):  # pragma: no cover
                    continue
                eff_args: tuple[Type, ...] = ()
                if e.type_args:
                    eff_args = tuple(self._written_type(a) for a in e.type_args)
                effects.append(EffectInstance(e.name, eff_args))
            return ConcreteEffectRow(frozenset(effects))
        return PureEffectRow()  # pragma: no cover

    # -----------------------------------------------------------------
    # Verification
    # -----------------------------------------------------------------

    def link(self, program: ast.Program) -> ast.Program:
        """*program* as this verifier verifies it: linked (#1694).

        The resolver pass binds every call, type and constructor name of
        *program*, its modules and the prelude, and the link step names each
        declaration by its link name (:func:`vera.binding.link_program`), as
        code generation does before it compiles.  Linked once per program:
        the linked program itself, passed back, is returned as it is.
        """
        if program is self._linked_program:
            return program
        if self._linked is not None and program is self._linked_source:
            assert self._linked_program is not None  # noqa: S101
            return self._linked_program
        from vera.binding import linked_twins, source_twins

        # #1679: linked once, by the typed program, from the binding and the
        # prelude the check bound.
        linked = self._typed.linked
        self._linked = linked
        self._linked_source = program
        self._linked_program = linked.program
        self._resolved_modules = list(linked.modules)
        self._decl_of_link = {
            ident.link_name: ident for ident in linked.binding.decls}
        self._twins = source_twins(program, linked.program)
        self._linked_twins = linked_twins(program, linked.program)
        self._linked_types = {}
        for mod, lmod in zip(self._source_modules, linked.modules,
                             strict=True):
            source_twins(mod.program, lmod.program, self._twins)
            linked_twins(mod.program, lmod.program, self._linked_twins)
        return linked.program

    def _as_written(self, node: _NodeT) -> _NodeT:
        """*node* as the program writes it: the node the link step rebuilt
        it from, or *node* itself (a node the link step kept, or one this
        verifier built, such as a clone, whose names :meth:`displayed`
        spells)."""
        return cast(_NodeT, self._twins.get(id(node), node))

    def _written(self, expr: ast.Expr) -> str:
        """*expr* as a message quotes it (:meth:`_as_written`)."""
        return ast.format_expr(self._as_written(expr))

    def _written_binary(
        self, op: ast.BinOp, left: ast.Expr, right: ast.Expr,
    ) -> str:
        """``left op right`` as a message quotes it: a node built of the two
        operands as written and rendered whole, so each keeps the
        parentheses its precedence needs (#1573)."""
        return ast.format_expr(ast.BinaryExpr(
            op=op, left=self._as_written(left),
            right=self._as_written(right)))

    def result(self) -> VerifyResult:
        """This run's result, every name in it spelled as the program
        writes it (:meth:`displayed`)."""
        diagnostics, obligations = self.displayed(
            self.errors, self.obligations)
        return VerifyResult(
            diagnostics=diagnostics,
            summary=summarize(obligations, diagnostics),
            obligations=obligations,
            result_disclosed={
                self._shown_fn_key(key): sites
                for key, sites in self._result_disclosed_fns.items()
            },
            table=self._table,
        )

    def displayed(
        self, diagnostics: Sequence[Diagnostic],
        obligations: Sequence[ProofObligation],
    ) -> tuple[list[Diagnostic], list[ProofObligation]]:
        """*diagnostics* and *obligations* with every link name in them
        spelled as the program writes it (#1694): a ``where`` helper's and a
        module function's by its own name, a constructor's by its own and a
        module data type's as :func:`vera.binding.display_type_names` spells
        it.  The location of each says which file it is about."""
        if self._linked is None:
            return list(diagnostics), list(obligations)
        from vera.binding import display_link_names
        names = self._fn_source_names()
        shown_diags: list[Diagnostic] = []
        for diag in diagnostics:
            texts = (diag.description, diag.rationale or "", diag.fix or "")
            if not any("$" in text for text in texts):
                shown_diags.append(diag)
                continue
            description, rationale, fix = display_link_names(texts, names)
            shown_diags.append(replace(
                diag, description=description,
                rationale=rationale if diag.rationale else diag.rationale,
                fix=fix if diag.fix else diag.fix))
        shown_obls: list[ProofObligation] = []
        for obl in obligations:
            changes: dict[str, Any] = {}
            if obl.owner and "$" in obl.fn_name:
                changes["fn_name"] = obl.fn_name.rpartition("$where$")[2]
            if "$" in obl.expr_text:
                changes["expr_text"] = display_link_names(
                    (obl.expr_text,), names)[0]
            if obl.counterexample and any(
                    "$" in value for value in obl.counterexample.values()):
                changes["counterexample"] = {
                    key: display_link_names((value,), names)[0]
                    for key, value in obl.counterexample.items()
                }
            shown_obls.append(replace(obl, **changes) if changes else obl)
        return shown_diags, shown_obls

    def _fn_source_names(self) -> dict[str, str]:
        """Each function's link name that is not its source name, to that
        name: a ``where`` helper's own name, a module function's."""
        assert self._linked is not None  # noqa: S101
        return {
            ident.link_name: ident.name
            for ident in self._linked.binding.decls
            if ident.link_name != ident.name
        }

    def _shown_fn_key(self, key: str) -> str:
        """A disclosure key (:func:`disclosed_key`) as :meth:`displayed`
        spells a helper record's function name."""
        owner, sep, name = key.partition("\x1fwhere\x1f")
        if sep and "$where$" in name:
            return disclosed_key(name.rpartition("$where$")[2], owner)
        return key

    def register_program(self, program: ast.Program) -> None:
        """Run the registration passes without verifying anything.

        Public seam for the incremental session (#222 Phase B): the
        session registers the whole program once, then drives
        per-function verification selectively, replaying cached
        results for functions whose inputs are unchanged.  *program* is
        linked first (:meth:`link`); the session verifies the declarations
        of the program :meth:`link` returns.
        """
        program = self.link(program)
        self._register_modules(program)  # C7d: cross-module imports
        self._register_all(program)      # local declarations shadow imports
        # #1492/#1520: the call graph whose cycles decide which calls a
        # `decreases` measure has to be checked across — one per program the
        # verifier reads, keyed by the declarations it holds.
        self._register_call_graphs(program)
        # #991: pin each LOCAL top-level function's own info so the scoped
        # helper lookup can prefer it over a nested helper of the same name that
        # clobbered the flat registry (nested helpers register last).  This
        # mirrors codegen, which keeps top-level names bare and mangles nested
        # helpers — so a call that escapes every enclosing where-scope resolves
        # to the top-level function on both sides.
        for tld in program.declarations:
            if isinstance(tld.decl, ast.FnDecl):
                self._top_level_fn_infos[tld.decl.name] = self._fn_info_for_decl(
                    tld.decl, visibility=tld.visibility,
                )
        # #1208: registration has recorded every alias body (`TypeAliasInfo.body`)
        # and every ADT, so the naming environment is now complete for this
        # module.  Rebuilt here rather than lazily so it is a plain value: the
        # warm session re-registers per program and picks up the new one.
        self._alias_env = alias_env_from_environment(self.env)
        # #732: every instance of each generic, NOW, so both verify_program
        # (cold) and the warm incremental session — which both go through
        # register_program — verify the same set (keeps warm == cold).
        self._instances = self._typed_instances(program)
        # #1480: the calls this program's refinement predicates make, each of
        # which `_verify_refinement_declarations` obligates at its declaration.
        self._predicate_call_ids = frozenset(
            id(call)
            for site in refinement_declarations(program)
            for call in _calls_in(site.node.predicate)
        )

    # -- #732: the instances each generic is verified at ------------------

    def _typed_instances(
        self, program: ast.Program,
    ) -> dict[str, set[tuple[str, ...]]]:
        """Every instance of each generic the typed program holds (#1679),
        keyed by the generic's link name: the set code generation emits,
        derived once from the checker's instantiations, so the verifier
        verifies exactly the clones that run.

        Also registers what verifying them needs and the typed program does
        not hold itself: each module generic's declaration and the module it
        was declared in (#774, #1208), so its clones are verified at the
        importer's instances in their own module's scope, and the raw alias
        bodies the closure-argument obligations resolve a closure's formals
        through (#820)."""
        linked = self._linked
        assert linked is not None  # set by `link`  # noqa: S101
        # Reset: register_program may run repeatedly in a warm session.
        self._imported_generic_verify_decls = {}
        self._generic_origins = {}
        for lmod in linked.modules:
            for tld in lmod.program.declarations:
                ldecl = tld.decl
                if not isinstance(ldecl, ast.FnDecl):
                    continue
                if ldecl.forall_vars:
                    self._imported_generic_verify_decls.setdefault(
                        ldecl.name, ldecl)
                    self._generic_origins.setdefault(ldecl.name, lmod.path)
                    continue
                nested: dict[str, ast.FnDecl] = {}
                collect_nested_generic_decls(ldecl, nested)
                for gname, gdecl in nested.items():
                    self._imported_generic_verify_decls.setdefault(
                        gname, gdecl)
                    self._generic_origins.setdefault(gname, lmod.path)  # #1208
        if not self._closure_type_aliases:
            for tld in (*linked.prelude, *linked.program.declarations):
                decl = tld.decl
                if isinstance(decl, ast.TypeAliasDecl):
                    self._closure_type_aliases[decl.name] = decl.type_expr
                    if decl.type_params:
                        self._closure_type_alias_params[decl.name] = (
                            decl.type_params)
        result: dict[str, set[tuple[str, ...]]] = {}
        for inst in self._typed.instances:
            result.setdefault(inst.key, set()).add(inst.args)
        return result

    def _typed_instance(
        self, key: str, args: tuple[str, ...],
    ) -> Instance | None:
        """The typed instance of the generic *key* at *args*: for a `where`
        helper of a generic, the one under the instance of that generic
        whose clone is under verification."""
        template = self._typed.templates.get(key)
        if template is None:
            return None
        if template.ancestor is None:
            return self._typed.instance(key, args)
        for parent in reversed(self._verifying):
            if parent.key == template.ancestor:
                return self._typed.instance(key, args, parent)
        return None

    @property
    def summary(self) -> VerifySummary:
        """Derived on read from the reified obligation stream (#967).

        A computed property, not a stored field, so a caller that drives
        verification piecemeal (``register_program`` + ``_verify_fn``, the
        :class:`~vera.obligations.session.VerificationSession` pattern) can
        never observe a stale value — the tier counts always reflect exactly
        the obligations recorded so far.  The warm session derives its own
        summaries the same way, per function slice.
        """
        return summarize(self.obligations, self.errors)

    def verify_program(self, program: ast.Program) -> None:
        """Entry point: register modules, then local declarations, then verify.

        TWO PASSES WHEN, AND ONLY WHEN, SOMETHING WAS DISCLOSED (#1363).  A
        caller may prove a Tier-1 obligation from a callee's declared-type
        fact, which is sound exactly while the callee's own obligation for
        that type was DISCHARGED.  When it was merely disclosed — the run
        saying it could neither prove nor guard it — the caller's proof leans
        on something this run admitted it could not establish, and R1 makes
        that never Tier 1.

        Knowing which callees were disclosed needs their verification to have
        happened, and a forward reference is legal, so declaration order
        cannot supply it: pass one establishes the statuses, pass two re-runs
        with them known.  Pass two is skipped entirely when nothing was
        disclosed, which is the overwhelmingly common case, so the cost lands
        only on programs that actually have a disclosed obligation.
        """
        program = self.link(program)
        self.register_program(program)
        # #2013: the fixpoint is set up before the first pass, whose
        # refutations a later pass's questions are answered from.
        fixpoint = self._disclosure_fixpoint()
        fixpoint.begin(self)
        self._verify_all_declarations(program)
        self._rerun_until_disclosure_settles(program, fixpoint)

    def _disclosure_fixpoint(self) -> DisclosureFixpoint:
        """A fixpoint starting from the context this verifier holds."""
        return DisclosureFixpoint(PassContext(
            disclosed=self._disclosed_fns,
            unestablished=tuple(sorted(self._unestablished.items()))))

    def _rerun_until_disclosure_settles(
        self, program: ast.Program,
        fixpoint: DisclosureFixpoint | None = None,
    ) -> None:
        """Re-verify until the disclosed set stops growing (#1363, PR review).

        One extra pass is not enough.  Within a pass the set is fixed, so a
        function DISCLOSED during it taints nothing for the callers verified
        after it — and because a demotion can itself disclose (an ``ensures``
        demoted to ``tier3``/E534 makes its function disclosed), a chain
        propagates one hop per pass. A two-hop chain whose middle function is
        verified after its caller therefore still proved at Tier 1.

        Iterating to a FIXPOINT is what closes that: each pass is run with the
        union of every set the passes before it produced, so the set only ever
        grows and the loop terminates — bounded by the number of functions
        and the ranks of their reasons, since a pass that adds no name and
        raises no reason stops it (`DisclosureFixpoint`, shared with the warm
        session, #2017).
        """
        # #2017: what the next pass runs under is derived by the one
        # function the warm fixpoint uses too (`DisclosureFixpoint`), which
        # carries the store of what earlier passes refuted (#2013).
        if fixpoint is None:
            fixpoint = self._disclosure_fixpoint()
        while True:
            if fixpoint.next_pass(
                    self.obligations, self._result_disclosed_fns) is None:
                return
            fixpoint.begin(self)
            # Both buffers are rebuilt, matching the per-instance idiom in
            # `_verify_generic_instances`: a status and its diagnostic are
            # properties of the proof that produced them, and the previous
            # pass's proofs were made against a context this one no longer
            # offers.
            self.errors, self.obligations = [], []
            # The records a guard's predicate copy shares are this pass's.
            self._predicate_records = {}
            # The construction-position memo is a property of the buffer it
            # was built against: keeping it here would let the discarded
            # pass's entries suppress this pass's recordings, and the
            # obligation would vanish from the stream that is kept.
            self._construction_obligated = set()
            # #1407: rebuilt for the same reason — which functions hand on a
            # disclosed value is a property of the pass that translated them,
            # and this pass withholds more than the last did.  Recomputing
            # cannot shrink the set: the input `_disclosed_fns` only grows and
            # the analysis is monotone in it, so the fixpoint still terminates.
            self._result_disclosed_fns = {}
            # #2017: the binder counter restarts as it does in the warm
            # session's verifier, fresh for every pass, so a binder a later
            # pass names in a goal or a counterexample is the same name on
            # both paths.
            self._quantifier_seq = 0
            self.register_program(program)
            self._verify_all_declarations(program)

    def _verify_all_declarations(self, program: ast.Program) -> None:
        """One full verification pass over the program's own declarations."""
        self._verify_refinement_declarations(program)
        for tld in program.declarations:
            if isinstance(tld.decl, ast.FnDecl):
                self._verify_fn(tld.decl)
        self._verify_shadowed_module_generics()

    # -----------------------------------------------------------------
    # #1480: a refinement predicate, obligated once at its declaration
    # -----------------------------------------------------------------

    def _verify_refinement_declarations(self, program: ast.Program) -> None:
        """Discharge every refinement predicate *program* declares, once.

        Every §2.6.5 guard of a refinement type evaluates its predicate, on
        whatever value reaches it — a value the verifier proved satisfies the
        type, or, at a Tier-3 boundary, any value of the base type.  So the
        predicate's own operations are obligated here, at the declaration,
        under nothing but the base type's facts: a predicate that traps for
        some value of its base type is an ill-formed type, and one diagnostic
        where it is written is what an author can act on.  Obligating it at
        each use site instead would repeat the one obligation per use (R1's
        cost), and a type used nowhere would never be checked.

        The premises include the predicate's own control flow, which the
        compiled guard evaluates lazily: an `if`'s branches are walked under
        its condition, and the right operand of `&&`, `||` and `==>` under
        the left one (§4.6, #1501).
        """
        for site in refinement_declarations(program):
            name = getattr(site.owner, "name", "")
            with self._asking_of(name, site.node):
                self._verify_refinement_predicate(site)

    def _verify_refinement_predicate(
        self, site: RefinementDeclaration,
    ) -> None:
        """The declaration check for one refinement type (#1480)."""
        node, owner = site.node, site.owner
        if isinstance(owner, ast.FnDecl):
            # A refinement written in a function is read in that function's
            # scope: its `forall` variables, and the helpers a call in the
            # predicate resolves to, exactly as the guard codegen emits there.
            decl = owner
            self._set_fn_scope(decl, site.enclosing)
            env = self._fn_naming_scope(
                self._current_alias_env, decl, site.enclosing)
            lookup = self._scoped_fn_lookup(decl, site.enclosing)
            type_text = ast.format_type(self._as_written(node))
            owner_text = owner.name
        else:
            name = getattr(owner, "name", "")
            params = getattr(owner, "type_params", None) or ()
            decl = ast.FnDecl(
                name=name, forall_vars=None,
                forall_constraints=None, params=(),
                return_type=node.base_type, contracts=(),
                effect=ast.PureEffect(),
                body=ast.Block(statements=(), expr=node.predicate),
                where_fns=None, span=node.span,
            )
            self._scope_fn_names = frozenset()
            self._scope_owner = name
            self._scope_is_helper = False
            self._tainted_sites = []
            env = fn_slot_scope(self._current_alias_env, tuple(params))
            lookup = self._scoped_fn_lookup(decl, ())
            # An alias IS the type's name; any other declaration holds the
            # refinement somewhere inside its own text.
            is_alias_body = (isinstance(owner, ast.TypeAliasDecl)
                             and owner.type_expr is node)
            type_text = name if is_alias_body else ast.format_type(self._as_written(node))
            owner_text = "" if is_alias_body else name
        self._tainted_reasons = set()
        smt = self._fresh_smt(CalleeScope(env, lookup))
        # The binder is bound under the key its references resolve through
        # and under the base's own slot name, as every translator of a
        # predicate binds it (`_translate_refined_predicate`,
        # `refinement_binder_parts`).
        base_key = naming.slot_name_or_none(node.base_type, env)
        binder_key = naming.predicate_binder_key(node.predicate, env)  # pragma: no mutate — no test of the #1226 and #1208 files, this instrument or test_verifier_refinements.py at --matrix=full tells None apart: base_key is the base's slot name with aliases resolved, the key the references resolve through
        base_ty = self._written_type(node.base_type)
        # Named, where a counterexample lists it, by the base's slot name, as a
        # parameter of the base's type is (`@Option<Int>.0`), not by the
        # traversal's first reference, which can be a binder inside the
        # predicate (an arm's `@Int`; #1871).
        binder_name = f"@{base_key or binder_key or 'binder'}.0"  # pragma: no mutate — the fallbacks are unreached: every base a refinement is written over has a slot name; the name is pinned by test_repro_a_predicate_binds_its_binder_under_its_own_key
        binder = self._declare_value(smt, binder_name, base_ty)  # pragma: no mutate — equivalent as None: the constant is reached through slot_env and listed under binder_name by declare_input; nothing reads its solver name in this fresh context
        smt.declare_input(binder_name, binder, base_ty)
        # Not *checked* (#2158): no check holds the binder to its base type.
        # A guard evaluates the predicate on any value of the base, and a
        # refinement over a refinement has none (`refinement_guard`).
        facts = self._declared_type_facts(smt, base_ty, binder)
        if base_ty == BYTE:
            # A `@Byte` is modelled as an unbounded integer; its range is a
            # fact about every value of the base type.
            facts.extend(byte_range(cast("z3.ExprRef", binder)))
        # In the solver, not only in the walks' assumption list: a call in
        # the predicate has its precondition checked as the SMT layer
        # translates it, against what the solver holds.
        for fact in facts:
            smt.assume_everywhere(fact)
        slot_env = SlotEnv()
        if base_key is not None:
            slot_env = slot_env.push(base_key, binder)
        if binder_key is not None and binder_key != base_key:
            slot_env = slot_env.push(binder_key, binder)
        self._opaque_shadows = []
        self._walk_evaluated(
            decl, [node.predicate], smt, slot_env, facts,
            EvaluatedAt("predicate", type_text=type_text, owner=owner_text),
        )

    def _verify_shadowed_module_generics(self) -> None:
        """Verify each IMPORTED generic's clone at the type args the importer
        instantiates it at (CR 3519156263).

        An imported generic's clone is what actually RUNS for a cross-module
        call, but its body is defined in another module and so is never reached
        by the ``program.declarations`` loop.  The defining module only Tier-3s
        an uninstantiated generic, so without this pass an imported generic with
        a LYING contract runs its clone unverified — a false Tier-1 (verify
        clean, run violates the clone's postcondition).  Verifying the MODULE
        body here at its own instances catches a lying contract as an honest
        E500.  Each is keyed by its link name, ``mod$<path>$<name>`` (#1694):
        the name the linked program calls it by and discovery records its
        instances under, which no local generic has.
        """
        for gname, gdecl in sorted(
            self._imported_generic_verify_decls.items(),
        ):
            cts = self._instances.get(gname, set())
            if cts:
                self._verify_generic_instances(
                    gdecl, tuple(sorted(cts)), clone_name=gname,
                )

    # -- #732: per-monomorphization verification + aggregation -------------

    def _verify_generic_instances(
        self,
        decl: ast.FnDecl,
        instances: tuple[tuple[str, ...], ...],
        enclosing: tuple[ast.FnDecl, ...] = (),
        clone_name: str | None = None,
        origin_key: str | None = None,
    ) -> None:
        """Verify each concrete instantiation of a generic, then aggregate.

        Each instantiation is monomorphized to a concrete clone — named
        *clone_name* (default: the generic's own ``decl.name``) — and run through
        the normal non-generic path into a scratch buffer.  The per-instance
        obligations are then aggregated one-per-source-site with meet semantics,
        so a generic-body bug surfaces once (naming the failing instantiation)
        rather than once per instantiation.

        *clone_name* is the CANONICAL discovery key this generic is instantiated
        under (#1029, R5): the main path passes ``None`` (a local / bare-name
        generic keeps its source name so recursion/decreases resolve by name and
        diagnostics anchor at the source), but an IMPORTED-PRIVATE or SHADOWED
        module generic passes its ``mod$<path>$name`` base — so when its own
        nested generic where-helper is verified, the enclosing-chain
        reconstruction below (``$where$``-join of ancestor NAMES) rebuilds the
        SAME ``mod$<path>$name$where$ginner`` key discovery recorded and codegen
        emits.  Without it the chain rebuilt a bare ``name$where$ginner`` key
        discovery never produced, dropping the helper to the uninstantiated E520
        path and leaving a LYING nested contract a false Tier-1.  The
        user-facing aggregate diagnostic still names ``decl.name`` (the bare
        source name), never the synthetic ``mod$…`` key.

        *enclosing* is the generic's ancestor chain (non-empty exactly when it
        is a nested where-helper), threaded into each clone's ``_verify_fn`` so
        the clone's scoped helper lookup sees the ancestors' helpers (#991 /
        PR #1013 review).  The top-level call sites (shadowed / imported
        generic verification) pass nothing — those generics are genuinely
        top-level and an empty chain is correct there.

        #1208: an IMPORTED generic is monomorphized AND verified in the
        namespace of the module that declared it — the same env codegen's
        ``_clone_alias_env`` hands the same clone.  Under the importer's env,
        the De Bruijn recount and the clone's parameter re-declaration both
        render an alias-typed parameter as a class it is not, so the verifier
        proves a body codegen does not emit: verify clean, trap at run.

        *origin_key* is that namespace lookup's key where it differs from the
        clone's NAME.  A nested where-helper keeps its bare source name on the
        clone (so recursion, ``decreases`` and diagnostics resolve as written)
        while its origin is recorded against the lexical CHAIN its ancestor
        was harvested under — the key ``_verify_fn`` already rebuilds to find
        the instances.  Passing it separately is what keeps this side in step
        with the discovery-time recount, which reaches the same env from the
        same chain (#1208 round 2): the two rendering the helper in different
        namespaces is the exact desync the origin registry exists to close,
        and it was invisible only while BOTH were wrong.
        """
        per_instance: list[
            tuple[tuple[str, ...], list[ProofObligation], list[Diagnostic]]
        ] = []
        assert decl.forall_vars is not None  # generic by construction  # noqa: S101
        # #1208: the declaring module's env for an imported generic (keyed by
        # the canonical discovery key — `origin_key` where the caller has one
        # that is not the clone's name, else `clone_name`), this program's
        # otherwise.
        origin_module = self._origin_module_for_generic(
            origin_key or clone_name or decl.name)
        for concrete in instances:
            # #1679: the clone the typed program built for this instance,
            # the one code generation emits, under the generic's own name so
            # its recursion, `decreases` and messages resolve as written.
            inst = self._typed_instance(clone_name or decl.name, concrete)
            if inst is None or inst.clone is None:
                continue
            clone = replace(inst.clone, name=clone_name or decl.name)
            # Verify each instance into scratch error/obligation buffers so its
            # per-instance obligations don't pollute the aggregate stream; the
            # meet-collapsed obligations are re-appended below.  The summary is
            # derived from the final obligation stream (#967), so it needs no
            # save/restore here.
            saved = (self.errors, self.obligations)
            saved_construction = self._construction_obligated
            self.errors, self.obligations = [], []
            # Saved and restored with the buffer, for the same reason.
            self._construction_obligated = set()
            # PR #972 review (pre-existing): the #747 side-tables are span-keyed
            # and the clone keeps its source spans, so lookups inside the clone
            # answer the GENERIC types.  Publish this instance's TypeVar →
            # concrete-Type mapping so `_resolved_type_of` / `_target_type_of`
            # substitute through it — else `Some(@T)` on `@Option<T>.0` at
            # T = Nat reads an `Option<T>` scrutinee, sees a TypeVar field
            # under a @Nat binder, and E503s an impossible narrowing.
            saved_subst = self._instance_subst
            recorded: list[int] = []
            self._instance_subst = dict(inst.sigma)
            try:
                # forall_vars=None → normal path; the ancestor chain rides
                # along so a nested generic's clone resolves helper calls
                # lexically (PR #1013 review).  #1208: the clone's parameters
                # re-declare under the SAME env the recount above renamed them
                # in — a clone recounted in one namespace and re-declared in
                # another resolves references onto the wrong parameters.
                recorded = self._record_clone_sources(
                    clone, self._graph_source(decl, origin_module))
                self._verifying.append(inst)
                with self._declaring_module_scope(origin_module):
                    self._verify_fn(clone, enclosing=enclosing)
            finally:
                if self._verifying and self._verifying[-1] is inst:
                    self._verifying.pop()
                for key in recorded:
                    self._clone_source.pop(key, None)
                self._instance_subst = saved_subst
                inst_obl, inst_err = self.obligations, self.errors
                self.errors, self.obligations = saved
                self._construction_obligated = saved_construction
            per_instance.append((concrete, inst_obl, inst_err))
        self._aggregate_generic_instances(decl, per_instance)

    def _aggregate_generic_instances(
        self,
        decl: ast.FnDecl,
        per_instance: list[
            tuple[tuple[str, ...], list[ProofObligation], list[Diagnostic]]
        ],
    ) -> None:
        """Collapse per-instance obligations to one per source site (meet).

        Each source obligation recurs once per instantiation at the same span.
        Group by content key, take the worst status across instantiations (so
        any reachable counterexample dominates — never a false Tier-1), append
        one met-status obligation per source site, and re-emit the
        representative diagnostic.  The summary is derived from the resulting
        obligation stream (#967, :func:`summarize`), so the appended obligation
        is the whole count — obligations<->summary<->diagnostics stay in the
        mirror the test_obligations.py differential pins.
        """
        source_statuses: dict[str, tuple[str, ...]] = {
            "verified": ("verified",),
            "tier3": ("tier3", "timeout"),
            "tier3_unguarded": ("tier3_unguarded",),
            "violated": ("violated",),
        }
        # #1345 (PR review): a diagnostic with NO obligation behind it is
        # dropped by the grouping below, which is keyed on obligations.  W003
        # is exactly that shape — `assume` emits a warning and records no
        # obligation, because an assumption discharges nothing — so an
        # `assume` inside an instantiated generic warned per instance and then
        # reached neither the stream nor `summarize`, violating spec 6.2.6's
        # MUST-per-assume for every generic body.  Re-emitted once per SITE,
        # not once per instantiation: the source `assume` is one statement
        # however many times its enclosing generic is instantiated.
        seen_obligation_free: set[tuple[str, int, int, str]] = set()
        for _concrete, _obls, errs in per_instance:
            for diag in errs:
                if diag.error_code != "W003":
                    continue
                loc = diag.location
                site = (diag.error_code, getattr(loc, "line", 0),
                        getattr(loc, "column", 0), diag.description)
                if site in seen_obligation_free:
                    continue
                seen_obligation_free.add(site)
                self.errors.append(diag)

        groups: dict[str, list[tuple[tuple[str, ...], ProofObligation]]] = {}
        order: list[str] = []
        errs_by_instance: dict[tuple[str, ...], list[Diagnostic]] = {}
        for concrete, obls, errs in per_instance:
            errs_by_instance[concrete] = errs
            # Per-instance ordinal among obligations sharing a source site:
            # projection/destructure paths can record several distinct
            # obligations of the same kind at the same node (e.g. each component
            # of a tuple destructure), and an instantiation produces them in the
            # same order, so the ordinal distinguishes them WITHIN an instance
            # while still merging the k-th across instances (PR #767 review).
            occurrences: dict[str, int] = {}
            for ob in obls:
                # Group by SOURCE SITE, not content_key(): content_key() folds
                # in expr_text, which is monomorphised (`@Int...` vs `@Bool...`),
                # so the same source obligation would split per instantiation and
                # the meet would no longer be one result per site (PR #767
                # review).  Fall back to content_key() only for span-less obls.
                base_key = (
                    f"{ob.fn_name}\x1f{ob.kind}\x1f{ob.line}\x1f{ob.column}"
                    if ob.line or ob.column
                    else ob.content_key()
                )
                ordinal = occurrences.get(base_key, 0)
                occurrences[base_key] = ordinal + 1
                key = f"{base_key}\x1f{ordinal}"
                if key not in groups:
                    groups[key] = []
                    order.append(key)
                groups[key].append((concrete, ob))

        agg_start, err_start = len(self.obligations), len(self.errors)
        for key in order:
            members = groups[key]
            met = self._meet_status([ob.status for _, ob in members])
            rep_concrete, rep_ob = next(
                (
                    (c, o) for c, o in members
                    if o.status in source_statuses[met]
                ),
                members[0],
            )
            self.obligations.append(replace(
                rep_ob, status=met,
                rows=tuple(sorted({r for _, ob in members for r in ob.rows}))))
            # The summary is derived from the obligation stream (#967), so the
            # append above is the whole count.  A non-`verified` met status
            # still re-surfaces its representative diagnostic: `tier3` re-emits
            # the Tier-3 warning (E506 etc.) so an instantiated generic warns
            # like the non-generic path, and `violated` / `tier3_unguarded`
            # re-emit theirs at whatever severity the emitter chose — an error
            # for `violated` and for E538, a warning for E504/E506
            # (PR #767 review; #1451 for the severity).  `verified` is
            # silent.  Informational tier3 diagnostics are not synthesized if
            # the instance emitted none.
            if met != "verified":
                self._emit_aggregated_diagnostic(
                    decl, members, rep_concrete, rep_ob, errs_by_instance,
                )

        # A FUNCTION-level diagnostic sits at no obligation's span, so the
        # per-site re-emission above cannot reach it whatever its severity:
        # #1451's premise reports land on the `assume` or the `requires` that
        # is at fault, while the obligations they demote are on their own
        # lines.  The no-synthesis fallback then drops it and the aggregated
        # obligation names a code no diagnostic in the run carries — the same
        # silent accept the per-instance path exists to prevent, and this PR's
        # own class in the one path that RE-EMITS rather than emits (#1457
        # review, High 1).  The severity axis was closed first and was only
        # half of it; the span axis is this.
        #
        # Tied to the OBLIGATION STREAM rather than swept blind: only a code
        # that an aggregated, non-`verified` obligation actually carries is
        # re-emitted, so an informational warning the aggregation deliberately
        # declines to synthesize stays declined, and the corpus does not move.
        # Once per SITE and not once per instantiation, like the W003 sweep
        # above, because the source clause is one clause however many times its
        # generic is instantiated.
        # Minus what the per-site path has already surfaced for this
        # aggregation, including a SYNTHESIZED one: a `violated` obligation
        # whose diagnostic sits elsewhere is synthesised into an error above,
        # and re-emitting the instance's own copy beside it would report one
        # finding twice, at two severities.
        already = {
            d.error_code for d in self.errors[err_start:] if d.error_code
        }
        wanted = {
            o.error_code for o in self.obligations[agg_start:]
            if o.status != "verified" and o.error_code
        } - already
        if wanted:
            obligation_spans = {
                (ob.line, ob.column)
                for _c, obls, _e in per_instance for ob in obls
            }
            by_site: dict[tuple[str, int, int, str], list[tuple[str, ...]]] = {}
            site_diag: dict[tuple[str, int, int, str], Diagnostic] = {}
            for concrete, _obls, errs in per_instance:
                for diag in errs:
                    if diag.error_code not in wanted:
                        continue
                    loc = diag.location
                    line = getattr(loc, "line", 0)
                    column = getattr(loc, "column", 0)
                    if (line, column) in obligation_spans:
                        continue  # the per-site path already answered for it
                    site = (diag.error_code, line, column, diag.description)
                    if site in seen_obligation_free:
                        continue
                    by_site.setdefault(site, []).append(concrete)
                    site_diag.setdefault(site, diag)
            for site, concretes in by_site.items():
                seen_obligation_free.add(site)
                labels = sorted(
                    f"{decl.name}<{', '.join(c)}>" for c in concretes)
                shown = ", ".join(labels[:3])
                more = "" if len(labels) <= 3 else f" (+{len(labels) - 3} more)"
                diag = site_diag[site]
                self.errors.append(replace(
                    diag,
                    description=(
                        f"In generic function '{decl.name}' instantiated at "
                        f"{shown}{more}: {diag.description}"
                    ),
                ))

    def _emit_aggregated_diagnostic(
        self,
        decl: ast.FnDecl,
        members: list[tuple[tuple[str, ...], ProofObligation]],
        rep_concrete: tuple[str, ...],
        rep_ob: ProofObligation,
        errs_by_instance: dict[tuple[str, ...], list[Diagnostic]],
    ) -> None:
        """Re-emit the representative instance's diagnostic, prefixed with the
        instantiation(s) that exhibit the failing/unguarded outcome.

        The match is by (span, error code) where the obligation carries a
        code, and by (span, severity) where it does not — because an
        obligation's ``error_code`` does not always equal its diagnostic's: a
        violated ``ensures`` records the obligation with no code but the
        diagnostic carries ``E500``.  The severity is deliberately NOT part of
        the match once a code is in hand: a status does not determine a
        severity (**E538** is an error on a ``tier3_unguarded`` obligation),
        and inferring one dropped the diagnostic whose severity disagreed.  If
        no diagnostic matches, the outcome is still surfaced (synthesized from
        the obligation) — a violation must NEVER be silently dropped, which
        would be a false Tier-1.
        """
        severity = "error" if rep_ob.status == "violated" else "warning"
        # Group instantiation labels by the same equivalence `_meet_status`
        # uses: a Tier-3 aggregate folds `timeout` into `tier3`, so a mixed
        # tier3/timeout aggregate must list BOTH in the prefix, not only the
        # representative's exact status (PR #767 review).
        _tier3_class = {"tier3", "timeout"}
        labels = sorted(
            f"{decl.name}<{', '.join(c)}>"
            for c, o in members
            if (o.status in _tier3_class and rep_ob.status in _tier3_class)
            or o.status == rep_ob.status
        )
        shown = ", ".join(labels[:3])
        more = "" if len(labels) <= 3 else f" (+{len(labels) - 3} more)"
        prefix = (
            f"In generic function '{decl.name}' instantiated at "
            f"{shown}{more}: "
        )
        # Matched by (span, CODE) at either severity where the obligation
        # carries a code, and by (span, severity) only where it does not.  A
        # severity derived from the STATUS was true of every code until E538
        # became an error on a `tier3_unguarded` obligation (#1451, MD-7):
        # the lookup then missed, the no-synthesis fallback below declined,
        # and the refusal was dropped — the obligation said E538 and neither
        # diagnostic stream said anything, which is this PR's own class in the
        # one path that RE-EMITS a diagnostic instead of emitting it.  A code
        # plus an exact span identifies the diagnostic; what severity it
        # carries is the emitter's to choose, not this function's to infer.
        src = next(
            (
                d for d in errs_by_instance.get(rep_concrete, [])
                if d.location.line == rep_ob.line
                and d.location.column == rep_ob.column
                and (
                    d.error_code == rep_ob.error_code
                    if rep_ob.error_code
                    else d.severity == severity
                )
            ),
            None,
        )
        if src is not None:
            self.errors.append(
                replace(src, description=prefix + src.description),
            )
            return
        if rep_ob.status != "violated":
            # tier3 / tier3_unguarded: the per-instance diagnostic is an
            # informational, runtime-guarded warning.  If it didn't surface in
            # this instance, don't synthesize a spurious one — the obligation is
            # already counted/guarded, so there is no soundness loss.
            return
        # pragma: no mutate start — no program reaches this synthesis (every .vera program in the tree, verified); only test_1451_a_diagnostic_survives_the_generic_collapse calls it, on a verifier built by hand
        # A violation MUST never be silently dropped (a false Tier-1).  No
        # diagnostic matched, so surface it straight from the obligation.  A
        # violated `ensures` records no error_code (its canonical diagnostic
        # E500 comes from the emitter), so restore it here — synthesised
        # diagnostics must stay error-code-stable (PR #767 review).
        synth_error_code = rep_ob.error_code or (
            "E500" if rep_ob.kind == "ensures" else ""
        )
        # The obligation's OWN file, not this program's: aggregation runs
        # AFTER `_declaring_module_scope` has been left, so `self.file` is the
        # entry program again while `rep_ob.line` numbers the module that
        # declared the clone.  Stamping the entry file here would pair a
        # foreign line number with the wrong name — the join `verify --json`
        # documents, broken in the one place that synthesises a diagnostic
        # instead of re-emitting one (PR #1239 review, outside-diff).
        # The line is quoted from the text of the file it numbers: this
        # program's, or the module's the verifier registered under it.
        ob_file = rep_ob.file or self.file
        ob_source = next(
            (self._module_sources[path]
             for path, file in self._module_files.items()
             if file == ob_file and path in self._module_sources),
            self.source if ob_file == self.file else "")
        self.errors.append(Diagnostic(
            description=(
                prefix
                + f"{rep_ob.kind} obligation `{rep_ob.expr_text}` is violated."
            ),
            **locate(ob_file, ob_source, rep_ob.line, rep_ob.column),
            rationale=(
                "A contract obligation was neither discharged statically nor "
                "matched a more specific diagnostic; it must still be surfaced "
                "rather than silently dropped (which would be a false Tier-1)."
            ),
            fix=(
                "Strengthen the precondition, add an `assert` to guide the "
                "proof, or correct the implementation so the obligation holds."
            ),
            spec_ref='Chapter 6, "Contracts"',
            severity="error",
            error_code=synth_error_code,
            tier=None,
        ))
        # pragma: no mutate end

    # -----------------------------------------------------------------
    # #1695: the rows a verified function lists, discharged
    # -----------------------------------------------------------------

    def _settle_rows(
        self, decl: ast.FnDecl, start: int, made_here: list[ProofObligation],
        *, premise: str | None = None,
    ) -> None:
        """Key the records verifying *decl* made to the table's rows, and
        discharge every row of *decl* exactly once.

        The table lists the obligations, and every record is made at a row
        and keyed to it where it is made (#1836): a node is discharged only
        where the table lists a row, so no record reaches here without one.
        A record answers the rows of its kind at the node it was recorded
        at (:meth:`_rows_discharged`, where it is made): a measure's operation re-evaluated at a
        self tail call is the measure's row in that call's evaluation, a
        binder's narrowing recorded at the value its pattern takes apart is
        the binder's row, and a refined return recorded at the body is the
        row of each component the return type checks (a ``@Nat`` return is
        discharged at each value leaf, in the body walk).  A record keyed to
        the rows of several sites, discharged once for a whole value, is one
        record naming all of them, never a copy at each.  No record is
        keyed by where it is located.

        One record per written site (the row's ``content_key``): a site's
        copies, each discharged in its own evaluation's context, share it,
        with the meet of their statuses (``violated`` first), and the record
        names every row.  Whether a row is guarded is the row's: a record a
        row with no check claims is checked at run time is disclosed instead
        (:meth:`_disclose_row`), and a guarded row's record is ``tier3``
        where the solver left it undecided."""
        rows = self._table.rows_of_function(decl)
        if rows is None:
            return
        generic = bool(decl.forall_vars)
        # The records made for this function, each keyed to its rows where it
        # was made; a `where` helper's (verified inside this function's
        # verification) and a generic's clones' aggregate are settled where
        # they were made.
        made = {id(o) for o in made_here}
        own = [o for o in self.obligations[start:] if id(o) in made]
        if not own and generic:
            return
        calls: dict[object, tuple[int, int]] = {}
        if decl.body is not None:
            for n in fold.walk(decl.body):
                site = _site_span(n)
                if isinstance(n, ast.FnCall) and n.node_id is not None and site:
                    calls[n.node_id] = (site.line, site.column)
        status: dict[int, list[ProofObligation]] = {}
        anchored: dict[int, set[int]] = {}
        spanning_recs: set[int] = set()
        kept: list[ProofObligation] = []
        for rec in own:
            if rec.kind not in _TABLE_KINDS:
                kept.append(rec)
                continue
            if not rec.rows:
                # No obligation: its disclosure, if it made one, goes too.
                self._retract_disclosure(rec)
            anchored[id(rec)] = set(rec.rows)
            for row_id in rec.rows:
                status.setdefault(row_id, []).append(rec)
            leaf = self._value_leaf_records.get(id(rec))
            if (leaf is not None and leaf() is rec
                    and rec.status in ("verified", "violated")):
                # Discharged once for the whole value, whose rows stand at
                # several of its leaves: one record names them all.  A
                # record left undecided (a closure body's opaque return) is
                # each leaf's own status, the one the row's fallback gives it.
                spanning_recs.add(id(rec))
        # One record per written site, in the order the rows are listed.
        by_site: dict[tuple[object, ...], list[obligation_table.Row]] = {}
        for row in rows:
            by_site.setdefault((row.content_key, row.path), []).append(row)
        # A record keyed to the rows of several sites (a value's, at each
        # leaf its rows stand at) was discharged once, for the whole value:
        # it is one record, where it was made, naming every one of those
        # rows, and its status is copied to no leaf it was not discharged
        # at (A3).  The sites it spans settle together.
        site_of = {row.id: (row.content_key, row.path) for row in rows}
        joined: dict[tuple[object, ...], tuple[object, ...]] = {
            k: k for k in by_site}

        def _root(k: tuple[object, ...]) -> tuple[object, ...]:
            while joined[k] != k:
                k = joined[k]
            return k

        spanning: set[tuple[object, ...]] = set()
        for rec_id, ids in anchored.items():
            if rec_id not in spanning_recs:
                continue
            keys = list(dict.fromkeys(site_of[i] for i in ids if i in site_of))
            for other_site in keys[1:]:
                joined[_root(other_site)] = _root(keys[0])
            if len(keys) > 1:
                spanning.add(keys[0])
        spans = {_root(spanned) for spanned in spanning}
        groups: dict[tuple[object, ...], list[obligation_table.Row]] = {}
        for site_key, site_rows_ in by_site.items():
            groups.setdefault(_root(site_key), []).extend(site_rows_)
        settled: list[ProofObligation] = []
        for root, site_rows in groups.items():
            whole = root in spans
            recs = [r for row in site_rows for r in status.get(row.id, ())]
            if not recs and site_rows[0].evaluation[:1] == ("predicate",):
                shared = self._predicate_records.get(
                    (obligation_table.ObligationTable._key(site_rows[0].node),
                     site_rows[0].kind))
                if shared is not None:
                    # A guard's copy of a predicate: the declaration's
                    # record is the site's, and names this copy's rows.
                    shared.rows = tuple(dict.fromkeys(
                        (*shared.rows, *(row.id for row in site_rows))))
                    continue
            if not recs:
                # A site no step of the verification decided (a binder in a
                # measure, a clause binder whose payload mixes `@Nat` with a
                # refined component, #1542): it is not proved, so its record
                # is Tier 3, and the row's guard below keeps it where a check
                # answers the row and discloses it where none does.
                recs = [self._undecided_record(decl, site_rows[0])]
            met = self._meet_status([r.status for r in recs])
            if met == "tier3" and any(r.status == "timeout" for r in recs) and all(
                    r.status in ("timeout", "verified") for r in recs):
                met = "timeout"
            # The record the meet takes its status from; where that is a
            # copy recorded at another site (a measure at a self tail call),
            # the record says so, and is located at the written site.
            decided = next((r for r in recs if r.status == met),
                           next((r for r in recs if r.status != "verified"), recs[0]))
            # One diagnostic per record: a discharge of this site alone that
            # the site's record does not take its status from takes its
            # diagnostic with it.
            site_ids = {row.id for row in site_rows}
            for other in recs:
                if other is not decided and anchored.get(id(other), {-1}) <= site_ids:
                    self._retract_diagnostic(other, keep=decided)
            head = None if whole else _site_span(site_rows[0].node)
            base = next((r for r in recs if head is not None
                         and (r.line, r.column) == (head.line, head.column)), None)
            record = replace(decided, status=met,
                             rows=tuple(row.id for row in site_rows),
                             expr_text=(base.expr_text if base is not None
                                        else decided.expr_text if whole
                                        else site_rows[0].content_key[2]))
            if head is not None:
                record = replace(record, line=head.line, column=head.column,
                                 end_line=head.end_line, end_column=head.end_column)
            tail_calls = {calls.get(row.evaluation[1]) for row in site_rows
                          if row.evaluation and row.evaluation[0] == "measure_call"}
            if met != "verified" and (decided.line, decided.column) in tail_calls:
                record = replace(record, expr_text=(
                    f"{record.expr_text} (at the self tail call at "
                    f"{decided.line}:{decided.column})"))
            elif head is not None and decided.error_code and (
                    decided.line, decided.column) != (head.line, head.column):
                # The record stands at its row; the diagnostic that reports
                # it stands there too (a tail call's copy keeps its error at
                # the call, which the record names).
                self._relocate_diagnostic(decided, head)
            if site_rows[0].path and not whole:
                # A component of the site's value is its own obligation: the
                # path names it, in the text the record's identity hashes.
                record = replace(record, expr_text=(
                    f"{record.expr_text} [{'.'.join(site_rows[0].path)}]"))
            static = self._static_reason(decided)
            if static is not None:
                self._note_static_reason(record, static)
            record = self._guarded_by_row(record, site_rows)
            settled.append(record)
        if premise is not None:
            # Under a refused premise set nothing is proved (#1451): a row
            # this settling discharged `verified` is withheld as the
            # function's other records were.
            settled = [replace(r, status="tier3_unguarded", error_code=premise)
                       if r.status == "verified" else r for r in settled]
            kept = [replace(r, status="tier3_unguarded", error_code=premise)
                    if r.status == "verified" else r for r in kept]
        own_ids = {id(o) for o in own}
        self.obligations[start:] = [
            o for o in self.obligations[start:] if id(o) not in own_ids
        ] + kept + settled

    def _undecided_record(
        self, decl: ast.FnDecl, row: obligation_table.Row,
    ) -> ProofObligation:
        """The record of *row*'s site where no step of verifying *decl*
        decided it: ``tier3``, located at the row, with no outcome a solver
        gave.  :meth:`_settle_rows` names the site's rows on it and gives it
        the status the row's guard allows (:meth:`_guarded_by_row`)."""
        site = _site_span(row.node)
        record = ProofObligation(
            fn_name=decl.name,
            kind=row.kind,
            expr_text=row.content_key[2],
            status="tier3",
            line=site.line if site else 0,
            column=site.column if site else 0,
            file=self._current_file,
            owner=self._scope_owner if self._scope_is_helper else "",
            end_line=site.end_line if site else 0,
            end_column=site.end_column if site else 0,
            rows=(row.id,),
        )
        self._note_static_reason(
            record, "no step of the verification decided it")
        return record

    def _note_static_reason(self, rec: ProofObligation, reason: str) -> None:
        """Keep *reason*, why *rec* was not discharged statically, for the
        disclosure its row may make (:meth:`_disclose_row`)."""
        self._static_reasons[id(rec)] = (weakref.ref(rec), reason)

    def _static_reason(self, rec: ProofObligation) -> str | None:
        entry = self._static_reasons.get(id(rec))
        if entry is None or entry[0]() is not rec:
            return None
        return entry[1]

    def _retract_diagnostic(
        self, rec: ProofObligation, *, keep: ProofObligation,
    ) -> None:
        """Remove the one diagnostic reporting *rec* (its code, at its
        location), a discharge of a row whose record is *keep*'s; a
        diagnostic *keep* reports at the same place is left standing."""
        if not rec.error_code:
            return
        at = [i for i, d in enumerate(self.errors)
              if d.error_code == rec.error_code
              and d.location.line == rec.line
              and d.location.column == rec.column]
        if (keep.error_code, keep.line, keep.column) == (
                rec.error_code, rec.line, rec.column) and len(at) < 2:
            return
        if at:
            del self.errors[at[-1]]

    def _relocate_diagnostic(
        self, rec: ProofObligation, head: ast.Span,
    ) -> None:
        """Move the one diagnostic reporting *rec* (its code, at its
        location) to *head*, the site of the row it was keyed to."""
        for i, d in enumerate(self.errors):
            if (d.error_code == rec.error_code
                    and d.location.line == rec.line
                    and d.location.column == rec.column):
                self.errors[i] = replace(d, **locate(
                    d.location.file, self._current_source,
                    head.line, head.column))
                return

    def _rows_taking(self, node: ast.Node, kind: ObligationKind) -> bool:
        """Whether a discharge of *node* answers a row of *kind* of the
        function under verification, in the evaluation in progress
        (:meth:`_rows_discharged`): the traversal discharges a node only
        where the table lists such a row (#1836).  Outside a function a
        refinement predicate is verified at its declaration (#1480), once
        for every guard's copy and for a type no guard reads, which the
        table lists no copy of: the declaration is its own obligation
        (:meth:`_declaration_takes`)."""
        frame = self._fn_frames[-1] if self._fn_frames else None
        if frame is None:
            return self._declaration_takes(node, kind)
        return bool(self._rows_answered(frame, node, kind))

    def _rows_answered(
        self, frame: _FnFrame, node: ast.Node, kind: ObligationKind,
    ) -> list[obligation_table.Row]:
        """The rows of *frame* a discharge of *node* would answer
        (:meth:`_rows_discharged`), asked before any record is made."""
        if frame.rows is None:
            return []
        at = self._evaluated_at
        saved = self._leaf_rows_branch
        try:
            return self._rows_discharged(
                kind, node, None, at.call if at is not None else None,
                frame.rows, frame.decl) or []
        finally:
            self._leaf_rows_branch = saved

    def _decided_by_component(self, node: ast.Expr) -> bool:
        """Whether each refinement row a discharge of the value *node*
        answers is a component's that the binding walk decides by itself
        (:meth:`_decide_below_head`).  One query over the whole value has
        one verdict, and written to every row it refused a component that
        holds beside one that does not (#2072).

        A value a ``handle`` yields is not: the facts a statement of the
        handled body establishes for the next are not all known to the walk,
        so a row it refuses at a leaf there may be one the program meets."""
        frame = self._fn_frames[-1] if self._fn_frames else None
        if (frame is None
                or next(_handle_value_skeleton(node), None) is not None):
            return False
        rows = self._rows_answered(frame, node, "refine_bind")
        walked = {r.id for r in _below_head_rows(frame)}
        return bool(rows) and all(r.id in walked for r in rows)

    def _declaration_takes(self, node: ast.Node, kind: ObligationKind) -> bool:
        """Whether a refinement predicate verified at its declaration
        discharges *node*'s *kind*: every operation that can trap, by the
        operation's own rule, since a declaration no guard reads has no copy
        the table lists (a non-zero literal divisor and a `@Nat` subtraction
        the sign check covers hold; an `Int` sum overflows where its width
        does).  A quotient's ``INT_MIN / -1`` is the table's rule alone
        (#1598): discharged where it lists the row at a guard's copy."""
        if kind == "div_zero" and isinstance(node, ast.BinaryExpr):
            return not (isinstance(node.right, ast.IntLit) and node.right.value != 0)
        if kind == "nat_sub" and isinstance(node, ast.Expr):
            return self._is_guarded_nat_subtraction(node)
        if (kind == "int_overflow" and isinstance(node, ast.BinaryExpr)
                and node.op in (ast.BinOp.ADD, ast.BinOp.SUB, ast.BinOp.MUL)):
            ovf_type = self._overflow_arith_fail_closed(node)
            return ovf_type is not None and not (
                node.op == ast.BinOp.SUB
                and ovf_type == "Nat"  # pragma: no mutate — equivalent: a subtraction of two operands the checker types `Nat` is `_is_guarded_nat_subtraction`'s, answered at `nat_sub` first, so this row is never asked of it
            )
        if kind == "int_overflow" and isinstance(node, ast.UnaryExpr):
            # A negation is `0 - x` (#1875), by the table's own rule.
            return obligation_table.negation_obligated(
                node, self._resolved_type_of(node.operand))
        if kind in ("float_to_int_domain", "index_bounds", "assert") or (
                kind == "int_overflow" and isinstance(node, ast.FnCall)):
            return True
        return bool(self._table.rows_of(node, kind, path=None, evaluation=None))

    def _narrowing_binder(
        self, decl: ast.FnDecl, binder: ast.Node, kind: ObligationKind,
        narrows: bool,
    ) -> bool:
        """Whether a binder with a row is discharged by the solver: where
        its value narrows into it.  A binder at its value's own type has
        nothing to prove beyond the type the value carries, which the
        solver cannot read off an opaque component (its accessor holds no
        fact), so its row is left to the check that guards it: ``tier3``,
        recorded here (#1836)."""
        if narrows:
            return True
        rows = self._binder_rows(binder, kind)
        if rows and isinstance(binder, (ast.Pattern, ast.TypeExpr)):  # pragma: no mutate — equivalent: every caller passes a `Pattern` or a `TypeExpr`, and none passes one with no row of *kind* (the table lists a refined binder's row always, and a `Nat` binder's by the narrowing the caller reads), so `rows` is never empty here
            self._record_obligation(
                decl.name, kind, binder, "tier3",
                rows=tuple(r.id for r in rows),  # pragma: no mutate — equivalent: without it the record is keyed at the binder by `_rows_discharged`, which finds the same rows
                expr_text=rows[0].content_key[2])
        return False

    def _nat_value_site(
        self, decl: ast.FnDecl, value: ast.Expr, targeted: bool,
    ) -> bool:
        """Whether a value with a head ``nat_bind`` row is discharged by the
        solver: where the position holds it to `Nat` (*targeted*: the
        formal's or field's type, or the checker's recorded target there)
        and it narrows.  Elsewhere the requirement reached the value from
        an enclosing position (a later element of an array literal whose
        first fixed the element type, spec §4.12.1; a `Set` element or a
        `Map` key, whose formal is the erased base): this position records
        nothing, and the row is decided where the construction descent
        reaches the value from the type its position states (#1943), or,
        where nothing decides it, is left to its check once the function is
        done (`_settle_rows`).  A ``tier3`` recorded here as well stood
        beside that verdict as a second record of one row, and the meet of
        the two kept a proved row at Tier 3."""
        rows = self._head_rows(value, "nat_bind")
        if not rows:
            return False
        return targeted and self._narrows_into_nat(value)

    def _leave_binder_rows(
        self, decl: ast.FnDecl, binder: ast.TypeExpr, kind: ObligationKind,
    ) -> None:
        """Record ``tier3`` a literal destructure's binder rows that the
        discharge of its component value did not key: the value's record is
        the component's row, and the binder's row is the destructure's
        check over the same value, left to it (#1836)."""
        frame = self._fn_frames[-1] if self._fn_frames else None  # pragma: no mutate — equivalent: called only from the binding pass, inside `_verify_fn`'s frame
        if frame is None:
            return
        done = {i for rec in frame.made for i in rec.rows}
        left = [r for r in self._binder_rows(binder, kind) if r.id not in done]
        if left:
            self._record_obligation(
                decl.name, kind, binder, "tier3",
                rows=tuple(r.id for r in left),  # pragma: no mutate — equivalent: without it the record is keyed at the binder by `_rows_discharged`, which finds the same rows
                expr_text=left[0].content_key[2])

    def _discharge_pattern_walks(
        self, decl: ast.FnDecl, pattern: ast.Pattern,
    ) -> None:
        """Record the composite-walk rows at each node of *pattern*
        (`_discharge_walked_rows`)."""
        for node in obligation_table.pattern_nodes(pattern):
            self._discharge_walked_rows(decl, node)

    def _walked(self, row: obligation_table.Row) -> bool:
        """Whether *row* is a position of a composite walk (#1542's shape):
        the first row of an opaque value's walk, or one it answers.  The
        walk's one check answers such a row, and the solver holds no term
        for the position: it is a component of an opaque value.

        A construction's component the requirement reached by the hand-down
        alone (``Row.handed``) is no such position (#1943): its value is
        written in place, an expression of its own the solver translates,
        so its row is asked of the solver as a head row is (`_head_rows`),
        whichever emitter plants its check."""
        if row.tree is not None:
            return True
        return (row.answered_by is not None and row.answered_by >= 0
                and self._table.by_id(row.answered_by).tree is not None)

    def _discharge_walked_rows(self, decl: ast.FnDecl, node: ast.Node) -> None:
        """Record the composite-walk rows at *node* ``tier3``: an opaque
        value's components are read by the walk code generation plants, and
        the solver sees no term for them (#1542, #1836)."""
        frame = self._fn_frames[-1] if self._fn_frames else None
        if frame is None or frame.rows is None or not isinstance(
                node, (ast.Expr, ast.Pattern, ast.TypeExpr)):
            return
        key = obligation_table.ObligationTable._key(node)
        rows = [r for r in frame.rows if r.kind == "nat_bind" and self._walked(r)
                and obligation_table.ObligationTable._key(r.node) == key]
        if rows:
            self._record_obligation(
                decl.name, "nat_bind", node, "tier3",
                rows=tuple(r.id for r in rows),
                expr_text=rows[0].content_key[2] if not isinstance(
                    node, ast.Expr) else None)

    def _discharge_boundary_components(
        self, decl: ast.FnDecl, value: ast.Expr | None,
        te: ast.TypeExpr | None, *, refinements: bool = False,
    ) -> None:
        """Record ``tier3`` the ``Nat`` components of a value at a boundary
        (#1818's composite coercion, #1836): the return type's component
        rows at *te*, and the rows at *value*'s leaves that a boundary's
        component row answers.  The boundary's check reads the component,
        and no discharge states it: a ``Nat`` component is no refinement
        for the nested discharge to test, so the row is left to its check.

        With *refinements* (a closure's return, whose body is opaque, so no
        nested discharge tests a refined component either), the refined
        components are left to their checks the same way, each kind its own
        record: the return type's, and every one at *value*'s leaves, a
        payload's included, which a row with no check discloses."""
        frame = self._fn_frames[-1] if self._fn_frames else None
        if frame is None or frame.rows is None:
            return
        key = obligation_table.ObligationTable._key
        done = {i for rec in frame.made for i in rec.rows}
        at_te = ({key(n) for n in fold.walk(te)} if te is not None else set())
        leaves = ({key(n) for n in narrowing.value_leaves(value)}
                  if value is not None else set())
        groups: dict[object, list[obligation_table.Row]] = {}
        for r in frame.rows:
            if r.id in done or not r.path or (
                    r.target != NAT and not refinements):
                continue
            k = key(r.node)
            g = (r.kind, k) if refinements else k
            if r.evaluation == obligation_table.RETURN and k in at_te:
                groups.setdefault(g, []).append(r)
            elif k in leaves and ((refinements and r.kind == "refine_bind") or (
                    r.kind == "nat_bind" and r.answered_by is not None
                    and self._table.by_id(r.answered_by).evaluation in (
                        obligation_table.ENTRY, obligation_table.RETURN))):
                groups.setdefault(g, []).append(r)
        for rows in groups.values():
            node = rows[0].node
            assert isinstance(node, (ast.Expr, ast.TypeExpr))  # noqa: S101 — a row's node
            self._record_obligation(
                decl.name, rows[0].kind, node, "tier3",
                rows=tuple(r.id for r in rows),
                expr_text=(rows[0].content_key[2]
                           if isinstance(node, ast.TypeExpr) else None))

    def _discharge_entry_rows(self, decl: ast.FnDecl) -> None:
        """Record each ENTRY row of *decl* ``verified``: a refined
        parameter's check is the callee's assumption, which every call's
        argument row discharges (#1836)."""
        frame = self._fn_frames[-1] if self._fn_frames else None
        if frame is None or frame.rows is None:
            return
        for row in frame.rows:
            if row.evaluation != obligation_table.ENTRY:
                continue
            assert isinstance(row.node, ast.TypeExpr)  # noqa: S101 — the table's rule
            self._record_obligation(
                decl.name, row.kind, row.node, "verified", rows=(row.id,),
                expr_text=row.content_key[2])

    def _call_pre_rows(
        self, precondition: ast.Node, call: ast.Node,
    ) -> list[obligation_table.Row] | None:
        """The ``call_pre`` rows of the function under verification at
        *call* that *precondition*'s record would discharge; ``None`` for a
        function the table lists nothing of."""
        frame = self._fn_frames[-1] if self._fn_frames else None
        if frame is None or frame.rows is None:
            return None
        at = self._evaluated_at
        saved = self._leaf_rows_branch
        try:
            return self._rows_discharged(
                "call_pre", precondition, call,
                at.call if at is not None else None,
                frame.rows, frame.decl, contract=precondition) or []
        finally:
            self._leaf_rows_branch = saved

    def _head_rows(
        self, node: ast.Node, kind: ObligationKind,
    ) -> list[obligation_table.Row]:
        """The rows of *kind* the table lists at the value *node*'s head (no
        component path), in a body evaluation: where a step discharges the
        value it binds.

        A row handed down from an enclosing construction (`Row.handed`) is
        one of them (#1943): its value is written in place, so it is put to
        the solver where it is written, as a head row is.  A `nat_bind` row
        a composite walk answers at run time (:py:meth:`_walked`) is not."""
        frame = self._fn_frames[-1] if self._fn_frames else None
        if frame is None:
            rows = self._table.rows_of(node, kind, path=(), evaluation=None)
        elif frame.rows is None:
            return []
        else:
            key = obligation_table.ObligationTable._key(node)
            rows = [r for r in frame.rows if r.kind == kind and not r.path
                    and obligation_table.ObligationTable._key(r.node) == key]
        return [r for r in rows if r.evaluation not in (
            obligation_table.RETURN, obligation_table.ENTRY)
            and not (kind == "nat_bind" and self._walked(r))]

    def _refined_site(
        self, value: ast.Expr, target: Type | None,
    ) -> Type | None:
        """The refinement a discharge of *value* holds it to, where the
        table lists a ``refine_bind`` row at its head: the position's own
        refined target, else the row's."""
        rows = self._head_rows(value, "refine_bind")
        if not rows:
            return None
        if target is not None and self._is_refined_type(target):
            return target
        # The requirement reached the value by the table's hand-down alone (a
        # container's insert, a join below a refined position): the position
        # holds no refined target of its own.  A position that does (the
        # return's container descent) discharges it; else the row is left
        # to its check once the walk is done (`_discharge_unbound_values`).
        if not self._fn_frames:
            return rows[0].target
        return None

    def _binder_rows(
        self, binder: ast.Node, kind: ObligationKind, *, any_path: bool = False,
    ) -> list[obligation_table.Row]:
        """The rows of *kind* the table lists at a binder's head (a
        pattern, a destructure's component type) in the function under
        verification: a binder is discharged only where it has one."""
        frame = self._fn_frames[-1] if self._fn_frames else None
        if frame is None:
            return [r for r in self._table.rows_of(
                binder, kind, path=None, evaluation=None)
                if any_path or not r.path]
        if frame.rows is None:
            return []
        key = obligation_table.ObligationTable._key(binder)
        return [r for r in frame.rows if r.kind == kind
                and (any_path or not r.path)
                and obligation_table.ObligationTable._key(r.node) == key]

    def _binder_target(
        self, binder: ast.Node, written: Type | None,
    ) -> Type | None:
        """The refinement a binder with a ``refine_bind`` row holds its
        component to: its written type, else the row's."""
        rows = self._binder_rows(binder, "refine_bind")
        if not rows:
            return None
        if written is not None and self._is_refined_type(written):
            return written
        return rows[0].target

    def _rows_discharged(
        self, kind: ObligationKind, node: ast.Node, span_node: ast.Node | None,
        call: ast.FnCall | ast.ModuleCall | None,
        rows: list[obligation_table.Row], decl: ast.FnDecl,
        *, contract: ast.Node | None = None,
    ) -> list[obligation_table.Row] | None:
        """The rows *rec* discharges, by the node it was recorded at: the
        rows of its kind at that node (or at the node it is located at), in
        the evaluation it was made in (a measure's copy at its tail call),
        a call precondition's the row its contract answers; else the rows
        whose binder takes apart that node (a destructure's or a pattern's
        component), or the value leaves of the body it narrows (a return).
        ``None`` for a record at a node no row of *rows* stands at or
        takes apart: a record at a site that is no obligation."""
        self._leaf_rows_branch = False
        keys = {obligation_table.ObligationTable._key(n)
                for n in (node, span_node) if n is not None}
        mine = [r for r in rows if r.kind == kind
                and not (kind == "nat_bind" and self._walked(r))]
        hit = [r for r in mine
               if obligation_table.ObligationTable._key(r.node) in keys]
        if hit:
            if call is not None:
                copy = [r for r in hit if r.evaluation
                        and r.evaluation[0] == "measure_call"
                        and r.evaluation[1] == call.node_id]
                hit = copy or hit
            else:
                hit = [r for r in hit if not (
                    r.evaluation and r.evaluation[0] == "measure_call")] or hit
            if kind == "call_pre":
                own = [r for r in hit if r.answered_by is not None
                       and r.answered_by >= 0 and contract is not None
                       and obligation_table.ObligationTable._key(
                           self._table.by_id(r.answered_by).node)
                       == obligation_table.ObligationTable._key(contract)]
                hit = own or hit
            return hit
        component = [r for r in mine if r.source is not None
                     and _source_component(r.source) is node]
        if component:
            return component
        # A handler clause's binder, recorded at the clause's body (no
        # operation site pins the payload): the binder's rows.
        if decl.body is not None:
            binders_of = {
                obligation_table.ObligationTable._key(c.params[0])
                for h in fold.walk(decl.body) if isinstance(h, ast.HandleExpr)
                for c in h.clauses if c.params and c.body is node}
            clause = [r for r in mine if obligation_table.ObligationTable._key(
                r.node) in binders_of]
            if clause:
                return clause
        # A binder's narrowing recorded at the value its pattern takes
        # apart (a sub-pattern of a `match` over a slot): the binder rows
        # of that value.
        taken = [r for r in mine if r.source is not None
                 and obligation_table.ObligationTable._key(r.source.value)
                 in keys]
        if taken:
            return taken
        if kind in ("nat_bind", "refine_bind"):
            leaves = {obligation_table.ObligationTable._key(n)
                      for n in fold.walk(node)}
            if node is decl.body:
                # The body's value held to the return type: its component
                # rows stand at the return type, where code generation
                # checks them.
                leaves |= {obligation_table.ObligationTable._key(n)
                           for n in fold.walk(decl.return_type)}
            ret = [r for r in mine if r.evaluation == obligation_table.RETURN
                   and obligation_table.ObligationTable._key(r.node) in leaves]
            if isinstance(node, ast.Expr):
                # A component of a value narrowed at a boundary (the return,
                # a call's argument) is a row at each of the value's leaves,
                # by its path (a payload the target refines and the value's
                # type does not): the value's record is those rows'.
                tails = {obligation_table.ObligationTable._key(n)
                         for n in narrowing.value_leaves(node)}
                ret += [r for r in mine if r.path and r not in ret
                        and r.evaluation != obligation_table.RETURN
                        and obligation_table.ObligationTable._key(r.node) in tails]
                # A value produced inside a `handle` is held to the
                # requirement by the hand-down's rows, at the leaves and the
                # components of the constructions below them, where the
                # construction descent records nothing of its own (it does
                # not enter a handle, `_all_leaves_construct`): the value's
                # record is theirs.
                inner = {obligation_table.ObligationTable._key(n)
                         for n in _handle_value_skeleton(node)}
                ret += [r for r in mine if r not in ret
                        and obligation_table.ObligationTable._key(r.node) in inner]
            if ret:
                self._leaf_rows_branch = True
                return ret
        return None

    def _guarded_by_row(
        self, record: ProofObligation, rows: list[obligation_table.Row],
    ) -> ProofObligation:
        """*record* with the status its rows' guard gives an undecided
        site: ``tier3`` where a check guards it, disclosed where none can."""
        if record.error_code in _PREMISE_CODES:
            return record
        guarded = any(self._row_checked(r) for r in rows)
        if record.status in ("tier3", "timeout", "tier3_unguarded") and not guarded:
            self._disclose_row(record, rows[0])
            return replace(record, status="tier3_unguarded",
                           error_code=_DISCLOSURE_CODES.get(record.kind, "E543"))
        if record.status == "tier3_unguarded" and guarded:
            self._retract_disclosure(record)
            return replace(record, status="tier3", error_code="")
        return record

    def _row_checked(self, row: obligation_table.Row) -> bool:
        """Whether a check answers *row*: its own, or the check of the row
        that answers it (a value's component at a boundary is checked by
        the boundary's entry or return row)."""
        if row.guard.check:
            return True
        if row.answered_by is not None:
            return self._table.by_id(row.answered_by).guard.check
        return False

    def _disclose_row(
        self, record: ProofObligation, row: obligation_table.Row,
    ) -> None:
        """The warning of a row that is neither proved nor guardable: its
        reason, the table's, is the rationale (#1602, #1782)."""
        self._retract_disclosure(record, runtime_claims=True)
        code = _DISCLOSURE_CODES.get(record.kind, "E543")
        file = record.file or self._current_file  # pragma: no mutate — a disclosed record's file is the file being verified (a spy: 311 of 311)
        what = _DISCLOSED_WHAT.get(record.kind, f"The '{record.kind}' obligation")  # pragma: no mutate — every disclosed kind is in the table (a spy: 311 of 311)
        self.errors.append(Diagnostic(
            description=(
                f"{what} in '{record.fn_name}' could not be verified "
                f"statically, and no runtime check can be emitted for it: "
                f"{row.guard.reason}. It is counted in neither tier."),
            **locate(file, self._current_source, record.line,
                     record.column),
            rationale=(
                (f"It was not discharged statically: {static}.  "
                 if (static := self._static_reason(record)) else "")
                + f"No runtime check guards this site because {row.guard.reason}, "
                "so a value that violates it is not caught at run time; the "
                "verifier discloses it rather than claim a runtime check."),
            fix=(
                "Restate the obligation so the solver can prove it, or move "
                "the fact to a site a runtime check guards."),
            spec_ref='Chapter 6, Section 6.8.1 "Obligation Vocabulary"',
            severity="warning",
            error_code=code,
        ))

    def _retract_disclosure(
        self, record: ProofObligation, *, runtime_claims: bool = False,
    ) -> None:
        """Remove the warnings the verification made at *record*'s site
        that the row's guard contradicts: a disclosure where a check guards
        the row, or (with *runtime_claims*) a "checked at run time" warning
        where none can."""
        codes = _RUNTIME_CLAIM_CODES if runtime_claims else _DISCLOSURE_WARNINGS
        self.errors = [
            d for d in self.errors
            if not (d.severity == "warning" and d.error_code in codes
                    and d.location.line == record.line
                    and d.location.column == record.column)
        ]

    @staticmethod
    def _meet_status(statuses: list[ObligationStatus]) -> ObligationStatus:
        """Worst-case status across instantiations, collapsed to the
        mirror-friendly vocabulary (timeout folds into tier3)."""
        s = set(statuses)
        if "violated" in s:
            return "violated"
        if "tier3_unguarded" in s:
            return "tier3_unguarded"
        if "tier3" in s or "timeout" in s:
            return "tier3"
        return "verified"

    def _verify_fn(
        self,
        decl: ast.FnDecl,
        parent_where_group: ast.FnDecl | None = None,
        enclosing: tuple[ast.FnDecl, ...] = (),
    ) -> None:
        """Verify *decl*, then discharge its rows from the records the
        verification made (:meth:`_settle_rows`)."""
        start = len(self.obligations)
        outer, self._premise_code = self._premise_code, None
        frame = _FnFrame(decl, self._table.rows_of_function(decl))
        try:
            self._fn_frames.append(frame)
            try:
                with self._asking_of(decl.name, decl):
                    self._verify_fn_contracts(
                        decl, parent_where_group, enclosing)
                # Its last step verified the `where` helpers, each under
                # the helper's own scope.  What follows records this
                # function's rows, so the scope is this function's again.
                self._bind_fn_scope(decl, enclosing)
                self._sweep_below_head(frame)
                self._leave_hand_down_rows(frame)
            finally:
                self._fn_frames.pop()
            self._settle_rows(decl, start, frame.made, premise=self._premise_code)
        finally:
            self._premise_code = outer

    def _verify_fn_contracts(
        self,
        decl: ast.FnDecl,
        parent_where_group: ast.FnDecl | None = None,
        enclosing: tuple[ast.FnDecl, ...] = (),
    ) -> None:
        """Verify all contracts on a single function.

        *enclosing* is the chain of ancestor functions whose ``where`` blocks
        are lexically in scope for *decl*'s body, outermost first — threaded so a
        bare helper call resolves to the nearest same-named helper (#991) rather
        than through the flat, last-wins registry.
        """
        # PER-FUNCTION SCOPE STATE, SET WHERE THE FUNCTION IS ENTERED.  Every
        # exit from this method below is a function whose body may still be
        # translated — the generic branch's `_check_generic_refined_return`
        # translates one and installs the disclosure hook — and the hook asks
        # `_local_fn_names_in_scope()`, which reads these.  Assigned partway
        # down the non-generic path, they were the PREVIOUS function's on that
        # route: a generic could have a local call suppressed, or an import
        # applied to a local call of the same name, by another function's
        # helpers (CodeRabbit, PR #1418).  `_tainted_sites` goes with them for
        # the reason its own comment gives — a citation belongs to the
        # function whose facts were withheld.
        self._set_fn_scope(decl, enclosing)
        if decl.forall_vars:
            # #1014: a nested generic helper's instances are keyed by its
            # parent-qualified name (``a$where$g``), which in the linked
            # program this walk carries is its own name (#1694), as it is in
            # the discovery copy: the same program.
            inst_key = decl.name
            instances = tuple(sorted(
                args for args in self._instances.get(inst_key, set())
                if self._typed_instance(inst_key, args) is not None))
            if instances:
                # #732: this generic IS instantiated — verify each concrete
                # clone through the normal path and aggregate per source
                # obligation (meet across instantiations).  Strictly stronger
                # than the Tier-3 fallback below, and it subsumes the #746
                # concrete-refined-return fast path for instantiated generics.
                # The `enclosing` chain rides along (PR #1013 review): a
                # generic where-helper's clone must resolve a bare call to an
                # ancestor's helper lexically, not through the flat last-wins
                # registry (where a same-named decoy helper under any other
                # function could capture it — a wrong-body verification).
                # #1208 round 2: `inst_key` is also the key the ORIGIN
                # registry answers to, so it is handed over as well — the
                # clone keeps its bare name, but its naming env comes from the
                # module that declared the chain, matching the recount.
                self._verify_generic_instances(
                    decl, instances, enclosing, origin_key=inst_key,
                )
                return
            # Never instantiated in this program: the body's type variables
            # can't be represented in Z3, so non-trivial contracts fall to
            # Tier 3 (E520); only a concrete refined return is still discharged
            # statically (#746).  The clauses are taken in the order written,
            # and the measure is the accessor's (#2156).
            for contract in decl.contracts:
                kind = self._contract_kind(contract)
                if kind == "decreases" and contract is not decl.decreases:
                    continue
                if not self._is_trivial(contract):
                    self._record_obligation(
                        decl.name, kind, contract, "tier3", error_code="E520",
                    )
                    self._warning(
                        contract,
                        f"Cannot statically verify contract in generic function "
                        f"'{decl.name}': it has no concrete instantiation in "
                        f"this program, so there are no concrete types to check "
                        f"it against. Each instantiation is verified "
                        f"per-monomorphization (#732); an uninstantiated "
                        f"generic's contract is enforced by the runtime guard "
                        f"on any future monomorphization.",
                        rationale="An uninstantiated generic has no concrete "
                                  "types to monomorphize and verify, and type "
                                  "variables cannot be represented directly in "
                                  "the SMT solver.",
                        spec_ref='Chapter 6, Section 6.8 "Summary of Verification Tiers"',
                        error_code="E520",
                        tier=3,
                    )
                else:
                    self._record_obligation(
                        decl.name, kind, contract, "verified",
                    )
            # #746/#555: a *concrete* refined return on a generic function is
            # T-independent, so it can be discharged statically even though the
            # generic body otherwise skips SMT — catching e.g.
            # `forall<T> fn bad(@T -> @PosInt) { 0 }`.  The runtime guard covers
            # it on the monomorphised instance regardless.
            generic_ret = self._written_type(decl.return_type)
            if (decl.body is not None
                    and self._is_refined_type(generic_ret)
                    and not contains_typevar(generic_ret)):
                self._check_generic_refined_return(
                    decl, generic_ret, enclosing)
            return

        # #991: resolve bare calls in this body through the lexically-scoped
        # where-helper lookup, so a same-named helper in a sibling subtree can't
        # be assumed at this call site (the diamond false-E500).
        fn_lookup = self._scoped_fn_lookup(decl, enclosing)
        # #1399: the same lexical chain as a set of names, for the manifest
        # consult (`_local_fn_names_in_scope`).  Set here so the two answers
        # are built from one `(decl, enclosing)` and cannot disagree about
        # which helpers are visible.
        # Cleared with it: a citation belongs to the function whose facts were
        # withheld, and one left standing would name another function's callee.
        self._tainted_sites = []
        self._tainted_reasons = set()
        # #1208: THIS function's naming scope — its declaring module's env
        # narrowed by the `forall` variables in scope over it.  Both the slot
        # names declared below and the SMT context that resolves references to
        # them are built from it, so the two sides cannot end up scoped
        # differently.
        fn_env = self._fn_naming_scope(self._current_alias_env, decl, enclosing)
        smt = self._fresh_smt(CalleeScope(fn_env, fn_lookup))
        smt.open_entry()

        # 1. Declare Z3 constants for parameters; what their types state is
        # folded into `assumptions` below.
        param_types = [self._written_type(p) for p in decl.params]
        slot_env, entry_params, refined_param_assumptions = (
            self._declare_parameters(smt, decl, param_types, fn_env))
        # #1928: what a call's guard may omit, being held already: these
        # premises are asserted into the base context below (step 4), and
        # every proof this function makes rests on them.
        smt.standing_premises = tuple(
            f for f in refined_param_assumptions if z3.is_expr(f))
        smt.standing_parameters = tuple(
            (var, ty) for (_n, var), ty in zip(
                entry_params, param_types,
                strict=True,  # pragma: no mutate — equivalent: entry_params gets one entry per param_types element (`_declare_parameters` zips them strictly), so strictness changes nothing; measured (full digest SAME)
            )
            if z3.is_expr(var)
            and  # pragma: no mutate — equivalent: every entry var is a declared z3 constant (`_declare_value`) and no written type is None (`_written_type` raises), so both operands are always true; measured (full digest SAME)
            ty is not None)
        # #1763: the scope a `requires` clause is read in, so a fix can
        # offer a clause only where it means at entry what it means at
        # the site it is computed from.  Held on the context, which a reset
        # clears, so it ends with this function (#1858).
        smt.entry_scope = (slot_env, tuple(entry_params))
        # 1b. #1836: a refined parameter's entry rows (its own and its
        # closures'), each discharged here as the callee's assumption: the
        # predicate holds in the body, and each caller's argument row is the
        # obligation that establishes it, as for a `requires`.
        self._discharge_entry_rows(decl)

        # 2. Declare result variable
        ret_type = self._written_type(decl.return_type)
        if self._is_nat_type(ret_type):
            result_var = smt.declare_nat("@result")
        elif self._is_bool_type(ret_type):
            result_var = smt.declare_bool("@result")
        elif self._is_string_type(ret_type):
            result_var = smt.declare_string("@result")
        elif self._is_float64_type(ret_type):
            result_var = smt.declare_float64("@result")
        elif self._is_array_type(ret_type):
            array_var = self._declare_array_var(smt, "@result", ret_type)
            result_var = (array_var if array_var is not None
                          else smt.declare_int("@result"))
        elif self._is_adt_type(ret_type):
            adt_var = smt.declare_adt("@result", ret_type)
            result_var = adt_var if adt_var is not None else smt.declare_int("@result")
        else:
            result_var = smt.declare_int("@result")
        smt.set_result_var(result_var)

        # #1451: the index this function's own obligations start at, so the
        # premise-consistency check below can demote exactly them.  A slice
        # rather than a `fn_name` filter: a `where` helper shares no name with
        # its parent but IS verified by a nested call at step 9, which happens
        # after the slice is closed, and a generic's clones reuse one name.
        obl_start = len(self.obligations)

        # 3. Collect precondition assumptions
        # Seed with the refined-param predicates (#746) so they are both
        # asserted into the solver (step 4) and available to every binding-site
        # and return-position discharge below.
        assumptions: list[object] = list(refined_param_assumptions)
        # CR review (#803): the requires-division walk below is the first
        # obligation walk, so reset the opaque-shadow set here (the body walk
        # resets it again at its own start).
        self._opaque_shadows = []
        for contract in decl.contracts:
            if isinstance(contract, ast.Requires):
                if self._is_trivial(contract):
                    self._record_obligation(
                        decl.name, "requires", contract, "verified",
                    )
                    continue
                # CR review (#803, outside-diff): walk for nested primitive-op
                # obligations FIRST — a division / index nested inside an
                # UNTRANSLATABLE predicate (`requires(map_contains(m, 10 /
                # @Int.0))`) must still be obligated, mirroring the body walk,
                # which descends regardless of translatability.  A requires
                # predicate can rely only on the PREFIX of earlier requires (the
                # runtime precondition guard evaluates them left-to-right, so a
                # later requires is not yet established when an earlier one is
                # checked — `requires(10 / @Int.0 > 0)` before `requires(@Int.0
                # != 0)` must NOT discharge the division).  `assumptions` here is
                # exactly that prefix (refined params + requires[0..i-1]); the
                # requires are not yet asserted into the solver (step 4 below).
                # #1480: the prefix is a PREMISE of everything this clause
                # evaluates, a call's precondition included — the compiled
                # check evaluates this clause only once every earlier one has
                # passed.  The walks below take it as their assumptions; the
                # SMT layer checks a call's precondition as it translates the
                # call, against its path conditions, so the prefix is pushed
                # there for the clause's duration.  Without it,
                # `requires(@Int.0 >= 1) requires(need_pos(@Int.0) > 0)` was
                # an E501 on a program whose second clause is only ever
                # evaluated on a positive argument.
                pc_depth = len(smt._path_conditions)
                smt._path_conditions.extend(assumptions)
                try:
                    self._discharge_operation_rows(
                        decl, contract.expr, smt, slot_env, assumptions,
                    )
                    # #1480: and the binding-site narrowings the compiled
                    # check guards — a call inside the predicate whose `@Nat`
                    # formal receives an `@Int` traps in the precondition
                    # check exactly as it would in the body.
                    self._walk_handled_effects = []
                    with self._placeholders_tracked():
                        self._discharge_binding_rows(
                            decl, contract.expr, smt, slot_env, assumptions,
                        )
                    z3_pre = smt.translate_expr(contract.expr, slot_env)
                finally:
                    del smt._path_conditions[pc_depth:]
                if z3_pre is not None:
                    # The clause holds in the body whatever the solver can
                    # read of it, since the prologue checks the whole clause
                    # before the body runs.
                    assumptions.append(z3_pre)
                    smt.note_required(z3_pre)
                if (z3_pre is None
                        or smt._mentions_stand_in(z3_pre, Weak.UNREAD)):
                    # No term, or a term holding a stand-in for a construct
                    # outside the fragment (#1696): the clause is one the
                    # solver cannot read whole, checked at run time.  A pure
                    # call's result is read, as its arguments decide it.
                    self._record_obligation(
                        decl.name, "requires", contract, "tier3",
                        error_code="E521",
                    )
                    self._warning(
                        contract,
                        f"Precondition in '{decl.name}' uses constructs "
                        f"outside the decidable fragment, or reads a value "
                        f"whose type does. "
                        f"Contract will be checked at runtime.",
                        rationale="The contract expression, or a predicate of "
                                  "a refined type it reads, contains constructs "
                                  "that cannot be translated to SMT (e.g., "
                                  "pattern matching, effect operations, "
                                  "quantifiers).",
                        spec_ref='Chapter 6, Section 6.8 "Summary of Verification Tiers"',
                        error_code="E521",
                        tier=3,
                    )
                    continue
                self._record_obligation(
                    decl.name, "requires", contract, "verified",
                )

        # 4. Assert caller assumptions into solver so _translate_call
        #    can see them during body translation.
        for a in assumptions:
            smt.assume_everywhere(a)

        # 4b. #1451: SNAPSHOT the author's premises.  The solver now holds
        #     exactly what the author wrote — the parameters' type constraints
        #     (`declare_nat`'s implicit `>= 0`, an ADT's datatype sort), each
        #     refined parameter's predicate, and every translatable `requires`
        #     — and nothing the verifier derived, since the body is translated
        #     at step 5.  Taken here because after the body runs the two are
        #     no longer separable; only a LIST COPY, no query, because the
        #     attribution is needed at most once and only when the full set
        #     has already failed (#1457 review, F2).
        contract_premises: list[object] = list(smt.solver.assertions())

        # 4c. #1480: the `decreases` measure at ENTRY.  The compiled function
        #     checks its refined parameters, then every `requires`, then
        #     evaluates the measure (`pre_instrs` in codegen/functions.py) —
        #     so each operation the measure performs is obligated here, under
        #     exactly the premises the solver now holds and before the body is
        #     translated, whose facts do not exist yet when the measure runs.
        #     The requires translations above are drained first, so a
        #     call-site precondition they raised is not attributed to the
        #     measure.
        self._record_call_obligations(decl, smt)
        self._opaque_shadows = []
        if decl.decreases is not None:
            self._walk_evaluated(
                decl, self._measure_components_at_entry(decl, decl.decreases),
                smt, slot_env, assumptions, EvaluatedAt("measure"),
            )

        # 5. Translate function body.  Its call checks refuse on a value the
        #    verifier cannot state only where the precondition is false for
        #    every value it could take (#1696), as every other position's do.
        #    #1925: each fact learned in the body is stamped with its point
        #    in evaluation order and the last point it holds at (#2074), and
        #    each row's query reads only the facts learned before its own
        #    point that still hold there (`SmtContext.at_row`).  Every
        #    fact learned so far (the parameters', the `requires`') holds at
        #    every point of the body.
        if decl.body is not None:
            smt.set_point_order(evaluation_order(decl.body))
        body_expr = smt.translate_expr(decl.body, slot_env)
        body_known = decl.body is not None and smt.last_is_known(decl.body)

        # 5.05. #1407: does this function HAND ON a disclosed value?  A
        #       forwarding wrapper makes no claim that needs the disclosed
        #       fact, so it contributes no obligation and
        #       `disclosed_fn_names` — which reads the obligation stream —
        #       cannot see it, while its caller reads facts off the very
        #       declared type the original callee failed to establish.  The
        #       body term already carries the taint (the `let`, the branch
        #       join, the projection are all in it), so the question is just
        #       whether the value leaving here is a disclosed one.  Recorded,
        #       not acted on: `DisclosureFixpoint.next_pass` unions it and the
        #       `_rerun_until_disclosure_settles` fixpoint does the rest, one
        #       hop per pass, so a chain of wrappers of any depth terminates
        #       for the reason the fixpoint already terminates.
        if smt.term_is_disclosed(body_expr):
            self._result_disclosed_fns[
                self._result_disclosed_key(decl.name, is_helper=bool(enclosing))
            ] = smt.disclosed_term_sites(body_expr)

        # 5.5. Check primitive-operation safety obligations (spec §6.4.3):
        #      @Nat - @Nat underflow (#520), and division/modulo by zero
        #      plus array index bounds (#680).  Walks the body emitting an
        #      obligation at each operand-trapping site, dischargeable from
        #      preconditions and path conditions.
        #      The walker re-translates let RHSes, conditions, and
        #      subtraction operands; the SMT layer's identity dedup
        #      keeps one call violation per site across those repeat
        #      visits — and lets the walker be the sole recorder for
        #      sites the body pass never translates (#727).
        if decl.body is not None:
            # Reset the per-function list of opaque shadow vars — fresh consts
            # pushed to invalidate a stale outer slot when an untranslatable
            # let/destructure shadows it (#680 review).  An obligation whose
            # operand IS such a shadow falls to Tier-3: the shadowed value is
            # unknown, so it can be neither proven safe nor a real
            # counterexample (a stale outer's facts must NOT discharge it).
            self._opaque_shadows = []
            self._discharge_operation_rows(
                decl, decl.body, smt, slot_env, assumptions,
            )

        # 5.7. Check @Nat binding-site narrowing obligations (#552, #747).
        #      Generalises #520 from @Nat-@Nat subtraction to every
        #      site where an @Int value narrows into a @Nat slot: let
        #      bindings, call arguments, effect-operation arguments,
        #      constructor fields, top-level match binds, and literal-
        #      tuple destructures (#552); plus the projection and
        #      instantiation sites — ADT sub-pattern binds, non-literal
        #      tuple destructures, and generic-instantiated constructor /
        #      effect-op / function formals and imported constructors —
        #      which #747 resolves by threading the checker's semantic-type
        #      side-tables in, so the scrutinee/instantiated type is known
        #      here.  Emits `value >= 0` at each, discharged from
        #      preconditions and path conditions exactly like #520.
        # 7d's leaves (below): a `@Nat` return's value leaves the table lists
        # a row at are each discharged in this walk, at the leaf, under the
        # branch conditions and the bindings the walk holds there.
        nat_return_leaves = self._nat_return_leaf_keys(decl, ret_type)
        if decl.body is not None:
            self._walk_handled_effects = []
            self._discharge_binding_rows(
                decl, decl.body, smt, slot_env, assumptions,
                return_leaves=nat_return_leaves or frozenset(),
            )

        # 5.75. #804: a top-level (unconditional) assert/assume holds whenever
        #       the body returns, so its predicate discharges the postcondition
        #       and a refined return (both evaluated after the body).  Push those
        #       facts as path conditions spanning steps 5.8–7b — check_valid
        #       folds _path_conditions into each obligation.  (The body walks
        #       above already saw them positionally via the per-block threading;
        #       this carries the top-level ones forward to the post-body checks.)
        tlf_depth = len(smt._path_conditions)
        assumed_premises: list[object] = []
        if decl.body is not None:
            # #1457 review F1: the `assume` half of those facts is a PREMISE —
            # taken on trust, folded into every `check_valid` query, and
            # dropped again below before #1451's check could ever see it.  It
            # is partitioned out of the SAME walk rather than re-derived by a
            # second one: translating a predicate mints call constants, so a
            # second walk answers about different terms than the obligations
            # were discharged under (#1457 review, High 1).
            for fact in self._collect_top_level_assert_facts(
                decl.body, smt, slot_env, assume_sink=assumed_premises,
            ):
                smt._path_conditions.append(fact)

        # 5.8. #801: divisions / moduli / array indexes inside an ENSURES
        #      predicate trap at runtime too, wherever the compiled check
        #      evaluates them (a right operand of `&&`, `||` or `==>` only
        #      where the left one does not decide the result, #1501), so they
        #      carry the same primitive-op safety obligations as the body
        #      (#680).  An ensures runs after the body, where every requires
        #      holds, so it uses the full assumption set
        #      and binds `@result` to the body result.  (Requires predicates are
        #      walked earlier, in the precondition-collection loop, with prefix
        #      semantics — CR #803.)  Reset opaque shadows: an ensures predicate
        #      introduces no let/destructure binders, so the body walk's shadows
        #      must not carry into it.
        self._opaque_shadows = []
        for contract in decl.contracts:
            if not isinstance(contract, ast.Ensures):
                continue
            if body_expr is not None:
                smt.set_result_var(body_expr, known=body_known)
            else:
                smt.set_result_var(None)
            self._discharge_operation_rows(
                decl, contract.expr, smt, slot_env, assumptions,
            )
            # #1480: the narrowings the compiled postcondition guards, under
            # the same premises (#801 extended only the primitive-op walk).
            self._walk_handled_effects = []
            with self._placeholders_tracked():
                self._discharge_binding_rows(
                    decl, contract.expr, smt, slot_env, assumptions,
                )
        smt.set_result_var(None)

        # 6. Report the call sites of the body (and of the ensures walk just
        #    above) whose precondition was violated, or could not be checked
        #    statically (#882) — `_record_call_obligations` is the one drain,
        #    run again after every later position that translates a call:
        #    the ensures and refined return (step 7f), and the measure at each
        #    evaluation point (steps 4c and 8).  Before #1480 the violation
        #    half ran here only, so a violated precondition in an `ensures`
        #    or a measure was checked, found violated, and dropped.
        self._record_call_obligations(decl, smt)

        # 7. Verify ensures clauses
        for contract in decl.contracts:
            if isinstance(contract, ast.Ensures):
                if self._is_trivial(contract):
                    self._record_obligation(
                        decl.name, "ensures", contract, "verified",
                    )
                    continue

                if body_expr is None:
                    self._record_obligation(
                        decl.name, "ensures", contract, "tier3",
                        error_code="E522",
                    )
                    self._warning(
                        contract,
                        f"Cannot statically verify postcondition in "
                        f"'{decl.name}'. Function body uses constructs "
                        f"outside the decidable fragment. "
                        f"Contract will be checked at runtime.",
                        rationale="The function body contains constructs that "
                                  "cannot be translated to SMT (e.g., "
                                  "effect operations, lambdas, "
                                  "generic calls).",
                        spec_ref='Chapter 6, Section 6.8 "Summary of Verification Tiers"',
                        error_code="E522",
                        tier=3,
                    )
                    continue

                # Translate the postcondition with @T.result → body result
                smt.set_result_var(body_expr, known=body_known)
                z3_post = smt.translate_expr(contract.expr, slot_env)

                if z3_post is None:
                    self._record_obligation(
                        decl.name, "ensures", contract, "tier3",
                        error_code="E523",
                    )
                    self._warning(
                        contract,
                        f"Postcondition in '{decl.name}' uses constructs "
                        f"outside the decidable fragment. "
                        f"Contract will be checked at runtime.",
                        rationale="The postcondition expression contains "
                                  "constructs that cannot be translated to SMT.",
                        spec_ref='Chapter 6, Section 6.8 "Summary of Verification Tiers"',
                        error_code="E523",
                        tier=3,
                    )
                    continue

                # Check: assumptions ==> postcondition
                with self._about("ensures", contract):
                    smt_result = smt.check_valid(z3_post, assumptions)

                if smt_result.status == "verified":
                    self._record_obligation(
                        decl.name, "ensures", contract, "verified",
                    )
                elif smt_result.status == "opaque":
                    # #1199: the postcondition's goal mentions an opaque
                    # stand-in for an effect-op value (check_valid's
                    # per-goal gate).  A countermodel over that
                    # unconstrained constant says nothing about the value
                    # the effect actually produces, so claiming a definite
                    # violation would be a false E500 — the honest verdict
                    # is the same Tier-3 demotion an untranslatable body
                    # always got.  (A proof that SUCCEEDS despite the
                    # opacity is kept: it holds for every value the
                    # constant could take.)
                    self._record_obligation(
                        decl.name, "ensures", contract, "tier3",
                        error_code="E522",
                    )
                    self._warning(
                        contract,
                        f"Cannot statically verify postcondition in "
                        f"'{decl.name}'. It depends on a value the verifier "
                        f"cannot translate, which it models as a stand-in, or "
                        f"on what a type states that no proof is told. "
                        f"Contract will be checked at runtime.",
                        rationale="An expression outside the decidable "
                                  "fragment (an effect operation's result, "
                                  "a closure applied, a generic call) is "
                                  "modelled as a stand-in that carries only "
                                  "its type's facts, so a postcondition that "
                                  "depends on it can be neither proven "
                                  "nor refuted statically.  Nor can one that "
                                  "only a value outside its type breaks, where "
                                  "no proof is told what the type states: a "
                                  "Byte's range of 0 to 255, or a refinement "
                                  "over a Byte or a function type.",
                        spec_ref='Chapter 6, Section 6.8 "Summary of Verification Tiers"',
                        error_code="E522",
                        tier=3,
                    )
                elif smt_result.status == "violated":
                    self._record_obligation(
                        decl.name, "ensures", contract, "violated",
                        counterexample=smt_result.counterexample,
                    )
                    self._report_violation(
                        decl, contract, smt_result.counterexample
                    )
                elif smt_result.status == "disclosed":
                    # #1363: the postcondition is provable, but only by
                    # leaning on a declared-type fact this run disclosed as
                    # neither proved nor guarded.  Reporting it `verified`
                    # claims a proof the run does not have; reporting it a
                    # TIMEOUT would name an event that did not happen and
                    # send the reader to raise a budget that was never hit.
                    # Tier 3 is the truth: the contract is checked at run
                    # time, where the fact either holds or the guard fires.
                    self._record_obligation(
                        decl.name, "ensures", contract, "tier3",
                        error_code="E534",
                    )
                    self._report_disclosed_demotion(
                        contract, f"Postcondition in '{decl.name}'",
                    )
                elif smt_result.status == "ended":
                    self._record_ended(
                        decl, "ensures", contract,
                        f"Postcondition in '{decl.name}'")
                else:  # pragma: no cover
                    # unknown / timeout
                    self._record_obligation(
                        decl.name, "ensures", contract, "timeout",
                        error_code="E524",
                    )
                    self._warning(
                        contract,
                        f"Could not verify postcondition in '{decl.name}' "
                        f"within timeout. Contract will be checked at runtime.",
                        rationale="The SMT solver returned 'unknown', which "
                                  "may indicate the formula is too complex or "
                                  "the timeout was reached.",
                        spec_ref='Chapter 6, Section 6.8 "Summary of Verification Tiers"',
                        error_code="E524",
                        tier=3,
                    )

        # 7b. Verify a refined return type's predicate (#746).
        #     A declared return refinement `{ @Base | P }` is an obligation on
        #     the body's result — structurally an ensures clause drawn from the
        #     type.  The predicate is substituted with the *body* result term
        #     (its self-contained `@<base>.0` binder, NOT `@result`), so this is
        #     independent of the ensures `set_result_var` machinery (R5: a wrong
        #     binder would leave the predicate unconstrained and silently
        #     verify — covered by an explicit violating-return test).  Bare
        #     @Nat returns stay on their own (unobligated) path — #758 — so
        #     only true RefinedTypes are discharged here; a refinement *over*
        #     @Nat is a RefinedType and IS checked (`>= 0 && P`).
        if (decl.body is not None and self._is_refined_type(ret_type)
                and self._rows_taking(decl.body, "refine_bind")):
            ret_node: ast.Expr = decl.body
            goal = (
                self._translate_refined_predicate(
                    smt, ret_type, body_expr, known=body_known)
                if body_expr is not None else None
            )
            if goal is None:
                # No goal to check: the body did not translate, the base is
                # one the verifier does not model, or the predicate is outside
                # the fragment — Tier 3 checked by the codegen return guard
                # (guarded), never a silent pass (R7).  Which of the three it
                # was decides what the reader should go and change, so the
                # disclosure says (#1251).
                self._record_refined_bind_tier3(
                    decl, ret_node, "return type",

                    reason=self._refined_bail_reason(ret_type, body_expr))
            else:
                with self._about("refine_bind", ret_node):
                    ret_result = smt.check_valid(goal, list(assumptions))
                    if ret_result.status == "verified":
                        self._record_obligation(
                            decl.name, "refine_bind", ret_node, "verified")
                    elif ret_result.status == "violated":
                        self._record_obligation(
                            decl.name, "refine_bind", ret_node, "violated",
                            error_code="E505",
                            counterexample=ret_result.counterexample,
                        )
                        self._report_refined_binding(
                            decl, ret_node, ret_type, "return type",
                            ret_result.counterexample,
                            refuted=ret_result.refuted,
                            clause=self._refined_clause(
                                smt, ret_type, ret_node, goal, assumptions,
                                ret_result.counterexample, slot_env),
                        )
                    else:
                        # No verdict: the solver declined to decide, or — #1199 —
                        # the only countermodel ran over an opaque effect-op
                        # stand-in, which refutes nothing the effect actually
                        # produces.  Both demote to the guarded Tier-3 leg rather
                        # than claiming a definite E505; which one it was decides
                        # what the disclosure says (#1251).
                        self._record_refined_bind_tier3(
                            decl, ret_node, "return type",

                            reason=self._undecided_reason(
                                ret_result.status))

        # 7d. #758: a bare @Int body narrowing into a @Nat return can be
        #     negative — `to_nat(@Int -> @Nat) { @Int.0 }` verified clean yet
        #     `to_nat(0 - 5)` returned -5 through the @Nat slot with no
        #     obligation and no trap.  Obligate `result >= 0` at the return
        #     slot — the return-position analogue of #552's let/call-arg
        #     narrowing.  The obligation folds in path conditions (via `check_valid`), so an
        #     `if @Int.0 >= 0 then @Int.0 else -@Int.0` tail proves per-arm
        #     at Tier 1 (`examples/absolute_value.vera`).  A refinement OVER
        #     @Nat is a RefinedType handled by 7b (`>= 0 && P`), so gate on the
        #     bare @Nat primitive — refined-first, R9, the two never co-fire on
        #     one site.  Codegen backs the undischarged/Tier-3 case with the
        #     return nat-bind guard so the function traps before returning a
        #     negative.
        #     Each leaf the table lists a row at was discharged by the body
        #     walk (5.7) in its own branch's context, one record per leaf
        #     row; the whole body is discharged here where it has one such
        #     leaf, and nowhere where the table lists none.
        if nat_return_leaves is None:
            self._check_nat_binding_obligation(
                decl, decl.body, smt, slot_env, list(assumptions),
                site="return type",
            )

        # 7e. #1410 at the RETURN slot — the position that makes the argument
        #     rule transitive.  A refinement written INSIDE the declared return
        #     type is what every consumer of this function's result then leans
        #     on, and forwarding a value into it establishes nothing: measured
        #     on this PR's own head before this step existed, a `wrap` whose
        #     body is a bare `mk(@Float64.0)` — `mk` disclosed — published
        #     `Option<PosInt>` with no obligation of its own, so `wrap` never
        #     joined the disclosed set and `consume(wrap(...))` proved its
        #     argument at Tier 1 from `wrap`'s declared type while the run
        #     refuted `consume`'s postcondition.  One wrapper laundered the
        #     whole chain.
        #
        #     Obligating the return closes it TRANSITIVELY rather than
        #     per-caller: `wrap`'s own obligation discloses, the disclosed-set
        #     fixpoint picks that up, and the argument obligation at every
        #     caller of `wrap` then withholds its premise for the same reason
        #     it does for `mk`.  A CONSTRUCTED return is excluded on the value
        #     exactly as an argument is, so `mk` itself keeps its single
        #     construction-site record and gains nothing here.
        if decl.body is not None:
            self._check_nested_refinement_obligation(
                decl, decl.body, ret_type, smt, slot_env, list(assumptions),
                site="return type",
            )
            # R-1412 F4: a container CONSTRUCTED in return position takes its
            # component types from the DECLARED RETURN type, which is the
            # only place they survive here — the value argument is a
            # parameter, not a literal, and `map_insert`'s own argument
            # target carries the erased base.  The array dual reached this
            # by accident: an `ArrayLit` is visited by the walk wherever it
            # stands, so `mk(@Int -> @Array<Pos>) { [@Int.0] }` was
            # obligated while `ins(@Int -> @Map<String, Pos>)` recorded
            # nothing at its store, and the store was guarded anyway — a
            # guard counted by no obligation.  Entered with the return type
            # for the same reason the `let` arm is entered with its declared
            # type.
            # CONTAINER descent only.  The return position's own scalar
            # obligations — the refined predicate and the `@Nat` narrowing —
            # are already raised by the return legs above, so entering the
            # full component descent here recorded each of them a second time
            # (a duplicate obligation at one span, measured).  What is missing
            # at this position is only the descent INTO a container built
            # here.
            self._descend_construction_container(
                decl, decl.body, ret_type, smt, slot_env, list(assumptions),
                site="return type",
            )

        # #804: drop the top-level assert/assume facts pushed before step 5.8 —
        # they are scoped to the post-body checks (5.8–7b) and must not bleed
        # into the decreases checking below.
        del smt._path_conditions[tlf_depth:]

        # 7f. #1480: the call sites steps 7-7e translated — a call inside an
        #     `ensures` or a refined return's predicate — reported before the
        #     measure is walked, so nothing they raised is located at a
        #     recursive call.
        self._record_call_obligations(decl, smt)

        # 8. Handle the decreases clause — attempt verification.
        # #1520: the group is the function's cycle in the program's WHOLE
        # call graph.  It was the function and its `where` group, so a cycle
        # through any other declaration had its measure proved over the
        # self-calls alone, while the runtime guard, which follows the real
        # call chain, trapped.
        group_decls = self._decreases_group(decl, parent_where_group)

        measure = decl.decreases
        if measure is not None:
            # #1480: the measure on each self-recursive TAIL call's
            # arguments, where the compiled function evaluates it before
            # the call is made (the entry evaluation is step 4c).
            self._obligate_measure_at_tail_calls(
                decl, measure, smt, slot_env, assumptions)
            verdict = (
                "undecided" if group_decls is None
                else self._decreases_verdict(
                    decl, measure, smt, slot_env, group_decls))
            # #1480: the two translations above re-read the measure —
            # at entry, which step 4c already obligated, and at EVERY
            # recursive call site without that site's path conditions,
            # which are the termination proof's premises, not the
            # solver's.  A call-site precondition they find violated is
            # therefore either a repeat or a check under the wrong facts,
            # so their outcomes are dropped; the evaluation points were
            # each obligated under their own (4c, the tail-call walk,
            # 7f).  A demotion found only here is a repeat of one of
            # those, or about an evaluation codegen never makes: it was
            # reported as a second E532, at the measure's own call.
            smt.drain_call_violations()
            smt.drain_call_demotions()
            if verdict == "verified":
                self._record_obligation(
                    decl.name, "decreases", measure, "verified",
                )
            elif verdict == "ended":
                self._record_ended(
                    decl, "decreases", measure,
                    f"Termination metric in '{decl.name}'")
            else:
                self._record_obligation(
                    decl.name, "decreases", measure, "tier3",
                    error_code="E525",
                )
                self._warning(
                    measure,
                    f"Termination metric in '{decl.name}' cannot be "
                    f"statically verified yet. "
                    f"Contract will be checked at runtime.",
                    rationale="Self-recursive functions with Nat or "
                              "structural ADT measures are verified "
                              "automatically. This function may use "
                              "a measure that cannot be translated "
                              "to Z3.",
                    spec_ref='Chapter 5, Section 5.6.1 "Decreases Clauses"',
                    error_code="E525",
                    tier=3,
                )

        # 8b. Second demotion drain (#882 GAP-1).  A contracted call that
        #     appears inside an ensures / refined-return / decreases predicate
        #     records its call-pre demotion during *this function's* clause
        #     translation (steps 7–8), which all run AFTER the step-6b drain.
        #     Drain again here so those demotions are reported instead of
        #     silently vanishing when the next `_verify_fn` reset()s the shared
        #     SMT context.  Must run before step 9 recurses into where-fns for
        #     the same reason.  The demotion list is deduped by (precondition,
        #     call-site span), so a call visited by both a step-5.x walk and a
        #     step-7 translation is reported once, never double-counted.
        self._report_call_demotions(decl, smt)

        # 8c. #1451: the premise set is complete now — layer 1 plus every fact
        #     the body translation, the refined-return assumption and the
        #     call-fact injection added to the base context.  One
        #     `solver.check()`, and if it is UNSAT nothing this function
        #     reported means anything, so the whole slice is demoted.  Runs
        #     before step 9 so a `where` helper's own obligations are outside
        #     the slice and get their own verdict.
        with self._about("premises", self._premise_site(
                decl, assumed=bool(assumed_premises))):
            self._enforce_premise_consistency(
                decl, smt, obl_start, contract_premises, assumed_premises,
            )

        # 9. Verify where-block functions
        if decl.where_fns:
            for wfn in decl.where_fns:
                self._verify_fn(
                    wfn, parent_where_group=decl,
                    enclosing=(*enclosing, decl),
                )

    # -----------------------------------------------------------------
    # Premise consistency (#1451)
    # -----------------------------------------------------------------

    @staticmethod
    def _verdict(result: object) -> bool | None:
        """sat / unsat / unknown as ``True`` / ``False`` / ``None``.

        ``unknown`` is NOT a contradiction.  A budget that ran out has decided
        nothing, and demoting a whole function on it would turn a slow solver
        into a wrong verdict — the same distinction the disclosure reasons draw
        between "could not decide" and "decided against".
        """
        if result == z3.unsat:
            return False
        if result == z3.sat:
            return True
        return None

    def _full_premises_satisfiable(
        self, smt: SmtContext, assumed: list[object],
    ) -> bool | None:
        """Whether the WHOLE premise set has a model — one query.

        The solver's base context is the premise set as far as the discharges
        saw it: ``check_valid`` asserts a goal's negation inside a ``push`` /
        ``pop`` pair, so nothing a discharge added survives to be read here.
        *assumed* carries what the base context does NOT hold — the top-level
        ``assume`` predicates, which live in ``_path_conditions`` (#804) and
        are folded into every query by ``check_valid`` rather than asserted,
        and which step 8's restore point has already dropped by the time this
        runs (#1457 review, F1).  They are premises every obligation was
        discharged under, so a check that skipped them would answer about a
        set no obligation was actually proved against.

        This is STAGE 1 of two, and it runs under the short screening budget
        (:data:`_PREMISE_CHECK_TIMEOUT_MS`).  What it is for is the
        contradiction that PROPAGATES — refuted in single-digit milliseconds
        whatever else is in the context, quantified rank axioms included.
        What it must not do is spend the discharge budget confirming
        satisfiability under those axioms, which needs MBQI and answers
        `unknown` however long it is given; stage 2 covers what this cannot
        see.  The budget is set and restored around the query because the
        solver is shared with every obligation still to be discharged.
        """
        smt.solver.push()
        try:
            # #1925: every fact of the body, wherever it was learned.
            for tracker in smt.all_trackers():
                smt.solver.add(tracker)
            for fact in assumed:
                smt.solver.add(fact)
            smt.solver.set(
                "timeout", min(_PREMISE_CHECK_TIMEOUT_MS, smt._timeout_ms),
            )
            try:
                return self._verdict(smt.solver.check())
            finally:
                smt.solver.set("timeout", smt._timeout_ms)
        finally:
            smt.solver.pop()

    @staticmethod
    def _has_quantifier(expr: object) -> bool:
        """Whether *expr* contains a quantifier anywhere inside it."""
        stack: list[z3.AstRef] = [cast("z3.AstRef", expr)]
        budget = _QUANTIFIER_SCAN_NODES
        while stack and budget > 0:
            node = stack.pop()
            budget -= 1
            if z3.is_quantifier(node):
                return True
            children = getattr(node, "children", None)
            if children is not None:
                stack.extend(children())
        # Anything left on the stack means the scan ran out of budget.  Such a
        # term is treated as quantified, which keeps it OUT of the subset
        # below — the conservative direction, since a smaller subset is still
        # sound to refute on.
        return bool(stack)

    def _quantifier_free_premises_satisfiable(
        self, smt: SmtContext, assumed: list[object],
    ) -> bool | None:
        """Stage 2: the quantifier-free SUBSET, at the discharge budget.

        A refutation on a SUBSET of the premises is a refutation on the whole
        set, so `unsat` here demotes soundly.  Dropping the quantified
        assertions — in practice the rank axioms a `decreases` measure
        installs — is what makes the discharge budget affordable: those are
        what send Z3 to MBQI, and without them the query answers in
        milliseconds.  That is how the screen ends up able to refute
        `@Int.0 * @Int.0 == 2 * (@Int.1 * @Int.1)` over `0 < @Int.0, @Int.1 <
        60`, which needs about a second and so is invisible to stage 1, while
        a recursive-ADT measure still costs only stage 1's 250 ms.

        The residual is a contradiction that can be refuted ONLY through a
        quantified fact and does not propagate inside stage 1's budget.  It is
        disclosed in spec §6.8.2 rather than papered over; no program is known
        that reaches it.

        Reached only on an UNDECIDED stage 1 — a `sat` there already exhibits
        a model of this subset, so asking again would spend the discharge
        budget to be told so.  The gate lives in
        :py:meth:`_enforce_premise_consistency`.
        """
        probe = WatchedSolver()
        probe.set("timeout", smt._timeout_ms)
        kept: list[object] = []
        totality: list[tuple[object, str]] = []
        element: list[tuple[object, str]] = []
        for fact in (*smt.base_assertions(), *assumed):
            if not self._has_quantifier(fact):
                kept.append(fact)
                continue
            record = smt.registered_axiom(fact)
            if record is not None and record.kind is AxiomKind.TOTALITY:
                totality.append((fact, record.symbol))
            elif record is not None and record.kind is AxiomKind.ELEMENT:
                element.append((fact, record.symbol))
        if not kept:
            return None
        # An ELEMENT axiom is instantiated at every index term the kept
        # premises read (#1814), before the TOTALITY axioms, whose instances
        # then cover the `length(s)` its guard reads.
        kept.extend(self._element_instances(element, kept))
        for fact in kept:
            probe.add(fact)
        # A TOTALITY axiom is not dropped: it is INSTANTIATED on the ground
        # applications the kept premises mention (#1457 review, ruling C).
        # `length(x) >= 0` constrains one application's value, so a model of
        # the kept premises plus those instances extends to the axiom by
        # choosing the symbol's value freely everywhere else — which is what
        # keeps stage 2 refutation-complete for the slice without needing the
        # two halves to share no symbol.  Dropping it instead was sound but
        # incomplete, and the incompleteness was reachable: a premise forcing
        # `length(a) == -1` is satisfiable with `length` uninterpreted.
        for instance in self._totality_instances(totality, kept):
            probe.add(instance)
        return self._verdict(probe.check())

    @staticmethod
    def _element_instances(
        axioms: list[tuple[object, str]], ground: list[object],
    ) -> list[object]:
        """Ground instances of each ELEMENT axiom at the index terms *ground*
        reads: for `forall i. B(i)` over `index` and every `index(_, t)` in
        the kept premises, `B(t)` (`AxiomKind.ELEMENT`).  *ground* is
        quantifier-free."""
        indices: dict[str, dict[int, object]] = {
            symbol: {} for _q, symbol in axioms}
        stack: list[object] = list(ground)
        seen: set[int] = set()
        while stack:
            # `cast` returns its second argument at run time: the type is
            # read by mypy alone, so no program sees a change to it.
            expr = cast(
                "z3.ExprRef",  # pragma: no mutate
                stack.pop())
            if expr.get_id() in seen or not z3.is_app(expr):
                continue
            seen.add(expr.get_id())  # pragma: no mutate — equivalent: the set only spares a revisit, and a revisit records the same index terms in the same dict; measured (W172): with `add(None)`, every instance and every obligation row over 361 programs is unchanged
            children = expr.children()
            if expr.decl().name() in indices and len(children) == 2:
                indices[expr.decl().name()][children[1].get_id()] = children[1]
            stack.extend(children)
        return [
            z3.substitute_vars(cast(
                "z3.QuantifierRef",  # pragma: no mutate — equivalent: `cast` returns its second argument; measured (W172): with this argument None or retexted, every instance and every obligation row over 361 programs is unchanged
                quantifier).body(), t)
            for quantifier, symbol in axioms
            for t in indices[symbol].values()]

    @staticmethod
    def _totality_instances(
        axioms: list[tuple[object, str]], ground: list[object],
    ) -> list[object]:
        """Ground instances of each TOTALITY axiom on the terms *ground* uses.

        For `forall x. P(f(x))` and every ground application `f(t)` occurring
        in the kept premises, `P(f(t))`.  Finitely many, because the premises
        are finite; and enough, because the axiom says nothing about `f` at
        any other point.
        """
        if not axioms:
            return []
        wanted = {symbol for _q, symbol in axioms}
        args: dict[str, dict[int, tuple[object, ...]]] = {
            symbol: {} for symbol in wanted
        }
        stack: list[object] = list(ground)
        seen: set[int] = set()
        while stack:
            node = stack.pop()
            node_id = cast("z3.AstRef", node).get_id()
            if node_id in seen:
                continue
            seen.add(node_id)
            if z3.is_quantifier(node):
                stack.append(cast("z3.QuantifierRef", node).body())
                continue
            if not z3.is_app(node):
                continue
            expr = cast("z3.ExprRef", node)
            children = expr.children()
            name = expr.decl().name()
            if name in wanted and children:
                key = tuple(children)
                args[name][
                    sum(cast("z3.AstRef", c).get_id() for c in key)
                ] = key
            stack.extend(children)
        out: list[object] = []
        for quantifier, symbol in axioms:
            body = cast("z3.QuantifierRef", quantifier).body()
            for terms in args[symbol].values():
                out.append(z3.substitute_vars(body, *terms))
        return out

    @staticmethod
    def _uninterpreted_symbols(expr: object) -> set[str]:
        """The uninterpreted function and constant NAMES occurring in *expr*.

        Datatype constructors, accessors and recognizers are not collected:
        they are interpreted by the datatype declaration, so two models never
        have to disagree about them.  Their ARGUMENTS are, because a symbol
        that occurs only under an accessor — or only as an argument to the
        rank function, `rank(f(x))` — is shared just as much as one at the
        top (#1457 review).  A quantifier's body is walked for the same
        reason; its bound variables are `Var` nodes rather than applications
        and contribute nothing.
        """
        out: set[str] = set()
        stack: list[object] = [expr]
        seen: set[int] = set()
        budget = _QUANTIFIER_SCAN_NODES
        while stack and budget > 0:
            node = stack.pop()
            budget -= 1
            node_id = cast("z3.AstRef", node).get_id()
            if node_id in seen:
                continue
            seen.add(node_id)
            if z3.is_quantifier(node):
                stack.append(cast("z3.QuantifierRef", node).body())
                continue
            if z3.is_app(node):
                decl = cast("z3.ExprRef", node).decl()
                if decl.kind() == z3.Z3_OP_UNINTERPRETED:
                    out.add(decl.name())
                stack.extend(cast("z3.ExprRef", node).children())
        if stack:
            # Scan budget exhausted.  Report a sentinel no program can spell,
            # so a caller can tell an incomplete answer from an empty one.
            # Testing it by INTERSECTION would not work: the sentinel joins
            # only the side the truncated fact is on, and `_has_quantifier`
            # reads a truncated term as quantified, so the other side is
            # normally sentinel-free and the intersection stays empty —
            # certifying a term that was never finished (#1457 review,
            # CodeRabbit).  Callers test it BY NAME.
            out.add(_TRUNCATED_SCAN)
        return out

    def _premise_halves_disjoint(
        self, smt: SmtContext, assumed: list[object],
    ) -> bool:
        """Whether stage 2's `sat` establishes a model of the WHOLE set.

        Stage 2 asks the quantifier-free SUBSET.  A model of a subset extends
        to a model of the whole exactly when the dropped assertions constrain
        nothing the kept ones mention — in practice, when the two halves share
        no uninterpreted symbol, since the rank axioms a `decreases` measure
        installs are satisfiable over any model of the datatype sort with
        structural depth as the witness.

        Asked PER RUN rather than assumed from the corpus (#1457 review): the
        corpus differential shows the condition holds for every program in it,
        which is a statement about those programs, and a `sat` that licenses a
        Tier-1 proof must rest on this slice's own premises.
        """
        quantified: set[str] = set()
        free: set[str] = set()
        for fact in (*smt.base_assertions(), *assumed):
            record = smt.registered_axiom(fact)
            if record is not None and record.kind is not AxiomKind.RANK:
                # Instantiated rather than dropped, so nothing about it has to
                # be disjoint from the kept half (#1457 review, ruling C): a
                # TOTALITY axiom, and an ELEMENT one (#1814).
                continue
            symbols = self._uninterpreted_symbols(fact)
            if _TRUNCATED_SCAN in symbols:
                # Read by NAME, not by intersection: a scan that ran out of
                # budget read part of one term, and "the part I read shares
                # nothing" is not the question.  Answering False here costs a
                # Tier 1 on a term too large to walk; answering True would
                # grant one on a term nobody finished reading.
                return False
            side = quantified if self._has_quantifier(fact) else free
            side.update(symbols)
            if quantified & free:
                return False
        return not (quantified & free)

    #: Op kinds that keep a premise INSIDE Tier 1's fragment, grouped by the
    #: spec clause that admits them.  Looked up by NAME so a z3 build without
    #: one of them drops the entry rather than failing to import.
    _FRAGMENT_OP_NAMES: ClassVar[tuple[str, ...]] = (
        # §2.6.1 "true, false", comparisons, boolean connectives, and the
        # conditional §6.3.1 lists among contract predicates.
        "Z3_OP_TRUE", "Z3_OP_FALSE", "Z3_OP_EQ", "Z3_OP_DISTINCT",
        "Z3_OP_ITE", "Z3_OP_AND", "Z3_OP_OR", "Z3_OP_IFF", "Z3_OP_XOR",
        "Z3_OP_NOT", "Z3_OP_IMPLIES",
        "Z3_OP_LE", "Z3_OP_GE", "Z3_OP_LT", "Z3_OP_GT",
        # §2.6.1 "Integer literals", and §6.3.1's Real coercions.
        "Z3_OP_ANUM", "Z3_OP_AGNUM", "Z3_OP_TO_REAL", "Z3_OP_TO_INT",
        "Z3_OP_IS_INT",
        # §2.6.1 "Arithmetic: +, -, *" — the multiplicative kinds are
        # admitted CONDITIONALLY below, since the clause is "where at least
        # one operand of `*` is a literal".
        "Z3_OP_ADD", "Z3_OP_SUB", "Z3_OP_UMINUS",
        # §9.8 datatypes: constructors, accessors and recognizers are
        # interpreted by the declaration itself.
        "Z3_OP_DT_CONSTRUCTOR", "Z3_OP_DT_RECOGNISER", "Z3_OP_DT_IS",
        "Z3_OP_DT_ACCESSOR", "Z3_OP_DT_UPDATE_FIELD",
        # §2.6.1 "array_length", §6.3.1 array index expressions and literals.
        "Z3_OP_STORE", "Z3_OP_SELECT", "Z3_OP_CONST_ARRAY",
        # §2.6.1 "length(@String.n)" and §6.3.1's string operations.
        "Z3_OP_SEQ_LENGTH", "Z3_OP_SEQ_CONCAT", "Z3_OP_SEQ_UNIT",
        "Z3_OP_SEQ_EMPTY", "Z3_OP_SEQ_PREFIX", "Z3_OP_SEQ_SUFFIX",
        "Z3_OP_SEQ_CONTAINS", "Z3_OP_SEQ_EXTRACT", "Z3_OP_SEQ_AT",
        "Z3_OP_SEQ_NTH", "Z3_OP_SEQ_INDEX", "Z3_OP_SEQ_REPLACE",
        "Z3_OP_STR_TO_INT", "Z3_OP_INT_TO_STR",
        # The uninterpreted constants and functions the translation mints for
        # slots, call results, projections and the `decreases` rank (§6.4.2).
        "Z3_OP_UNINTERPRETED",
    )

    #: Sort kinds a premise may be written in.  Everything else — a
    #: FloatingPoint sort, a RoundingMode, a bit-vector — is outside, which is
    #: what makes the classifier fail CLOSED.
    _FRAGMENT_SORT_NAMES: ClassVar[tuple[str, ...]] = (
        "Z3_BOOL_SORT", "Z3_INT_SORT", "Z3_REAL_SORT", "Z3_DATATYPE_SORT",
        "Z3_ARRAY_SORT", "Z3_SEQ_SORT", "Z3_UNINTERPRETED_SORT",
    )

    @classmethod
    def _fragment_kinds(cls) -> frozenset[int]:
        return frozenset(
            getattr(z3, name) for name in cls._FRAGMENT_OP_NAMES
            if hasattr(z3, name)
        )

    @classmethod
    def _fragment_sorts(cls) -> frozenset[int]:
        return frozenset(
            getattr(z3, name) for name in cls._FRAGMENT_SORT_NAMES
            if hasattr(z3, name)
        )

    @classmethod
    def _sort_inside_fragment(cls, sort: object) -> bool:
        """Whether a term of this sort can be part of a Tier-1 premise."""
        kind = cast("z3.SortRef", sort).kind()
        if kind not in cls._fragment_sorts():
            return False
        if kind == z3.Z3_ARRAY_SORT:
            array = cast("z3.ArraySortRef", sort)
            return cls._sort_inside_fragment(
                array.domain(),
            ) and cls._sort_inside_fragment(array.range())
        return True

    @classmethod
    def _outside_decidable_fragment(
        cls,
        facts: Iterable[object],
        registered: Callable[[object], object] | None = None,
    ) -> bool:
        """Whether any premise leaves Tier 1's decidable fragment (§2.6.1).

        An ALLOWLIST, and the direction is the point.  The fragment is
        quantifier-free LINEAR arithmetic over `Int` and `Real` plus the
        uninterpreted length functions, the datatype operations and the
        uninterpreted constants the translation mints, so this enumerates what
        is INSIDE and answers "outside" for everything else — an operation
        kind nobody listed, a sort nobody listed, a quantifier that is not the
        verifier's own rank axiom.  A denylist of the nonlinear integer kinds
        was the first shape and it failed OPEN: Vera models `@Float64` on Z3's
        FloatingPoint sort, where multiplication is `Z3_OP_FPA_MUL` and not
        `Z3_OP_MUL`, so a product of two `@Float64` slots read as linear and
        #1451's own repro survived in floats, deterministically (#1457
        review).  A classifier whose unlisted case is a false Tier 1 has to
        fail closed.

        Each group above cites the clause that admits it.  Where a corpus
        program is demoted by this, the answer is to add the construct it uses
        with its citation, never to loosen the default.

        A quantified premise is inside the fragment exactly when the screen
        installed it with a REGIME — `AxiomKind.RANK`, dropped by stage 2 and
        gated on symbol disjointness, or `AxiomKind.TOTALITY` or
        `AxiomKind.ELEMENT`, instantiated by stage 2 on the ground terms the
        kept premises mention.  Either way the
        screen can answer about it.  An UNTAGGED quantifier is foreign and
        puts the premises outside: §2.6.1 lists quantifiers outside the
        fragment for a refinement predicate, and a premise the screen has no
        regime for is one it cannot certify against.  The regime is read from
        the registry `SmtContext.register_axiom` writes, never from the
        symbol's name, because a name test is a guess about a convention whose
        failure direction is a false Tier 1 (#1457 review, ruling C).

        Approximate in both directions, and that costs nothing: `@Int.0 * (2 +
        3)` reads as outside though it is linear, and a nonlinear term the
        solver folds away reads as inside.  The question is only ever asked of
        a premise set the screen ALREADY failed to decide, which no such
        premise produces.
        """
        kinds = cls._fragment_kinds()
        stack: list[tuple[object, bool]] = [(f, False) for f in facts]
        seen: set[tuple[int, bool]] = set()
        while stack:
            node, under_rank = stack.pop()
            key = (cast("z3.AstRef", node).get_id(), under_rank)
            if key in seen:
                continue
            seen.add(key)
            if z3.is_var(node):
                if not cls._sort_inside_fragment(
                    cast("z3.ExprRef", node).sort(),
                ):
                    return True
                continue
            if z3.is_quantifier(node):
                quantifier = cast("z3.QuantifierRef", node)
                record = registered(node) if registered is not None else None
                if record is None:
                    # Foreign to the screen: no tag, so neither regime applies
                    # and stage 2 can claim nothing about it.  Outside, which
                    # is the fail-closed answer (#1457 review, ruling C).
                    return True
                stack.append((quantifier.body(), True))
                continue
            if not z3.is_app(node):
                return True
            expr = cast("z3.ExprRef", node)
            if not cls._sort_inside_fragment(expr.sort()):
                return True
            decl = expr.decl()
            kind = decl.kind()
            args = expr.children()
            if kind == z3.Z3_OP_MUL:
                # §2.6.1: "* (where at least one operand of `*` is a literal)".
                if sum(1 for a in args if not cls._numeral(a)) > 1:
                    return True
            elif kind in (
                z3.Z3_OP_DIV, z3.Z3_OP_IDIV, z3.Z3_OP_MOD, z3.Z3_OP_REM,
            ):
                # Division and modulus stay linear only by a constant.
                if len(args) != 2 or not cls._numeral(args[1]):
                    return True
            elif kind not in kinds and not z3.is_string_value(expr):
                # A string LITERAL carries z3's internal kind rather than a
                # sequence one (§2.6.1 admits string literals), and admitting
                # that kind wholesale would admit everything z3 calls
                # internal.  Recognised by value instead.
                return True
            if kind == z3.Z3_OP_UNINTERPRETED and not under_rank:
                for i in range(decl.arity()):
                    if not cls._sort_inside_fragment(decl.domain(i)):
                        return True
            stack.extend((a, under_rank) for a in args)
        return False

    @staticmethod
    def _numeral(arg: object) -> bool:
        """Whether *arg* is an arithmetic literal §2.6.1 admits."""
        return bool(
            z3.is_int_value(arg) or z3.is_rational_value(arg),
        )

    def _report_unestablished_premises(
        self, decl: ast.FnDecl, assumed: list[object],
    ) -> None:
        """The E540 warning: Tier 1 withheld, nothing refuted."""
        self._warning(
            self._premise_site(decl, assumed=bool(assumed)),
            f"The premises of '{decl.name}' could not be shown satisfiable "
            f"within the solver budget, and they use arithmetic outside the "
            f"decidable fragment, so nothing in this function is certified at "
            f"Tier 1. Every obligation that would have been proved is "
            f"reported as unverified.",
            rationale=(
                "A proof is worth no more than the premises it rests on: a "
                "premise set with no model entails every goal, so an "
                "obligation discharged against one is not a proof. Tier 1 "
                "therefore requires the premises to have been SHOWN "
                "satisfiable, not merely left unrefuted — and on a nonlinear "
                "premise the solver may answer `unknown` to both the "
                "satisfiability question and the refutation, so neither "
                "verdict is available."
            ),
            fix=(
                "Raise the budget with `--timeout-ms`, or simplify the "
                "premise the solver cannot decide — a product or a division "
                "of two slot references is the usual cause, and replacing it "
                "with a linear bound brings the whole function back to "
                "Tier 1."
            ),
            spec_ref='Chapter 6, Section 6.8 "Summary of Verification Tiers"',
            error_code="E540",
            tier=3,
        )

    def _contract_premises_satisfiable(
        self, contract: list[object], assumed: list[object], smt: SmtContext,
    ) -> bool | None:
        """The same question of the AUTHOR's premises alone, on a scratch solver.

        *contract* is the base context as it stood before the body was
        translated — the parameters' type constraints, their refinement
        predicates and every translatable ``requires`` — and *assumed* the
        top-level ``assume`` predicates.  Both are the author's; a
        contradictory ``assume`` is the same garbage-in as
        ``requires(x > 5 && x < 3)``, and the ruling on #1457 F1 is that they
        belong in one layer rather than two.

        A scratch solver rather than the shared one, because by the time this
        is asked the shared context has the body's derived facts in it and
        there is no way to take them back out.  Under the RUN's budget, not
        the screening one: this context is tiny and quantifier-free, it is
        only ever reached when the full set already failed, and its answer
        decides which of two very different things the reader is told.
        """
        probe = WatchedSolver()
        probe.set("timeout", smt._timeout_ms)
        for fact in (*contract, *assumed):
            probe.add(fact)
        return self._verdict(probe.check())

    def _premise_site(
        self, decl: ast.FnDecl, *, assumed: bool = False,
    ) -> ast.Node:
        """Where to point the demotion.

        A top-level ``assume`` wins when there is one (#1457 review, F1): it
        is the premise a reader is least expecting to be load-bearing, and
        pointing at a `requires` that may be perfectly satisfiable would send
        them to the wrong line.  Otherwise the first non-trivial ``requires``,
        which is what the author reads as the precondition and the half they
        can edit; and a contradiction that comes entirely from a refined
        parameter's own predicate has neither, so the declaration is the site.
        """
        if assumed and self._first_assume_node is not None:
            return self._first_assume_node
        for contract in decl.contracts:
            if isinstance(contract, ast.Requires) and not self._is_trivial(
                contract,
            ):
                return contract
        return decl.contracts[0] if decl.contracts else decl

    def _demote_function_obligations(
        self, obl_start: int, error_code: str,
    ) -> None:
        """Move this function's obligations out of every counted tier.

        A ``verified`` recorded against contradictory premises is not a proof
        — ``Not(goal)`` is unsatisfiable alongside them whatever the goal is —
        so it becomes ``tier3_unguarded``, which the summary counts in no
        tier.  The diagnostic beside it is a warning for E539 and an ERROR for
        E538, which refuses the program; the status says the same thing either
        way, because what was established is nothing in both cases.

        A ``violated`` is left alone.  It is the one verdict a contradiction
        cannot manufacture: an UNSAT context discharges everything, so a
        refutation on record was reached against a consistent PREFIX of the
        premises (a `requires`-clause walk runs before step 4 asserts them) and
        is a real one.  Erasing it would trade a false proof for a lost error.

        That argument is not special to `violated`, and the carve-out is the
        general form of it (#1457 review, Medium 1): only a `verified`
        obligation is demoted, because only a `verified` one can have been
        manufactured here.  Under a premise set with no model `check_valid`
        answers `unsat` for EVERY goal, so an obligation that came back
        anything else — `violated`, `tier3`, `timeout`, `tier3_unguarded` —
        reached that verdict for a reason the contradiction did not supply:
        untranslatability, an unmodelled base, an expired budget.  Each
        already carries the code of that reason and a warning at its own line,
        so rewriting it left the obligation array and the diagnostic stream
        naming different codes for one site.  A guarded `tier3` in particular
        would be relabelled "neither proved nor guarded" (§6.8) while codegen,
        which consults no verdict, still emits its guard.
        """
        self._premise_code = error_code
        for obligation in self.obligations[obl_start:]:
            if obligation.status != "verified":
                continue
            obligation.status = "tier3_unguarded"
            obligation.error_code = error_code

    def _report_unsatisfiable_contract(
        self, decl: ast.FnDecl, assumed: list[object],
    ) -> None:
        """The E538 error: the author's own premises were REFUTED.

        Reached only on a refutation of that layer, never on an undecided
        one.  The undecided case shares the demotion but not the code: it is
        reported as the warning E539, because a refusal names the clause to
        weaken and `unknown` names nothing — and because refusing there would
        make the same program refused at one `--timeout-ms` and accepted at a
        larger one, where the layer comes back `sat`.

        An ERROR, and the program is refused at the definition.  Contracts are
        the source of truth here (DESIGN.md), and a premise set with no model
        is a contract that says nothing about any call: there is no argument
        it admits, so there is no behaviour it constrains.  Reporting it as a
        tier would leave the language accepting a declaration whose meaning is
        empty, and leave the author to notice the tier; the signal belongs at
        the definition, where the clause that is wrong is.  Its sibling E539 —
        the author's premises satisfiable, the FULL set contradictory — stays
        a warning, because the fact at fault there can be one the author does
        not directly control.
        """
        self._error(
            self._premise_site(decl, assumed=bool(assumed)),
            f"The premises of '{decl.name}' are unsatisfiable, so no call "
            f"can reach the body under them and nothing in it was "
            f"verified against a reachable state. Every obligation in "
            f"this function is reported as unverified.",
            rationale=(
                "A contradictory premise set entails every goal, so each "
                "obligation would discharge without the body having been "
                "checked at all. The declared parameter types, their "
                "refinement predicates, the precondition and any "
                "top-level `assume` have no common model — an `assume` "
                "is taken on trust, so a contradictory one is as "
                "load-bearing here as a contradictory `requires`."
            ),
            fix=(
                "Weaken whichever of them is wrong — the precondition, a "
                "parameter's refinement, or an `assume` — until some "
                "argument satisfies them together, or delete the "
                "function if no call can be intended."
            ),
            spec_ref='Chapter 6, Section 6.8 "Summary of Verification Tiers"',
            error_code="E538",
        )

    def _enforce_premise_consistency(
        self,
        decl: ast.FnDecl,
        smt: SmtContext,
        obl_start: int,
        contract: list[object],
        assumed: list[object],
    ) -> None:
        """Refuse to certify a function whose premises contradict (#1451).

        An UNSAT premise set discharges every obligation VACUOUSLY and the run
        reports Tier 1 with no diagnostic: `requires(@Int.0 > 5 && @Int.0 < 3)`
        proved `ensures(@Int.result == 42)` over a body returning `0`.  Nothing
        downstream ever contradicts it, because at run time the precondition
        guard traps before the body executes — which is exactly why the false
        claim was invisible.

        Two layers, because the two causes ask the reader for different things:

        * the AUTHOR's premises — the parameters' types and refinements, the
          ``requires`` clauses, and the top-level ``assume`` predicates — where
          the answer is to weaken one of them, and where the program is
          refused (**E538**, an error);
        * the FULL premise set, which adds what the verifier derived, where the
          answer is usually still to weaken a premise the program itself
          states — and only where none is at fault is it a bug report, which
          is why that half stays a warning.  ``vera/smt.py`` documents two
          producers it
          defends against by hand — the unmodelled-base refined return, and
          #953's path-guarded call facts — and the point of a general check is
          that the next premise source does not have to be foreseen.

        ONE query for a function whose premises have a model, and the order is
        what makes that true (#1457 review, F2).  The author's premises are a
        SUBSET of the full set, so a model of the full set is a model of
        theirs: asking the full set first settles both layers when it answers
        sat, and the second query is reached only when the first failed to
        find one.  Measured over the corpus, that is one query for all but a
        handful of functions, where asking layer 1 first was unconditionally
        two.

        The same subset argument gates stage 2, and for the same reason: a
        model of the whole premise set is a model of its quantifier-free
        part, so once stage 1 answers `sat` the only answer stage 2 can give
        is `sat` — at the full discharge budget, to learn what is already
        known.  Stage 2 runs on an UNDECIDED stage 1 and nowhere else, which
        loses no detection, because an unsatisfiable quantifier-free subset
        is still reached whenever stage 1 failed to decide.

        Branch path conditions are deliberately NOT part of either layer.  An
        arm whose guard cannot hold is unreachable rather than contradictory,
        and its obligations are discharged under that guard by construction —
        demoting the function for it would report a vacuity that is the
        program's shape, not a defect (#1457 review, F1).

        ``unknown`` on the full set is NOT a contradiction, and the difference
        matters here more than anywhere else in this file: a `decreases`
        measure over a recursive ADT installs quantified rank axioms that send
        Z3 to MBQI, so the full set reliably runs out of the screening budget
        on exactly the programs that are hardest to reason about.  Reading
        that as unsat reported a false **E539** — "the verifier's own premises
        are contradictory" — over `length`, `append` and their kin, and
        demoted every obligation in them.  Only a REFUTATION demotes, and
        nothing is given up by that: a contradictory premise set is refuted by
        propagation before a single quantifier is instantiated — measured at
        under a millisecond in the very context that leaves a consistent one
        undecided at 250 ms — so the contradictions this exists to catch are
        the ones the query answers fastest.

        An undecided full set still costs the author's layer one question.
        That layer is the PRE-BODY snapshot — no rank axiom, no derived fact,
        the author's own premises and nothing else — so it answers in about a
        millisecond where the full set gave up, and a contradiction the
        author wrote is the half a reader can act on.  Skipping it would make
        the whole check conditional on the verifier's own derived facts being
        decidable, which is exactly backwards.
        """
        # Nothing to protect: a contradiction can only manufacture a
        # `verified`, so a function that discharged none is one this check
        # cannot change the verdict of.  Cheap, sound, and it is the only
        # narrowing taken — the screen's budget is the discharge budget
        # everywhere else, because a screen that skips what it cannot afford
        # certifies exactly the contradictions worth hiding behind (#1457
        # review, High 2).  A proof the walk decided for a row below a
        # value's head counts though no record holds it yet: the sweep
        # writes it after this check (`_sweep_below_head`), and
        # `_settle_rows` demotes it with the rest once the code is set.
        frame = self._fn_frames[-1] if self._fn_frames else None
        decided = frame is not None and frame.decl is decl and any(
            outcome[0] == "verified" for _, _, outcome in frame.below_head
        )
        if not decided and not any(
            o.status == "verified" for o in self.obligations[obl_start:]
        ):
            return

        # What is known of a built-in's call an `assume` reads (#509) is a
        # premise the verifier derived, not the author's.
        premises = [*assumed, *smt.known_facts(
            [cast("z3.ExprRef", fact) for fact in assumed])]

        # Stage 1: the whole premise set, quantified facts included, at the
        # short budget.  A contradiction that propagates is refuted here.
        stage1 = self._full_premises_satisfiable(smt, premises)
        if stage1 is True:
            # A model, exhibited: the premises are ESTABLISHED, and stage 2
            # could only rediscover the same one — at the full discharge
            # budget, to learn what is known (#1457 review, CodeRabbit).
            return
        refuted = stage1 is False
        if not refuted:
            # Stage 2: the quantifier-free SUBSET, at the discharge budget.
            # A refutation on a subset is a refutation on the whole, and
            # dropping the rank axioms is what makes that budget affordable.
            stage2 = self._quantifier_free_premises_satisfiable(smt, premises)
            if stage2 is False:
                refuted = True
            elif stage2 is True and self._premise_halves_disjoint(
                smt, premises,
            ):
                # A model of the subset, and nothing dropped constrains a
                # symbol the subset mentions, so it extends to a model of the
                # whole set: established.  The disjointness is asked of THIS
                # slice, because a `sat` that licenses a Tier-1 proof cannot
                # rest on a property measured over somebody else's programs.
                return

        if not refuted:
            # Neither established nor refuted (#1457 review / MD-9).  A
            # `verified` recorded here was discharged against a premise set
            # nobody has shown has a model, and on a NONLINEAR premise that is
            # not a slow answer but an undecidable one: measured over
            # `@Int.0 * @Int.0 == 2 * (@Int.1 * @Int.1)`, three runs in ten
            # report `ensures(@Int.result == 42)` VERIFIED over a body
            # returning `0`, under a precondition with no model.  So Tier 1 is
            # withheld — the same demotion as a refutation, under a code that
            # claims only that nothing was established.
            #
            # Only for premises OUTSIDE the decidable fragment.  Inside it an
            # `unknown` is the budget rather than the logic, and withdrawing
            # Tier 1 there would cost five ordinary recursive-ADT slices in
            # this project's own corpus every run, to close a hole none of
            # them has.
            if self._outside_decidable_fragment(
                (*smt.base_assertions(), *assumed), smt.registered_axiom,
            ):
                self._report_unestablished_premises(decl, assumed)
                self._demote_function_obligations(obl_start, "E540")
            return

        author = self._contract_premises_satisfiable(contract, assumed, smt)
        if author is False:
            self._report_unsatisfiable_contract(decl, assumed)
            self._demote_function_obligations(obl_start, "E538")
            return

        if author is not True:
            # The full set failed and the author's own premises could not be
            # decided, so there is nothing to attribute the contradiction to.
            # Saying "internal" would blame the compiler for something that
            # may be the contract; saying nothing keeps a vacuous proof.
            # Demote without attributing, under the code that claims least.
            #
            # A WARNING, not the E538 error, and the difference is what makes
            # the refusal checkable.  E538 blames the author's premises, and
            # the only thing that establishes that blame is a REFUTATION of
            # them; `unknown` establishes nothing, exactly as everywhere else
            # in this file.  Refusing here would make acceptance depend on
            # solver speed in the wrong direction: the same program refused at
            # one `--timeout-ms` and ACCEPTED at a larger one, where the
            # author's layer comes back `sat` and the report is the warning
            # E539.  Measured on the `x * x == 2 * (y * y)` fixture, whose
            # author-layer query answers `unsat` in about 2 s on one pass and
            # `unknown` in about 2 s on the next.  So the undecided case joins
            # the `sat` case under E539: the run declines to certify, which is
            # the honest claim, and a larger budget can only move it to the
            # attributed refusal.
            self._demote_function_obligations(obl_start, "E539")
            self._warning(
                self._premise_site(decl, assumed=bool(assumed)),
                f"The premises of '{decl.name}' are unsatisfiable, so nothing "
                f"in it was verified against a reachable state. Every "
                f"obligation in this function is reported as unverified. "
                f"Which premise is at fault could not be determined within "
                f"the solver budget.",
                rationale=(
                    "A contradictory premise set entails every goal. The "
                    "contract layer alone was neither proved satisfiable nor "
                    "refuted, so the contradiction cannot be attributed to "
                    "the author's premises or to the verifier's derived ones. "
                    "The program is not refused on an undecided attribution: "
                    "a refusal names the clause to weaken, and E538 names one "
                    "only where the author's own premises were refuted."
                ),
                fix=(
                    "Re-run with a larger budget (`--timeout-ms`) to find out "
                    "which. A larger budget can only ADD an attribution, so "
                    "it may name a premise of yours and refuse the program "
                    "(E538) — it will not turn this into a clean run."
                ),
                spec_ref='Chapter 6, Section 6.8 "Summary of Verification Tiers"',
                error_code="E539",
                tier=3,
            )
            return

        self._warning(
            self._premise_site(decl, assumed=bool(assumed)),
            f"The premises of '{decl.name}' contradict a fact derived from "
            f"the program, so every obligation in it would discharge "
            f"vacuously. Every obligation in this function is reported as "
            f"unverified.",
            rationale=(
                "The declared types, the precondition and any `assume` have a "
                "model between them, so the contradiction needs at least one "
                "fact the verifier derived — an assumed callee postcondition, "
                "a refined return, or another declared-type fact. That is "
                "either the program disagreeing with itself (an `assume` or a "
                "`requires` that no callee's contract permits) or a derived "
                "fact of the compiler's going over-strong; the verifier "
                "cannot tell which, so it certifies neither."
            ),
            fix=(
                "Check whether a fact the program itself implies — a callee's "
                "postcondition, a refined return, a declared-type fact — "
                "contradicts a `requires` or an `assume` written here, and "
                "weaken whichever is wrong. If none does, the derived premise "
                "is the compiler's: please report the program on the issue "
                "tracker."
            ),
            spec_ref='Chapter 6, Section 6.8 "Summary of Verification Tiers"',
            error_code="E539",
            tier=3,
        )
        self._demote_function_obligations(obl_start, "E539")

    # -----------------------------------------------------------------
    # Decreases verification (termination)
    # -----------------------------------------------------------------

    def _decreases_chain_may_be_declined(
        self, decl: ast.FnDecl, contract: ast.Decreases,
    ) -> bool:
        """Whether codegen may decline the decreases CHAIN guard for *decl*.

        The two reachable reasons are an `Exn` in the effect row and a
        component the backend cannot structurally rank: a parameterized ADT.
        """
        effect = decl.effect
        if isinstance(effect, ast.EffectSet) and any(
                isinstance(eff, ast.EffectRef) and eff.name == "Exn"
                for eff in effect.effects):
            return True
        # A non-scalar component declines the chain only when the backend
        # cannot structurally RANK it, which is the #1177 limitation: a
        # PARAMETERIZED ADT measure (`List<Int>`) has no per-instantiation
        # size helper, while a concrete one ranks fine, so asking merely "is
        # it non-scalar" over-answers.
        from vera.types import AdtType
        for e in contract.exprs:
            ty = self._resolved_type_of(e)
            if ty is None:
                continue
            if self._is_int_type(ty) or self._is_nat_type(ty):
                continue
            base = ty.base if isinstance(ty, RefinedType) else ty
            if not isinstance(base, AdtType) or base.type_args:
                return True
        return False


    def _obligate_construction_component(
        self,
        decl: ast.FnDecl,
        expr: ast.Expr,
        expected: Type,
        smt: SmtContext,
        slot_env: SlotEnv,
        assumptions: list[object],
        *,
        site: str,
    ) -> None:
        """Obligate a value placed into a component slot at CONSTRUCTION,
        descending through nested containers (#1426, third-pass P1).

        The flat array element was fixed first, and the same silence survived
        one nesting level deeper and one container over: a nested array
        literal's inner element, an array of refined tuples, and a `Map`
        value.  In each the checker records a target for the OUTER literal
        and none for the inner one, so a walk that reads a target per
        expression sees nothing to obligate — `verify` reported a clean
        program while the value its element type forbids was stored.

        The expected type is therefore threaded DOWN rather than looked up
        per node: the outer target names the element type, and that names the
        next one.  Refined-FIRST at each level (R9), because a refinement
        over `@Nat` answers `_is_nat_type` and the narrowing arm would
        otherwise swallow it.

        Every position a construction writes a value at is descended
        (#1943): a `Tuple` component, a data constructor's field, an array
        element, a `Set` element and a `Map` key or value, to any depth, one
        branch of :py:meth:`_descend_construction_container` for each step
        kind of the table's paths.  Only components syntactically present are
        descended: a value that arrives through a call is the callee's to
        establish, which is the same provenance rule the #1332 construction
        obligation draws.  The memo keys a component by its POSITION, so the
        entry points (a `let`, a return, an argument, a constructor's field,
        an insert) that reach one component record it once.
        """
        memo_key = (id(decl), ast.span_key(expr), site)
        if memo_key in self._construction_obligated:
            return
        refined_target = self._refined_binding_target(expr, expected)
        before = len(self.obligations)
        if (refined_target := self._refined_site(expr, refined_target)) is not None:
            # A construction store tees the value into ONE SCALAR LOCAL and
            # compares it there, so a base with no scalar representation —
            # a `{ @String | … }`, an ADT, an array — takes no guard here
            # however guardable it is at a BOUNDARY, where the value is
            # already bound (measured: a `{ @String | … }` constructor field
            # emits 0 guards in the body while the same refinement on a
            # parameter emits 1).  Classifying it from the boundary rule
            # alone claimed a check the store does not make.
            self._check_refined_binding_obligation(
                decl, expr, refined_target, smt, slot_env, assumptions,
                site=site,

            )
        elif self._head_rows(expr, "nat_bind"):
            self._check_nat_binding_obligation(
                decl, expr, smt, slot_env, assumptions, site=site,

            )
        else:
            self._descend_construction_container(
                decl, expr, expected, smt, slot_env, assumptions, site=site,
            )
            return
        # Memoise what was RECORDED, not what was visited.  An arm can be
        # entered and still decline inside — a value the SMT layer cannot
        # translate at this point in the walk is one — and the other route to
        # the same component may reach it with an environment where it does
        # discharge.  Marking the key on entry suppressed that second route
        # and turned one disclosed obligation into silence, which is the
        # failure mode this whole descent exists to remove.
        if len(self.obligations) > before:
            self._construction_obligated.add(memo_key)

    def _apply_let_binding(
        self,
        stmt: ast.LetStmt,
        smt: SmtContext,
        env: SlotEnv,
        *,
        policy: BlockBindingPolicy,
    ) -> SlotEnv | None:
        """Advance `env` past one `let`, or None when the block must stop.

        THE derivation of what a block binding does to the slot env, so the
        scope a `Block` implies cannot differ by which reader walks into it.
        The translating case is the same for every caller, and since #1696
        a value the SMT layer cannot translate translates too, to a
        stand-in of its type; the caller's `policy` decides only what a
        value with no sort does, and each policy carries its own rationale
        on :class:`BlockBindingPolicy`.

        Returning None means HALT — the caller stops reading the block — and
        is reachable only under that policy.  Every other policy returns an
        env, unchanged when there is nothing it can soundly bind.
        """
        val = smt.translate_expr(stmt.value, env)
        type_name = smt._type_expr_to_slot_name(stmt.type_expr)
        if val is None:
            if policy is BlockBindingPolicy.HALT:
                return None
            # A value the SMT layer has no term for is a stand-in of its
            # type (#1696), so None here is a value with no sort at all.
            # Under either other policy the binding takes a tracked
            # stand-in of its own type (`_fresh_slot_var`): FRESH_VAR's
            # untracked scalar and OPAQUE_SHADOW's shadow of the outer's
            # sort were two of the mints the one rule replaces.  With no
            # sort, an outer binding
            # of the same slot name is still shadowed (#1524 review: a later
            # `@T.0` read the outer value, and `decreases(@NList.0)` was
            # proved over the parameter's tail while the program recursed on
            # the tail of a longer list); with no outer there is nothing a
            # later reference could read in its place.
            val = self._fresh_slot_var(smt, stmt.type_expr)
            if val is not None:
                # #1897: the stand-in a narrowing binds is the narrowed value
                # (a handler clause's binder the walk cannot read, say).
                self._note_narrowed_binder(stmt.value, (), val, smt)
            if val is None and type_name is not None:
                stale = env.resolve(type_name, 0)
                if stale is not None:
                    val = z3.FreshConst(stale.sort(), "shadow")
                    self._opaque_shadows.append(val)
            self._guarded_binder_value(smt, stmt.type_expr, val)
        elif type_name is not None:
            return smt.bind_let(stmt, type_name, val, env)
        if val is not None and type_name is not None:
            return env.push(type_name, val)
        return env

    def _enter_match_arm(
        self,
        scrutinee: ast.Expr,
        scrutinee_z3: object | None,
        pattern: ast.Pattern,
        smt: SmtContext,
        env: SlotEnv,
        *,
        earlier: Sequence[ast.Pattern],
        body: ast.Expr,
    ) -> ArmContext:
        """THE derivation of what one `match` arm means to a walk that
        descends it — the `match` twin of :py:meth:`_apply_let_binding`.
        *body* is the arm's body, whose entry the facts the arm publishes
        are stamped at (#1925), as the translation's are; they are held
        under the path to the `match` and the arm's condition, so they are
        read only on a path that took the arm.

        Four walks descend an arm: the construction descent, the
        recursive-call walk behind `decreases`, the primitive-operation walk
        that discharges every §6.4.3 safety obligation and every body
        `assert`, and the `@Nat`/refinement narrowing walk.  Each assembled
        the arm's context inline out of the same three single derivations —
        `_bind_pattern`, `_pattern_condition` and
        :py:meth:`_subpattern_source_facts` — and the four copies disagreed
        about all three.  One asked for the arm's established facts and three
        did not, which is #1403: an `assert`, a `/` and an `arr[i]` in an arm
        were discharged without the facts the arm establishes, while a call
        precondition in the same arm had them.  Composing the three here is
        what makes "one arm establishes one set of facts" a property of the
        code rather than a claim about it.

        An untranslatable scrutinee has ONE answer — every binder the pattern
        declares is shadowed by a TRACKED fresh const of its sort — because
        the two other behaviours the inline copies carried were both measured
        defects, and both ship in v0.1.13:

        * Keeping the OUTER env, as the call walk did, resolves `@Nat.0`
          inside `Some(@Nat) ->` to the enclosing PARAMETER.  A recursive
          call's argument then translates against a value the arm never
          binds, and `decreases(@Nat.0)` was reported **verified** for a
          function whose runtime measure guard traps on its first call.
        * Leaving the shadow UNTRACKED, as the narrowing walk did, hides it
          from :py:meth:`_contains_opaque_shadow`, so the gate that filters
          refutations never engages and Z3's countermodel for an
          unconstrained const is taken as real: a correct program was refused
          **E505** where `vera run` returns cleanly.

        They are wrong for one reason — a value the SMT layer cannot read is
        neither the outer binding nor a counterexample — so neither survives
        as an option a caller could pick.

        The facts are derived for every caller rather than on request.  A
        reader that discharges an obligation inside the arm needs them by
        definition, and the disclosure rule rides along: where the producer's
        own obligation left the fact unestablished,
        :py:meth:`_subpattern_source_facts` routes it to `_tainted_facts` and
        returns none, so `check_valid` withholds it and the site falls to its
        runtime guard.

        The condition is the arm's own pattern and that no *earlier* arm
        matched (`SmtContext.arm_condition`).  Without the second half, an
        arm selected by it lost the fact that selects it: `match x { 0 -> 0,
        _ -> need_pos(x) }` under `requires(x >= 0)` was refused E501, `match
        @Nat.0 { 0 -> 0, _ -> @Nat.0 - 1 }` E502, and a count-up loop's
        recursive call E501 and E502, each where `vera run` returns cleanly
        (#1576, #1480 review).  An arm whose condition has no term, or no
        exact one, has one that stands for what is unsaid, so a fact learned
        in it stays in it (#2072).
        """
        if scrutinee_z3 is None:
            return ArmContext(
                self._fresh_pattern_env(pattern, env, smt, track=True),
                smt.stated(None), (),
            )
        condition = smt.arm_condition(
            [smt._pattern_condition(scrutinee_z3, p)
             for p in (*earlier, pattern)], len(earlier))
        # The binders' fact holds where the arm runs, as the translation's
        # twin states it (`SmtContext._arm_guarded_binders`).
        bound = smt._bind_pattern(
            scrutinee_z3, pattern, env, self._guarded_binder_values(
                scrutinee, scrutinee_z3, pattern, smt,
                [*smt._path_conditions, condition]))
        if bound is None:
            # The scrutinee translated but the pattern cannot be bound to
            # it: its ADT has no SMT sort (a `Map` field, say), so the value
            # was declared an `Int` and has no constructor to project.
            # That is an untranslatable scrutinee by another name, and the
            # arm's binders are as unknown (#1480 review): kept as the
            # enclosing env, a binder resolved to a same-typed PARAMETER,
            # and `decreases` was proved over it.
            return ArmContext(
                self._fresh_pattern_env(pattern, env, smt, track=True),
                smt.stated(None), (),
            )
        arm_env = bound
        facts: tuple[object, ...] = ()
        if isinstance(pattern, ast.ConstructorPattern):
            withheld_from = len(smt._tainted_facts)
            kept_from = len(smt._narrowed_facts)
            with smt.stamped_at(body, entry=True):
                facts = tuple(self._subpattern_source_facts(
                    scrutinee, scrutinee_z3, pattern, smt))
            # #1925: what the gate published for the arm holds where the
            # arm runs, under the path to the `match` and the arm's
            # condition, as the translation holds it: published bare, it
            # was read in the other branch of an `if` and after the
            # `match`.
            scope = z3.And(*smt._path_conditions, condition)
            smt._hold_published(
                kept_from, withheld_from,
                lambda fact: z3.Implies(scope, fact))
        return ArmContext(arm_env, condition, facts)

    def _literal_component(
        self, smt: SmtContext, arg: ast.Expr, te: ast.TypeExpr, env: SlotEnv,
    ) -> z3.ExprRef | None:
        """The term a destructure's binder declared *te* reads for *arg*, its
        component of a literal constructor source, in every walk that
        projects one (#1696, #1563).

        The value its bind's guard establishes, as a `let`'s binder reads
        (`SmtContext.guarded_binding`, through `_apply_let_binding`): a
        refined or `@Nat` component's predicate holds for the rest of its
        scope whether the bind is guarded or refused, so a later call whose
        precondition it states is discharged rather than drawn as a second
        error beside the bind's own, or left at Tier 3 over a stand-in.
        None where the component does not translate."""
        term = smt.translate_expr(arg, env)
        if term is None:
            return None
        return smt.guarded_binding(arg, term, te)

    def _shadow_destructured_slots(
        self, stmt: ast.LetDestruct, smt: SmtContext, env: SlotEnv,
    ) -> SlotEnv:
        """Rebind every slot a destructure binds, as a TRACKED opaque const.

        For the construction descent, which needs the block's scope and not
        its precision: it records one obligation about the tail, so what it
        must never do is resolve a binder to a stale same-type outer and
        prove something from that outer's bound.  Each binder therefore
        becomes an opaque value — the store lands at Tier 3 when it depends
        on one, and stays Tier 1 when it does not.

        A LITERAL-constructor source is projected rather than shadowed,
        which is not precision for its own sake: `let Tuple<@Int, @Int> =
        Tuple(5, 7)` binds a `5` that PROVES a `> 0` predicate, and
        shadowing it recorded `violated` / E505 for a program that runs
        clean — the same false refusal this descent was just fixed for, one
        statement over (measured before this arm was written).  Components
        are translated in the PRE-destructure env and applied after the
        loop, so a same-type component cannot shadow its own sibling
        mid-flight.  Only what does not translate becomes opaque.

        Every component whose slot name resolves and whose placeholder can
        be derived pushes something, because same-type De Bruijn positions
        have to stay aligned: skipping one shifts `@Int.0` onto a sibling,
        which is the #680 failure class that silently discharges against
        the wrong value.  Two paths push nothing — an unnameable slot, and
        a type for which none of the scalar, array and ADT placeholders
        apply, which leaves `Tuple`- and `Map`-typed components.  Neither
        was reachable by any fixture tried against it, so the gap is
        recorded rather than papered over with a placeholder whose sort
        would be a guess (R-1412, reported latent).
        """
        lit_args: tuple[ast.Expr, ...] = ()
        if (isinstance(stmt.value, ast.ConstructorCall)
                and stmt.value.name == stmt.constructor):
            lit_args = stmt.value.args
        pushed: list[tuple[str, object]] = []
        for i, te in enumerate(stmt.type_bindings):
            type_name = smt._type_expr_to_slot_name(te)
            if type_name is None:
                continue
            slot_val: object | None = None
            if i < len(lit_args):
                slot_val = self._literal_component(smt, lit_args[i], te, env)
            if slot_val is not None:
                pushed.append((type_name, slot_val))
                continue
            stale = env.resolve(type_name, 0)
            if stale is not None:
                slot_val = z3.FreshConst(stale.sort(), "shadow")
            else:
                slot_val = self._fresh_slot_var(smt, te)
                if slot_val is None:
                    resolved = self._written_type(te)
                    if self._is_array_type(resolved):
                        slot_val = self._declare_array_var(
                            smt, smt._fresh_name("shadow"), resolved,
                        )
                    elif self._is_adt_type(resolved):
                        slot_val = smt.declare_adt(
                            smt._fresh_name("shadow"), resolved,
                        )
            if slot_val is None:
                continue
            self._opaque_shadows.append(slot_val)
            self._guarded_binder_value(smt, te, slot_val)
            pushed.append((type_name, slot_val))
        for tn, sv in pushed:
            env = env.push(tn, sv)
        return env

    def _descend_construction_container(
        self,
        decl: ast.FnDecl,
        expr: ast.Expr,
        expected: Type,
        smt: SmtContext,
        slot_env: SlotEnv,
        assumptions: list[object],
        *,
        site: str,
    ) -> None:
        """Descend one container level, threading the component type down.

        Split out of :py:meth:`_obligate_construction_component` so the memo
        there covers only the SCALAR arms: a container node records nothing
        itself, so memoising it would say "already obligated" about a node
        whose components are obligated one level down.
        """
        # A BLOCK stands where its tail expression does: a function body is
        # always one, so a container constructed in return position reaches
        # the descent wrapped (R-1412 F4).  Descending here rather than at
        # the call sites keeps the unwrap in the one place that knows what a
        # container position means.
        # A BRANCH stands where its arms do, for the same reason a block
        # stands where its tail does (CR PR-review).  Without this, a
        # container built inside an `if` or a `match` in return position
        # entered no descent at all: measured, `if c then { map_insert(…) }
        # else { map_insert(…) }` returning `@Map<String, Pos>` verified
        # `ok: true` with no record at either store while the body emitted
        # TWO guards — the F4 class one level in, and in the direction that
        # reads as a clean program.  Container descent only, so each arm's
        # scalar obligations stay with the position the branch occupies.
        if isinstance(expr, ast.IfExpr):
            # An arm carries its CONDITION as well as its expression.  Every
            # obligation the descent records folds `smt._path_conditions` in,
            # so entering an arm without pushing the condition refutes a
            # store the arm itself proves: `if @Int.0 > 100 then
            # { map_insert(..., @Int.0) }` into a `Pos` value recorded
            # `violated` / E505, reporting a counterexample (`@Int.0 = 0`)
            # unreachable in the arm it was reported for — the verifier
            # refusing precisely the program E505's own fix paragraph asks
            # the author to write (R-1412 H1).
            # A condition with no term (an effect op, the #779 empty env) is
            # one nothing states: no path fact exists to spend.
            for branch, path in _path_if(
                    expr, _Path(assumptions, slot_env), smt):
                if branch is not expr.condition:
                    self._descend_construction_container(
                        decl, cast("ast.Expr", branch), expected, smt,
                        path.env, path.facts, site=site)
            return
        if isinstance(expr, ast.MatchExpr):
            # The `match` twin reaches the same place by a different route,
            # through the one arm-context derivation
            # (:py:meth:`_enter_match_arm`).  The env half is the unsound
            # direction — `@Int.0` inside `Some(@Int) ->` is the payload, and
            # descending with the OUTER env let an enclosing
            # `requires(@Int.0 > 0)` discharge it, so the store recorded
            # `verified` for a predicate `Some(0 - 5)` refutes at run time.
            # That is the #680 misattribution class one container level in,
            # and a wrong `verified` is worse than the silence it replaced.
            #
            # #1403: the arm's ESTABLISHED FACTS reach this descent too. A
            # refined store whose value is a bound payload — `Some(@Pos) ->
            # Some(@Pos.0)` at an `Option<Pos>` return — is discharged from
            # the payload's own declared type, where before it fell to a
            # Tier-3 it had everything needed to decide.
            scrutinee_z3 = smt.translate_expr(expr.scrutinee, slot_env)
            for index, match_arm in enumerate(expr.arms):
                arm = self._enter_match_arm(
                    expr.scrutinee, scrutinee_z3, match_arm.pattern,
                    smt, slot_env,
                    earlier=[a.pattern for a in expr.arms[:index]],
                    body=match_arm.body,
                )
                with smt.branch(arm.condition):
                    self._descend_construction_container(
                        decl, match_arm.body, expected, smt, arm.env,
                        arm.assuming(assumptions), site=site,
                    )
            return
        if isinstance(expr, ast.Block) and expr.expr is not None:
            # Container descent only, like this method's own contract: the
            # tail's SCALAR obligations belong to whatever position the
            # block stands in — a return leg, a `let` arm — and running them
            # again here recorded each twice at one span (measured: a
            # duplicate obligation, one keyed on the block and one on its
            # tail).
            #
            # The tail is read in the block's OWN scope, which is the third
            # instance of this descent entering a position without carrying
            # the scope that position implies.  Passing the enclosing env
            # resolved a tail's `@Int.0` to a same-named outer: measured,
            # `let @Int = 5; map_insert(..., @Int.0)` into a `Pos` value was
            # `violated` / E505 — a refusal of a program that runs clean —
            # and with the outer carrying `requires(@Int.0 > 0)` over an
            # untranslatable `let`, `verified`, a Tier-1 claim the artifact
            # refutes 2 runs in 24.  `OPAQUE_SHADOW` is the policy that
            # cannot do the second: a shadowed stale outer becomes a tracked
            # opaque const rather than staying readable (#1452 review).
            tail_env = slot_env
            for stmt in expr.statements:
                if isinstance(stmt, ast.LetStmt):
                    bound = self._apply_let_binding(
                        stmt, smt, tail_env,
                        policy=BlockBindingPolicy.OPAQUE_SHADOW,
                    )
                    if bound is not None:  # OPAQUE_SHADOW never halts
                        tail_env = bound
                elif isinstance(stmt, ast.LetDestruct):
                    # A destructure rebinds several slots at once.  Declining
                    # to descend was the first answer here and it was not
                    # good enough: codegen guards the tail's store from the
                    # site table either way, so a silent descent is the
                    # guard-WITHOUT-record desync this PR closes everywhere
                    # else (measured: 1, 1 and 2 `contract_fail` in the
                    # module against no obligation at all).  Shadowing each
                    # binder keeps the record and still cannot prove from a
                    # stale outer.
                    tail_env = self._shadow_destructured_slots(
                        stmt, smt, tail_env,
                    )
            self._descend_construction_container(
                decl, expr.expr, expected, smt, tail_env, assumptions,
                site=site,
            )
            return
        base = expected.base if isinstance(expected, RefinedType) else expected
        if not isinstance(base, AdtType):
            return
        # #1943: every position a construction puts a value at, one branch
        # per step kind of the obligation table's paths (`_refined_paths`): a
        # `Tuple`'s component, a data constructor's field and each carrier's
        # element (:data:`vera.carriers.CARRIER_POSITIONS`), each at the type
        # the position holds it to, composed to any depth by the recursion
        # through `_obligate_construction_component`.  The site names the
        # POSITION, never the route that reached it: the entry points must
        # agree, or the memo sees two keys for one obligation.  Nothing is
        # descended where *expr* builds no value of *base* (a constructor of
        # another data type) or writes no component in place (a value that
        # arrives through a call is the callee's to establish).
        args = base.type_args

        def obligate(component: ast.Expr, comp_ty: Type, step: str) -> None:
            self._obligate_construction_component(
                decl, component, comp_ty, smt, slot_env, assumptions,
                site=step,
            )

        if isinstance(expr, ast.ArrayLit):
            if base.name == "Array" and args:
                for elem in expr.elements:
                    obligate(elem, args[0], "array element")
            return
        if isinstance(expr, ast.ConstructorCall):
            if expr.name == "Tuple":
                if base.name == "Tuple" and len(expr.args) == len(args):
                    for arg, comp in zip(expr.args, args):
                        obligate(arg, comp, "tuple component")
                return
            # A data constructor's argument is descended only where the
            # constructor is one of the expected data type's: its fields are
            # then the typed program's, with the expected arguments for the
            # type's parameters, read as the linked program's nodes, as every
            # type the verifier reads is (`_linked_type`), so a call a
            # field's predicate makes is known as the predicate's and is
            # obligated once, at its declaration (`_repeats_predicate_call`).
            if expr.name not in self._typed.constructors_of(base.name):
                return
            fields = self._typed.field_types_at(expr.name, base)
            if fields is None or len(fields) != len(expr.args):
                return
            for arg, field_type in zip(expr.args, fields):
                obligate(arg,
                         self._linked_type(field_type) or field_type,
                         "constructor field")
            return
        if not isinstance(expr, ast.FnCall):
            return
        # `map_insert(m, k, v)` places `k` in the map's KEY slot and `v` in
        # its VALUE slot, and `set_add(s, e)` places `e` in the set's
        # ELEMENT slot.  The target table cannot supply those types here:
        # generic unification resolves `K` and `V` against the `map_new()`
        # receiver and reports the erased base (`Int` for a `Map<String,
        # Pos>`), so a walk reading a target per node sees `Int` and
        # obligates nothing.  The declared type threaded down from the
        # position carries the refinement, so it is the one consulted.  A
        # chained insert's receiver builds the same container, so it carries
        # the same obligation, at the position's own site.
        call = carriers.constructing_call(expr)
        if call is None or base.name != call.type_name:
            return
        for stored, index, position in call.stores:
            obligate(expr.args[stored], args[index], position)
        if call.receiver is not None:
            obligate(expr.args[call.receiver], expected, site)

    # -----------------------------------------------------------------
    # #1480: the measure, obligated where the compiled code evaluates it
    # -----------------------------------------------------------------

    def _measure_components_at_entry(
        self, decl: ast.FnDecl, contract: ast.Decreases,
    ) -> list[ast.Expr]:
        """The measure components the compiled function evaluates at entry.

        Where the termination CHAIN guard is emitted, every component
        (`_compile_decreases_entry`).  Where it is declined — an `Exn` row
        or a component the backend cannot rank — none: the function
        evaluates no measure at all.  The verifier's
        `_decreases_chain_may_be_declined` answers the same question from
        the same two causes; where codegen declines for a reason that
        predicate cannot see (a component it cannot translate), this answer
        is the larger set, which obligates an evaluation that does not
        happen rather than missing one that does.
        """
        if not self._decreases_chain_may_be_declined(decl, contract):
            return list(contract.exprs)
        return []

    def _obligate_measure_at_tail_calls(
        self,
        decl: ast.FnDecl,
        contract: ast.Decreases,
        smt: SmtContext,
        slot_env: SlotEnv,
        assumptions: list[object],
    ) -> None:
        """Obligate the measure on each self-recursive tail call's arguments.

        A self-recursive tail call keeps its `return_call`, and the hop is
        checked AT THE SITE: the arguments are captured, the measure is
        evaluated over them and compared, and only then does control
        transfer (`_dec_self_tail_prefix`).  That evaluation runs before the
        callee's own `requires` is checked, so its premises are this call
        site's — the caller's assumptions and the path to the call — with the
        arguments substituted for the parameters, and never the callee's
        precondition.

        A NON-tail recursive call evaluates nothing at the site: the callee
        evaluates the measure on entry, after its own `requires`, which is
        the entry obligation.  Tail position is the one shared rule
        (:mod:`vera.tail_position`); a tail site codegen demotes to a plain
        call anyway (a postcondition to run, a guarded narrowing leaf) is
        still walked here, which can add no failure the entry obligation and
        that site's precondition do not already report: under a discharged
        precondition the site's facts imply the callee's, and the entry
        obligation holds under those.
        """
        if (not contract.exprs
                or self._decreases_chain_may_be_declined(decl, contract)):
            return
        # A call by the file's own path (`ma::f(...)` inside `module ma;`,
        # #1558) is the plain call of its target's link name in the linked
        # program (#1694), so no path names a tail call here.
        tail_ids = compute_tail_call_sites(decl, None)
        # Finding the sites re-reads the body — its conditions, its `let`
        # right-hand sides — and the arguments of a site are body code too.
        # Every call met there was obligated by the body walk, so what
        # these translations find is dropped; only the measure's own
        # evaluation is recorded here (#1480 review).  A site is a call to
        # the function's own name, the `return_call` target codegen checks
        # the measure at (`_dec_self_tail_prefix`): a call of its own link
        # name, which is how the linked program spells every call of it.

        def self_call(call: ast.FnCall | ast.ModuleCall) -> ast.FnDecl | None:
            if isinstance(call, ast.FnCall) and call.name == decl.name:
                return decl
            return None

        with smt.call_outcomes_discarded():
            sites = self._collect_recursive_calls(
                decl.body, smt, slot_env, self_call)
        for site in sites:
            if id(site.node) not in tail_ids:
                continue
            # A tail call stands in no clause and no closure, so every
            # condition held there is a premise of its rows.
            with self._held_at(smt, site.path_conds):
                with smt.call_outcomes_discarded():
                    callee_env = self._callee_env_at(decl, site, smt)
                # #1925: the measure is compared after the arguments,
                # before the call's precondition check and the call.
                with smt.at_measure(site.node):
                    self._walk_evaluated(
                        decl, list(contract.exprs), smt, callee_env,
                        assumptions,
                        EvaluatedAt("measure_call", call=site.node),
                    )

    @staticmethod
    @contextlib.contextmanager
    def _held_at(
        smt: SmtContext, conditions: Sequence[object],
    ) -> Iterator[None]:
        """Hold *conditions*, those of a recursive call's path, on
        ``smt._path_conditions`` in place of what is there, as the walk that
        found the call held them: what is translated in the block is guarded
        by them (`SmtContext._guard_fact`), and what is asked is asked under
        them."""
        held = list(smt._path_conditions)
        smt._path_conditions[:] = conditions
        try:
            yield
        finally:
            smt._path_conditions[:] = held

    def _callee_env_at(
        self, decl: ast.FnDecl, site: "RecursiveCall", smt: SmtContext,
    ) -> SlotEnv:
        """*decl*'s parameters bound to *site*'s arguments.

        Every parameter pushes SOMETHING, so the De Bruijn positions of its
        same-typed siblings stay aligned: an argument the SMT layer cannot
        translate binds a tracked opaque placeholder of the parameter's
        sort, and an operation over it falls to Tier 3 rather than reading
        another parameter's value.
        """
        env = SlotEnv()
        for param_te, arg in zip(decl.params, site.args):
            name = self._type_expr_to_slot_name(param_te, smt._alias_env)
            term = smt.translate_expr(arg, site.env)
            if term is None:
                term = self._opaque_value(smt, param_te, "tail_arg")
            env = env.push(name, term, known=smt.known_form(arg, site.env))
        return env

    def _opaque_value(
        self, smt: SmtContext, te: ast.TypeExpr, prefix: str,
    ) -> object:
        """A TRACKED fresh value of *te*'s sort, for a slot whose value the
        walk cannot know: a recursive call's argument the measure is
        evaluated over.

        A stand-in of the type's sort carrying what the type states
        (`SmtContext.fresh_stand_in`, #1696), counter-named rather than
        keyed by *te*: two call sites' arguments at one parameter are two
        values.  Tracked in `_opaque_shadows`, so an obligation whose
        operand is one falls to Tier 3 rather than taking the unconstrained
        value's countermodel as real.  A type with no SMT sort of its own
        still gets a value, an integer one, so the De Bruijn positions of
        the slots pushed after it stay aligned.
        """
        value = smt.fresh_stand_in(self._written_type(te), prefix)
        if value is None:
            value = smt.declare_int(smt._fresh_name(prefix))
        self._opaque_shadows.append(value)
        return value

    def _walk_evaluated(
        self,
        decl: ast.FnDecl,
        exprs: Sequence[ast.Expr],
        smt: SmtContext,
        env: SlotEnv,
        assumptions: list[object],
        at: EvaluatedAt,
    ) -> None:
        """Obligate every check the compiled code performs while evaluating
        *exprs* at *at* (#1480).

        The same three walks the body gets — the primitive operations of
        §6.4.3, the binding-site narrowings, and each call's precondition,
        which the SMT layer checks as it translates the call — so an
        expression is obligated the same way wherever it is evaluated.  The
        call obligations are drained here, while *at* is in force, so each
        is located and described at this evaluation point.
        """
        saved = self._evaluated_at
        self._evaluated_at = at
        # The construction memo is one evaluation's: the same expression is
        # evaluated again at another point (a measure on entry and at each
        # self-recursive tail call) over other values, and a component the
        # first evaluation recorded must still be decided in the second.
        # Two routes to one component within this evaluation share the
        # fresh memo, so each is still recorded once (#1943 review).
        saved_construction = self._construction_obligated
        self._construction_obligated = set()
        try:
            for expr in exprs:
                self._discharge_operation_rows(
                    decl, expr, smt, env, assumptions)
                self._walk_handled_effects = []
                with self._placeholders_tracked():
                    self._discharge_binding_rows(
                        decl, expr, smt, env, assumptions)
                smt.translate_expr(expr, env)
            self._record_call_obligations(decl, smt)
        finally:
            self._evaluated_at = saved
            self._construction_obligated = saved_construction

    def _record_call_obligations(
        self, decl: ast.FnDecl, smt: SmtContext,
    ) -> None:
        """Drain the call-site precondition outcomes the SMT layer has
        pending, and record each one — the ONE drain (#1480).

        The SMT layer checks a callee's precondition as it translates the
        call, and keeps the outcome until something reads it.  Phase A
        records an obligation only when the precondition was NOT discharged:
        a violation (E501) or a check it could not make (E532, a Tier-3
        demotion); a discharged one leaves no record.  The exception is a
        built-in's declared domain, which is checked inline at the call
        site rather than in a callee's prologue, so its discharge is
        recorded too (#1480).

        Run after every position that translates a call, because a pending
        outcome read later is attributed to the wrong position and a pending
        outcome never read is lost: until #1480 the violations were drained
        once, after the body, and a violation found in an `ensures` or a
        measure was checked and dropped.  Deduplicated against the stream,
        since one call site can be translated by more than one position.

        A call written inside a refinement predicate is skipped outside that
        predicate's own declaration check: the predicate is obligated once,
        at its declaration, and a use site that translates it — a refined
        parameter's assumption, a narrowing's goal — is repeating that
        obligation.
        """
        # The discharges first, while the failures are still pending: the
        # SMT layer leaves out a discharged site that ALSO failed under
        # another translation, and it can only see that before they drain.
        discharges = smt.drain_call_discharges()
        for v in smt.drain_call_violations():
            if self._repeats_predicate_call(v.call_node):
                continue
            if self._call_pre_recorded(
                    decl, v.precondition, v.call_node, failures_only=True):
                continue
            if self._call_pre_rows(v.precondition, v.call_node) == []:
                # #1836: a refuted precondition at a call the table lists no
                # row of this function at is no obligation here either (a
                # call in an `assume` condition, which is never compiled):
                # no record, and no E501 with no record beside it.
                continue
            self._record_obligation(
                decl.name, "call_pre", v.precondition, "violated",
                error_code="E501",
                counterexample=v.counterexample,
                span_node=v.call_node,
            )
            self._report_call_violation(
                decl, v.callee_name, v.call_node,
                v.precondition, v.counterexample, clause=v.clause,
                refuted=v.refuted,
                lookup=smt._fn_lookup,
            )
        for ok in discharges:
            if self._repeats_predicate_call(ok.call_node):
                continue
            if self._call_pre_recorded(decl, ok.precondition, ok.call_node):
                continue
            if self._call_pre_rows(ok.precondition, ok.call_node) == []:
                # #1836: a discharged precondition at a call the table lists
                # no row of this function at is no obligation here (a call
                # in a callee's contract, translated at this call site).
                continue
            self._record_obligation(
                decl.name, "call_pre", ok.precondition, "verified",
                span_node=ok.call_node,
            )
        self._report_call_demotions(decl, smt)

    def _repeats_predicate_call(self, call_node: ast.Node) -> bool:
        """Whether *call_node* sits in a refinement predicate that is not the
        one under its declaration check — see `_record_call_obligations`."""
        at = self._evaluated_at
        if at is not None and at.position == "predicate":
            return False
        return id(call_node) in self._predicate_call_ids

    def _call_pre_recorded(
        self,
        decl: ast.FnDecl,
        precondition: ast.Contract,
        call_node: ast.Node,
        *,
        failures_only: bool = False,
    ) -> bool:
        """Whether this function already recorded a `call_pre` for this
        precondition at this call site — at the site the record WOULD be
        located at, which under a tail-call evaluation is the call.

        The drains run after several positions and each DRAINS its list, so
        no key applied within one list can see across two, and a call
        translated a second time by a later position arrives looking like a
        new one.  Measured before this was keyed: one `call_pre` recorded
        twice at one span with its E532 warning shown twice, which
        double-counts in `tier3_runtime` and puts two identical warnings on
        one line (#1459).

        The answer is read from the obligation buffer rather than a side
        memo, because it has to be a property of the stream actually being
        built: a memo that outlives the buffer it was built against
        suppresses a recording that then never happens, which is the trap
        the speculative passes reset `_construction_obligated` for.  It also
        gives the per-instance behaviour for free — `_verify_fn` swaps in a
        fresh buffer per monomorphic instance, so two instances of one call
        site each find an empty stream and each record their own, and a
        status that differs between them survives.

        The precondition is matched by IDENTITY, through the table
        `_record_obligation` fills for each `call_pre` it records, not by
        its text (#1480): a tail call's site carries both the recursive
        call's own precondition and those of any call in the measure it
        evaluates there, and two callees can spell the same condition —
        matched by text, the second obligation was taken for the first and
        never recorded.

        *failures_only* asks about undischarged records alone, and is what a
        violation or a demotion asks: a discharge a DIFFERENT translation of
        the site recorded must never hide one, so the worse outcome is
        always in the stream.
        """
        site = self._evaluation_site(call_node)
        span = _site_span(site)
        line = span.line if span else 0
        column = span.column if span else 0
        return any(
            o.kind == "call_pre"
            and o.fn_name == decl.name
            and self._call_pre_contract_of(o) is precondition
            and not (failures_only and o.status == "verified")
            and o.line == line
            and o.column == column
            and o.file == self._current_file
            for o in self.obligations
        )

    def _decreases_verdict(
        self, decl: ast.FnDecl, contract: ast.Decreases, smt: SmtContext,
        slot_env: SlotEnv, group_decls: dict[str, ast.FnDecl],
    ) -> Literal["verified", "ended", "undecided"]:
        """:meth:`_verify_decreases`, whose queries are about *contract*."""
        with self._about("decreases", contract):
            return self._verify_decreases(
                decl, contract, smt, slot_env, group_decls)

    def _verify_decreases(
        self,
        decl: ast.FnDecl,
        contract: ast.Decreases,
        smt: SmtContext,
        slot_env: SlotEnv,
        group_decls: dict[str, ast.FnDecl],
    ) -> Literal["verified", "ended", "undecided"]:
        """Attempt to verify a decreases clause.

        ``verified`` if the measure strictly decreases at every recursive
        call site (including mutual recursion via where-block siblings)
        while remaining non-negative; ``ended`` if it does, but at some site
        only from a fact whose last point is past (#2074); ``undecided`` if
        verification fails or the measure cannot be translated.
        """
        if not contract.exprs:  # pragma: no cover
            return "undecided"

        # Only support single-expression decreases for now
        measure_expr = contract.exprs[0]
        z3_initial = smt.translate_expr(measure_expr, slot_env)
        if z3_initial is None:  # pragma: no cover
            return "undecided"

        # Collect all recursive call sites (self + mutual) with path conds.
        # Which calls stay on the cycle is settled before the walk, and not
        # by it: see `_decreases_expected`.
        expected = self._decreases_expected(decl, group_decls)

        def match(call: ast.FnCall | ast.ModuleCall) -> ast.FnDecl | None:
            return expected.get(id(call))

        calls = self._collect_recursive_calls(
            decl.body, smt, slot_env, match,
        )
        if not calls:
            # No recursive calls found → can't verify
            return "undecided"
        # #1520: every call on the cycle has to be one the walk compared
        # with the measure.  A call the walk cannot reach would otherwise be
        # missing from the proof while the runtime guard still meets it,
        # which is the false Tier 1 this closes — for a monomorphized clone
        # as much as for the declaration the graph holds (#1524 review: a
        # generic's clone had no such check, so a call in a position the
        # walk skipped was proved away).
        if not set(expected) <= {id(c[4]) for c in calls}:
            return "undecided"

        import z3 as z3mod

        # For each call site, verify the measure decreases
        ended = False
        for site in calls:
            callee_decl = site.callee

            # Build callee's slot env from actual arguments
            callee_env = SlotEnv()
            param_type_exprs = list(callee_decl.params)
            if len(site.args) != len(param_type_exprs):  # pragma: no cover
                return "undecided"
            for param_te, arg_expr in zip(param_type_exprs, site.args):
                with self._held_at(smt, site.path_conds):
                    z3_arg = smt.translate_expr(arg_expr, site.env)
                if z3_arg is None:  # pragma: no cover
                    return "undecided"
                # #1208: `smt._alias_env` IS the scope `_verify_fn` built for
                # this function (its module's env, forall-narrowed) — a
                # decreases group is same-module and non-generic by
                # construction, so the sibling's parameters render there too.
                type_name = self._type_expr_to_slot_name(
                    param_te, smt._alias_env)
                callee_env = callee_env.push(
                    type_name, z3_arg,
                    known=smt.known_form(arg_expr, site.env))

            # The callee's own measure, which on a self call is this one
            callee_measure = callee_decl.decreases
            if callee_measure is None:
                return "undecided"  # sibling has no decreases clause
            callee_measure_expr = callee_measure.exprs[0]

            # Translate the callee's measure in callee's env
            with self._held_at(smt, site.path_conds):
                z3_callee_measure = smt.translate_expr(
                    callee_measure_expr, callee_env,
                )
            if z3_callee_measure is None:  # pragma: no cover
                return "undecided"
            if z3_callee_measure.sort() != z3_initial.sort():
                # #1520: two functions on one cycle whose measures have
                # different types have no common order to decrease in.
                return "undecided"

            # Verify: the measure strictly decreases on the call's path
            if isinstance(z3_initial.sort(), z3mod.DatatypeSortRef):
                rank_fn = smt.get_rank_fn(z3_initial.sort())
                if rank_fn is None:  # pragma: no cover
                    return "undecided"
                decrease_cond = z3mod.And(
                    rank_fn(z3_callee_measure) < rank_fn(z3_initial),
                    rank_fn(z3_callee_measure) >= 0,
                )
            else:
                decrease_cond = z3mod.And(
                    z3_callee_measure < z3_initial,
                    z3_callee_measure >= 0,
                )

            # #1925: the measure is compared before the call is made, so
            # with the facts learned before the call, not the call's own.
            with (self._held_at(smt, site.path_conds[site.around:]),
                  smt.at_row(site.node, inclusive=False)):
                result = smt.check_valid(decrease_cond, [])
            if result.status == "ended":
                ended = True
            elif result.status != "verified":
                return "undecided"

        return "ended" if ended else "verified"

    def _collect_recursive_calls(
        self,
        expr: ast.Expr,
        smt: SmtContext,
        slot_env: SlotEnv,
        match: Callable[[ast.FnCall | ast.ModuleCall], ast.FnDecl | None],
    ) -> list[RecursiveCall]:
        """Walk the AST to find the calls *match* resolves to a declaration:
        a cycle member for the termination proof, the function itself for
        the measure a self-recursive tail call evaluates (#1480).  A call
        names its target by its link name, however it was written (#1694).

        Returns one :class:`RecursiveCall` per site, carrying the declaration
        *match* named and the call node itself, so a consumer can ask where
        the call stands (tail position, #1480).
        """
        results: list[RecursiveCall] = []
        self._walk_for_calls(match, expr, results, smt, slot_env)
        return results

    def _decreases_expected(
        self, decl: ast.FnDecl, group_decls: dict[str, ast.FnDecl],
    ) -> dict[int, ast.FnDecl]:
        """The calls in *decl*'s body that stay on its cycle, by call node.

        Each maps to the declaration it calls, whose measure the call is
        compared against.  For a declaration the call graph holds, these are
        the graph's own cycle sites (#1520).  A monomorphized clone is a copy
        the graph never saw, so its calls are every computation call that
        names a member of *group_decls*, the clone's `where` group, which
        `_decreases_group` has checked holds the original's whole cycle.

        Both come from :func:`vera.callgraph.iter_calls`, a generic walk
        over every field, and never from `_walk_for_calls`, the walk the
        measure is compared on.  That independence is the point: a position
        the measure walk does not read shows up as an expected call it did
        not compare, so `_verify_decreases` withholds the proof instead of
        proving the calls it happened to reach.
        """
        if self._graph_decl(decl) is decl:
            return {
                id(site.call): site.callee
                for site in self._graph_of[id(decl)].cycle_sites(decl)
            }
        return {
            id(call): group_decls[call.name]
            for call in computation_calls(decl.body)
            if call.name in group_decls
        }

    def _register_call_graphs(self, program: ast.Program) -> None:
        """Build the call graph of *program* and of every module it reads,
        each told the path its own file is qualified by (#1558)."""
        graphs = [CallGraph(tld.decl for tld in program.declarations)]
        for mod in self._resolved_modules:
            graphs.append(CallGraph(
                tld.decl for tld in mod.program.declarations))
        self._graph_of: dict[int, CallGraph] = {}
        self._graph_by_name: dict[str, list[ast.FnDecl]] = {}
        # Each graph by the module path its declarations belong to, the
        # entry program's by None, as `_origin_module_for_generic` answers.
        self._graph_by_path: dict[tuple[str, ...] | None, CallGraph] = {
            None: graphs[0],
        }
        for mod, graph in zip(self._resolved_modules, graphs[1:],
                              strict=True):
            self._graph_by_path.setdefault(mod.path, graph)
        for graph in graphs:
            for fn in graph.fns:
                self._graph_of[id(fn)] = graph
                self._graph_by_name.setdefault(fn.name, []).append(fn)

    def _graph_decl(self, decl: ast.FnDecl) -> ast.FnDecl | None:
        """The call graph's own declaration for *decl*.

        *decl* itself when the graph holds it.  A monomorphized clone is a
        new node: a generic's clone, and each `where` helper copied with it,
        maps to the declaration it was copied from (#1569), whatever name it
        is verified under.  A clone with no record of its source keeps its
        source name, so it maps to the one declaration of that name; a name
        two declarations share maps to nothing, and the caller then claims
        nothing about the measure.
        """
        graph_of = getattr(self, "_graph_of", None)
        if graph_of is None:
            return None
        if id(decl) in graph_of:
            return decl
        source = self._clone_source.get(id(decl))
        if source is not None:
            return source
        same = self._graph_by_name.get(decl.name, [])
        return same[0] if len(same) == 1 else None

    def _graph_source(
        self, decl: ast.FnDecl, origin: tuple[str, ...] | None,
    ) -> ast.FnDecl | None:
        """The call graph's declaration of the generic *decl* (#1569).

        *decl* itself when the graph holds it.  A generic imported from
        module *origin* reaches the verifier as a copy of the module's
        declaration, its calls renamed onto their discovery keys, and a
        generic `where` helper under a plain function is renamed too, to
        the chain that names it.  So it is found in that module's graph by
        its source span, which a copy keeps and no two declarations of one
        file share.  None when no declaration there has it: the caller then
        falls back to the clone's name, and claims no proof when that finds
        nothing.
        """
        graph_of = getattr(self, "_graph_of", None)
        if graph_of is None:
            return None
        if id(decl) in graph_of:
            return decl
        graph = self._graph_by_path.get(origin) if origin is not None else None
        if graph is None or decl.span is None:
            return None
        same = [fn for fn in graph.fns if fn.span == decl.span]
        return same[0] if len(same) == 1 else None

    def _record_clone_sources(
        self, clone: ast.FnDecl, source: ast.FnDecl | None,
    ) -> list[int]:
        """Record *source* as *clone*'s declaration, and each `where` helper
        copied with *clone* against its own (PR #1579 review).

        A helper is found in *source*'s graph by its source span, which the
        copy keeps.  Returns the ids recorded, for the caller to drop when
        the clone's verification ends.
        """
        if source is None:
            return []
        graph = self._graph_of[id(source)]
        by_span: dict[object, list[ast.FnDecl]] = {}
        for fn in graph.fns:
            by_span.setdefault(fn.span, []).append(fn)
        recorded: list[int] = []

        def record(copy: ast.FnDecl, original: ast.FnDecl) -> None:
            self._clone_source[id(copy)] = original
            recorded.append(id(copy))
            for helper in copy.where_fns or ():
                same = by_span.get(helper.span, [])
                if helper.span is not None and len(same) == 1:
                    record(helper, same[0])

        record(clone, source)
        return recorded

    def _member_source(self, decl: ast.FnDecl) -> ast.FnDecl | None:
        """The call graph's declaration *decl* is, or is a copy of; None
        when neither the graph nor a clone's record has it.  Never found by
        name (PR #1579 review)."""
        if id(decl) in self._graph_of:
            return decl
        return self._clone_source.get(id(decl))

    def _source_name(self, decl: ast.FnDecl) -> str:
        """The name *decl* is declared under in the source (#1569)."""
        source = self._clone_source.get(id(decl))
        return decl.name if source is None else source.name

    def _decreases_cycle(self, decl: ast.FnDecl) -> list[ast.FnDecl] | None:
        """The declarations on *decl*'s call cycle, or None if unplaceable."""
        orig = self._graph_decl(decl)
        if orig is None:
            return None
        return self._graph_of[id(orig)].cycle(orig)

    def _decreases_group(
        self, decl: ast.FnDecl, parent_where_group: ast.FnDecl | None,
    ) -> dict[str, ast.FnDecl] | None:
        """What `_verify_decreases` matches *decl*'s cycle calls against.

        A declaration the call graph holds needs nothing here: its calls
        are matched by SITE against the graph's cycle (#1520), so the dict
        is empty.  A monomorphized clone is a copy the graph never saw, and
        keeps the by-name `where` group it has always used, whose members
        are clones too, but only while the original's cycle lies inside
        that group.  A cycle through any other declaration cannot be read
        from the clone, so the answer is None: no proof is claimed and the
        obligation stays with the runtime guard.
        """
        cycle = self._decreases_cycle(decl)
        if cycle is None:
            return None
        if self._graph_decl(decl) is decl:
            return {}
        where_group: dict[str, ast.FnDecl] = {decl.name: decl}
        if decl.where_fns:
            for wfn in decl.where_fns:
                where_group[wfn.name] = wfn
        elif parent_where_group is not None:
            where_group[parent_where_group.name] = parent_where_group
            for wfn in parent_where_group.where_fns or ():
                where_group[wfn.name] = wfn
        # A member is matched by declaration, never by name: a clone verified
        # through an importer is named by its discovery key (#1569), and a
        # top-level function can share a `where` helper's name, so a cycle
        # through it would pass a name check while its call, rerouted onto
        # its own discovery key, is counted by nothing (PR #1579 review).
        sources = [self._member_source(w) for w in where_group.values()]
        member_ids = {id(src) for src in sources if src is not None}
        if any(id(m) not in member_ids for m in cycle):
            return None
        names = {self._source_name(w) for w in where_group.values()}
        # A renamed clone's calls to its generic are renamed with it.  A call
        # still under a source name the group no longer holds would be left
        # out of the expected set, which is read by the group's names, and
        # the proof would rest on the other edges (PR #1579 review).
        renamed = names - set(where_group)
        if renamed and any(
                call.name in renamed
                for call in computation_calls(decl.body)):
            return None
        return where_group

    def _walk_for_calls(
        self,
        match: Callable[[ast.FnCall | ast.ModuleCall], ast.FnDecl | None],
        expr: ast.Expr,
        results: list[RecursiveCall],
        smt: SmtContext,
        slot_env: SlotEnv,
    ) -> None:
        """Walk *expr*, holding its path conditions and tracking slot env.

        The `decreases` walk: it records each call *match* puts on the cycle
        with the path conditions and slot env its arguments are read in, the
        conditions being those the context holds when the walk is there.
        `_verify_decreases` holds what it records to the call graph's own
        enumeration (`_decreases_expected`), so a position missing here
        withholds a proof rather than making one; a position walked with the
        wrong env is the failure that check cannot see.  `vera.fold.contexts`
        reaches every position, and `_calls_step` says which path each is
        read in.
        """
        start = _Path([], slot_env)
        for node, path in fold.contexts(expr, self._calls_step(smt), start):
            if isinstance(node, (ast.FnCall, ast.ModuleCall)):
                callee = match(node)
                if callee is not None:
                    results.append(RecursiveCall(
                        callee, node.args, list(smt._path_conditions),
                        path.env, node, path.around,
                    ))

    def _calls_step(self, smt: SmtContext) -> fold.Step[_Path]:
        """The `decreases` walk's context transitions, by class: every
        other node reads its children on its own path."""
        transitions: dict[type[ast.Node], Callable[
            [Any, _Path, SmtContext], Iterator[tuple[ast.Node, _Path]]]] = {
            ast.IfExpr: _path_if,
            ast.Block: self._calls_block,
            ast.BinaryExpr: _path_binary,
            ast.MatchExpr: self._calls_match,
            ast.HandleExpr: _path_handle,
            ast.AnonFn: _path_closure,
        }

        def step(node: ast.Node, path: _Path) -> Iterator[tuple[ast.Node, _Path]] | None:
            transition = transitions.get(type(node))
            return None if transition is None else transition(node, path, smt)

        return step

    def _calls_block(
        self, block: ast.Block, path: _Path, smt: SmtContext,
    ) -> Iterator[tuple[ast.Node, _Path]]:
        # Every binder the block crosses is pushed, so a later call's
        # argument is read in the scope it is written in: its consumers
        # record from it (#1480 review).
        # #804's assume half, as the body walk has it: a bare `assert`
        # or `assume` holds for the rest of its block, so its predicate
        # is a path fact of every later statement and of the tail.  A
        # tail call's measure lost it, and was refused E502 after an
        # `assert` that makes it hold (#1480 review).  Held on the path
        # conditions to the block's end, as the operation walk holds it.
        cur_env = path.env
        pc_depth = len(smt._path_conditions)
        for stmt in block.statements:
            # Each statement is read on the path so far: a `let`'s or a
            # destructure's value before its binders are pushed, and a
            # statement-position expression, so `decreases` sees a
            # discarded recursive call
            # (test_decreases_resolves_via_stmt_position_recursive_call).
            yield stmt, path._replace(env=cur_env)
            if isinstance(stmt, ast.LetStmt):
                # #1492, #1480: a binding the SMT layer cannot translate
                # is still pushed, not skipped as this walk once did.
                # The calls it finds are not only looked at: their
                # arguments are translated in this env to compare the
                # measure, and to obligate the measure a tail call
                # evaluates.  Leaving an untranslatable binding out of
                # the env shifted every later slot of its type onto an
                # outer one, so `f(@Nat.0 - 1)` after such a `let` read
                # the PARAMETER, proved a decrease the run then broke,
                # and the guard trapped a program verified at Tier 1.  A
                # fresh value keeps the De Bruijn positions aligned and
                # carries only its declared type's invariant, which the
                # value has; tracked, an obligation over it falls to
                # Tier 3 rather than being refused on its unconstrained
                # value.  FRESH_VAR, not OPAQUE_SHADOW: over a same-typed
                # outer, the shadow is a bare const of the outer's sort,
                # and a `@Nat` binding lost the `>= 0` its termination
                # proof needs (#1480 review).
                with self._placeholders_tracked():
                    bound = self._apply_let_binding(
                        stmt, smt, cur_env,
                        policy=BlockBindingPolicy.FRESH_VAR,
                    )
                if bound is not None:  # FRESH_VAR never halts
                    cur_env = bound
            elif isinstance(stmt, ast.LetDestruct):
                # #1492: a destructure's right-hand side is evaluated like
                # any other, and it was skipped, so a recursive call there
                # was never compared with the measure.  Its binders become
                # opaque values, so a later call whose arguments read one
                # can only fail to prove, never prove from a stale outer.
                cur_env = self._shadow_destructured_slots(stmt, smt, cur_env)
            fact = self._assumed_block_fact(stmt, smt, cur_env)
            if fact is not None:
                smt._path_conditions.append(fact)
        yield block.expr, path._replace(env=cur_env)
        del smt._path_conditions[pc_depth:]

    def _calls_match(
        self, expr: ast.MatchExpr, path: _Path, smt: SmtContext,
    ) -> Iterator[tuple[ast.Node, _Path]]:
        yield expr.scrutinee, path
        scrutinee_z3 = smt.translate_expr(expr.scrutinee, path.env)
        for index, match_arm in enumerate(expr.arms):
            # #1403: through the one arm-context derivation, which is
            # what stopped this walk reading an arm against the
            # enclosing env.
            arm = self._enter_match_arm(
                expr.scrutinee, scrutinee_z3, match_arm.pattern,
                smt, path.env,
                earlier=[a.pattern for a in expr.arms[:index]],
                body=match_arm.body,
            )
            with smt.branch(arm.condition):
                # The arm's facts are premises of the measure goal, held
                # beside the discriminant as the translation holds them.
                pc_depth = len(smt._path_conditions)
                smt._path_conditions.extend(arm.facts)
                yield match_arm, path._replace(env=arm.env)
                del smt._path_conditions[pc_depth:]

    def _assumed_block_fact(
        self, stmt: ast.Stmt, smt: SmtContext, slot_env: SlotEnv,
    ) -> object | None:
        """#804 (assume-half of the WP rule): the SMT fact a bare statement
        contributes to SUBSEQUENT obligations in its block.

        A ``assert(P);`` (spec §6.4.1 ``assert(P) | P && WP(rest)``) or
        ``assume(P);`` (``assume(P) | P ==> WP(rest)``) makes ``P`` hold for
        everything after it: the §11.14.1 runtime trap (assert) / the
        programmer's warranty (assume) guarantees execution only proceeds past
        the statement when ``P`` holds, so ``P`` is sound to assume downstream
        *regardless of the assert's own tier* (a tier-3 assert still guards its
        successors via the runtime check).  Returns the translated ``P``, or
        ``None`` when the statement is not a bare assert/assume or its predicate
        is untranslatable — in which case no fact is added (sound; the later
        obligation simply keeps its own tier).
        """
        if isinstance(stmt, ast.ExprStmt) and isinstance(
            stmt.expr, (ast.AssertExpr, ast.AssumeExpr)
        ):
            fact = smt.translate_expr(stmt.expr.expr, slot_env)
            if fact is not None and isinstance(stmt.expr, ast.AssumeExpr):
                smt.note_assumed()
            return fact
        return None

    def _collect_top_level_assert_facts(
        self, body: ast.Expr, smt: SmtContext, slot_env: SlotEnv,
        *, assume_sink: list[object] | None = None,
    ) -> list[object]:
        """#804: predicates of UNCONDITIONAL top-level assert/assume statements.

        A top-level (not under any ``if`` / ``match``) ``assert(P)`` /
        ``assume(P)`` holds whenever the body returns — the §11.14.1 runtime
        trap / the assume warranty guarantees it — so ``P`` is sound to assume
        for the postcondition and a refined return, both evaluated after the
        body.  Walks only the body's outermost block, threading top-level
        ``let``\\ s through the env so an assert that mentions a let-bound slot
        still translates.  Conservatively stops at the first untranslatable
        ``let`` / any destructure (the env is then uncertain — a later assert
        could read a stale shadow) and never descends into ``if`` / ``match``
        (those asserts are conditional, not guaranteed at return).

        *assume_sink*, when given, receives the ``assume`` half of the SAME
        facts — the identical term objects, not a re-derivation — for #1451's
        author-premise layer.  An ``assume`` is taken on trust and is
        therefore a premise, while an ``assert`` is an obligation the verifier
        discharges and reports on its own (a contradictory one is already the
        E507 the assert rule gives it).

        Partitioning one walk rather than walking twice is load-bearing, and a
        second walk was measured getting it wrong (#1457 review, High 1).
        Translating a predicate has EFFECTS: a call inside it mints a fresh
        call constant, constrained only by the guarded implication the walk
        adds to the base context at the same time.  So a second walk over
        `assume(g(@Int.0) < 0)` produced a fact about `_call_g_5` while every
        obligation had been discharged under the first walk's `_call_g_4`, and
        the consistency check answered `sat` about a premise set no obligation
        ran under — leaving `ensures(@Int.result == 42)` VERIFIED over a body
        returning `0`, the very shape #1451 exists to stop.  The same applies
        to every preceding top-level ``let``, whose RHS the second walk also
        re-translated.

        The walk also records the first ``assume`` statement in
        ``_first_assume_node``, so the demotion can point at the line the
        contradiction came from rather than at a `requires` that may be
        blameless.
        """
        self._first_assume_node = None
        facts: list[object] = []
        if not isinstance(body, ast.Block):
            return facts
        cur_env = slot_env
        for stmt in body.statements:
            if isinstance(stmt, ast.LetStmt):
                bound = self._apply_let_binding(
                    stmt, smt, cur_env,
                    policy=BlockBindingPolicy.HALT,
                )
                if bound is None:
                    break  # env now uncertain — stop (soundness)
                cur_env = bound
            elif isinstance(stmt, ast.LetDestruct):
                break  # don't track destructure env here — conservative
            else:
                is_assume = isinstance(stmt, ast.ExprStmt) and isinstance(
                    stmt.expr, ast.AssumeExpr,
                )
                fact = self._assumed_block_fact(stmt, smt, cur_env)
                if fact is not None:
                    facts.append(fact)
                    if is_assume:
                        if assume_sink is not None:
                            assume_sink.append(fact)
                        if self._first_assume_node is None:
                            self._first_assume_node = cast(
                                "ast.ExprStmt", stmt,
                            ).expr
        return facts

    def _obligate_call_site(
        self,
        call: CallNode,
        smt: SmtContext,
        slot_env: SlotEnv,
        assumptions: list[object],
    ) -> None:
        """Obligate *call*'s precondition under the walk's facts (#1480
        review).

        The walk's assumptions are pushed as path conditions for the check,
        because the SMT layer's call-site check reads its facts from the
        solver and `_path_conditions`: at a `requires` clause they are the
        prefix, which is on neither otherwise.  The outcome is pending until
        the position's drain, `_record_call_obligations`, records it.
        """
        with smt.at_row(call, inclusive=False):  # #1925
            depth = len(smt._path_conditions)
            smt._path_conditions.extend(assumptions)
            try:
                smt.check_call_site(call, slot_env)
            finally:
                del smt._path_conditions[depth:]

    def _discharge_operation_rows(
        self,
        decl: ast.FnDecl,
        expr: ast.Expr,
        smt: SmtContext,
        slot_env: SlotEnv,
        assumptions: list[object],
    ) -> None:
        """Discharge the operation rows of *expr*: the first of the two
        passes of the one traversal that discharges a position's rows
        (#1836), each by `vera.fold.contexts` with the same context record
        (`_Path`), each discharging a node only where the table lists a row.
        The two passes stay two because they bind a block's `let` slot
        differently: this one an untranslated value as a tracked opaque
        shadow (`BlockBindingPolicy.OPAQUE_SHADOW`, so an operand over it is
        never refuted on an unconstrained value), the binding pass a fresh
        value of the declared type (`FRESH_VAR`, which keeps the `>= 0` a
        `@Nat` binding's narrowing reads).  One pass would choose one policy
        for both, and move a verdict either way.

        The verifier-side half of spec §6.4.3 "Primitive Operation
        Safety": an operation that traps for some operand values carries
        a Tier-1 proof obligation discharged from preconditions and path
        conditions.  This walker handles the operand-value-dependent ops
        whose obligation is rooted *on the operation node* itself:

        * ``@Nat - @Nat``     → ``lhs >= rhs``  (underflow, #520; E502)
        * ``a / b``, ``a % b`` (Int/Nat) → ``b != 0``  (#680; E526)

        (Binding-site `@Int`→`@Nat` narrowing is the *other* primitive
        obligation, walked separately by
        :py:meth:`_discharge_binding_rows`.)

        `vera.fold.contexts` reaches every position.  The classes whose arm
        does more than read its children on its own path are steps in
        `_operation_step`, each running its obligations where the
        recursive walk ran them, between the children it walks.  Path
        conditions are tracked via ``smt._path_conditions`` (pushed/popped
        on if/match branches), so :py:meth:`SmtContext.check_valid` picks
        them up automatically when discharging each obligation; a path's
        facts are the ``assumptions`` list each obligation is handed.
        """
        start = _Path(assumptions, slot_env)
        for _node, _path in fold.contexts(
                expr, self._operation_step(decl, smt), start):
            pass

    def _operation_step(
        self, decl: ast.FnDecl, smt: SmtContext,
    ) -> fold.Step[_Path]:
        """The §6.4.3 walk's arms, by class.

        Every other class reads its children on its own path: a
        constructor's arguments, a unary operand, an
        array literal's elements, a quantifier's domain and predicate, and
        the leaves (literals, slot refs, `@T.result`, a nullary
        constructor, and `old` / `new`, which the walk meets in an
        `ensures` clause and which hold no expression).

        ADT constructors (e.g. `Some(@Nat.0 - @Nat.1)`) carry
        arguments that can host the same subtraction shape.  The
        constructor's *result* type is the ADT, not @Nat — so
        `_is_nat_typed` doesn't need a branch here — but the args
        themselves still need walking.

        Qualified calls (e.g. `Map.get(...)`) — like FnCall and
        ModuleCall, args can hold subtraction sites we must
        check.  An operation the library defines owes its
        definition's `requires` as well (#1502).

        An array-literal element can host a trapping op
        (`[@Int.0 / @Int.1, ...]`, `[arr[@Nat.0], ...]`).  Elements
        share the enclosing scope, so recurse into each (#680 review).

        #779: the quantifier DOMAIN evaluates in the enclosing scope,
        so it walks with the enclosing env at full precision (a
        divisor there can prove Tier-1 from the function's requires).
        The predicate is an AnonFn — the fresh-scope case
        (`_path_closure`).

        """
        arms: dict[type[ast.Node], Callable[
            [ast.FnDecl, Any, _Path, SmtContext],
            Iterator[tuple[ast.Node, _Path]]]] = {
            ast.FnCall: self._operation_fn_call,
            ast.QualifiedCall: self._operation_qualified_call,
            ast.IfExpr: lambda decl, e, path, smt: _path_if(e, path, smt),
            ast.Block: self._operation_block,
            ast.BinaryExpr: self._operation_binary,
            ast.UnaryExpr: self._operation_unary,
            ast.MatchExpr: self._operation_match,
            ast.IndexExpr: self._operation_index,
            ast.AssertExpr: self._operation_assert,
            ast.AssumeExpr: self._operation_assume,
            ast.InterpolatedString: self._operation_interpolation,
            ast.HandleExpr: lambda decl, e, path, smt: _path_handle(e, path, smt),
            ast.AnonFn: lambda decl, e, path, smt: _path_closure(e, path, smt),
        }

        def step(node: ast.Node, path: _Path) -> Iterator[tuple[ast.Node, _Path]] | None:
            arm = arms.get(type(node))
            return None if arm is None else arm(decl, node, path, smt)

        return step

    def _operation_fn_call(
        self, decl: ast.FnDecl, expr: ast.FnCall, path: _Path, smt: SmtContext,
    ) -> Iterator[tuple[ast.Node, _Path]]:
        for arg in expr.args:
            yield arg, path
        # #1480 review: the call's own precondition — a user callee's
        # `requires` or a built-in's declared domain — obligated HERE,
        # where the walk reaches it, not only where translation does.
        self._obligate_call_site(expr, smt, path.env, path.facts)
        # #807: float_to_int(x) is a partial op — NaN / ±Inf /
        # out-of-i64-range trap, as codegen's `float_conversion` check
        # (#1479) — so it carries a domain obligation just like
        # div-by-zero (#801) and overflow (#798).
        # #1480: `floor`, `ceil` and `round` make the same check after a
        # rounding step; neither carried anything.
        # #1836: each discharged where the table lists its row.
        if len(expr.args) == 1 and self._is_builtin_call(expr.name):
            if expr.name in _FLOAT_CONVERSIONS:
                if self._rows_taking(expr, "float_to_int_domain"):
                    self._check_float_to_int_domain_obligation(
                        decl, expr, expr.args[0], expr.name, smt, path.env,
                    )
            elif expr.name == "abs" and self._rows_taking(expr, "int_overflow"):
                # `abs(-2^63)` is 2^63, which no `@Nat` holds (spec
                # §2.2): the result's range is the overflow obligation
                # every `+`/`-`/`*` carries, and codegen's `abs` traps
                # where it fails (#798).
                self._check_overflow_obligation(
                    decl, expr, smt, path.env, path.facts,
                )

    def _operation_qualified_call(
        self, decl: ast.FnDecl, expr: ast.QualifiedCall, path: _Path, smt: SmtContext,
    ) -> Iterator[tuple[ast.Node, _Path]]:
        for arg in expr.args:
            yield arg, path
        # #1502: an operation the library defines owes its definition's
        # `requires`, as a call of any function does (spec §6.4.2).
        self._obligate_call_site(expr, smt, path.env, path.facts)

    def _operation_block(
        self, decl: ast.FnDecl, expr: ast.Block, path: _Path, smt: SmtContext,
    ) -> Iterator[tuple[ast.Node, _Path]]:
        cur_env = path.env
        pc_depth = len(smt._path_conditions)  # #804 restore point (see below)
        for stmt in expr.statements:
            # Each statement is read in the env so far: a `let`'s or a
            # destructure's value before its binders are pushed, and a
            # statement-position expression too.
            # Walk a statement-position expression for @Nat subtraction
            # obligations (test_unsafe_sub_stmt_position_obligated).
            yield stmt, _Path(path.facts, cur_env)
            if isinstance(stmt, ast.LetStmt):
                bound = self._apply_let_binding(
                    stmt, smt, cur_env,
                    policy=BlockBindingPolicy.OPAQUE_SHADOW,
                )
                if bound is not None:  # OPAQUE_SHADOW never halts
                    cur_env = bound
            elif isinstance(stmt, ast.LetDestruct):
                # #680 review: a `let Ctor<...> = <value>` destructure can
                # host a trapping op in its *value* (`Tuple(@Int.0 /
                # @Int.1, ...)`), so walk it first.  Then rebind each
                # destructured slot so a later op resolves to the
                # destructured value, not a stale same-type outer binding.
                #
                # A literal-constructor source (`Tuple(10, 6)`) pairs each
                # binding with a translatable sub-expression: project the
                # real term for Tier-1 precision (`_ / @Int.1` discharges
                # `10 != 0` instead of falling to Tier-3), mirroring the
                # @Nat-binding walker (PR #778 review).  A non-literal /
                # untranslatable component falls back to a *tracked opaque
                # shadow* (not a bare fresh var, which carries no `!= 0`
                # and false-fired E526 — the 77d90fb regression): a later
                # div/sub operand that IS the shadow routes to Tier-3.
                # Literal components are translated in the pre-destructure
                # env and applied after the loop, avoiding same-type
                # self-shadowing.
                lit_args: tuple[ast.Expr, ...] = ()
                if (isinstance(stmt.value, ast.ConstructorCall)
                        and stmt.value.name == stmt.constructor):
                    lit_args = stmt.value.args
                pushed: list[tuple[str, z3.ExprRef]] = []
                for i, te in enumerate(stmt.type_bindings):
                    type_name = smt._type_expr_to_slot_name(te)
                    if type_name is None:
                        continue
                    slot_val: z3.ExprRef | None = None
                    if i < len(lit_args):
                        slot_val = self._literal_component(
                            smt, lit_args[i], te, cur_env)
                    if slot_val is None:
                        # Non-literal / untranslatable component: push a
                        # *tracked* opaque placeholder so a later op falls
                        # to Tier-3, never a stale outer's value.  EVERY
                        # component must push something so same-type De
                        # Bruijn positions stay aligned — skipping one
                        # shifts `@Int.0` onto a sibling (`Tuple(10,
                        # <opaque>)` would resolve `@Int.0` to the literal
                        # `10` and silently discharge: the worst #680
                        # failure class, PR #778 review).  Borrow the stale
                        # outer's sort when present; else derive a fresh
                        # placeholder from the binding type (scalar via
                        # `_fresh_slot_var`, array / ADT via explicit
                        # declarations).
                        stale = cur_env.resolve(type_name, 0)
                        if stale is not None:
                            slot_val = z3.FreshConst(stale.sort(), "shadow")
                        else:
                            slot_val = self._fresh_slot_var(smt, te)
                            if slot_val is None:
                                resolved = self._written_type(te)
                                if self._is_array_type(resolved):
                                    slot_val = self._declare_array_var(
                                        smt, smt._fresh_name("shadow"),
                                        resolved,
                                    )
                                elif self._is_adt_type(resolved):
                                    slot_val = smt.declare_adt(
                                        smt._fresh_name("shadow"), resolved,
                                    )
                        if slot_val is None:
                            continue
                        self._opaque_shadows.append(slot_val)
                        self._guarded_binder_value(smt, te, slot_val)
                    pushed.append((type_name, slot_val))
                for tn, sv in pushed:
                    cur_env = cur_env.push(tn, sv)
            # #804: after walking the statement, assume a bare assert/assume's
            # predicate for LATER siblings in this block (the assume-half of
            # the WP rule).  Pushed AFTER the walk so the assert never
            # discharges itself; check_valid folds _path_conditions into each
            # subsequent obligation automatically.
            fact = self._assumed_block_fact(stmt, smt, cur_env)
            if fact is not None:
                smt._path_conditions.append(fact)
        yield expr.expr, _Path(path.facts, cur_env)
        # #804: drop this block's assert/assume facts — keeps them positional
        # (later siblings only) and block-scoped (no leak to a sibling
        # branch).  Recursive if/match walks balance their own pushes, so
        # only these facts sit above pc_depth; an exception here aborts the
        # function before later walks run and every function starts from a
        # reset _path_conditions, so no try/finally is needed.
        del smt._path_conditions[pc_depth:]

    def _operation_binary(
        self, decl: ast.FnDecl, expr: ast.BinaryExpr, path: _Path, smt: SmtContext,
    ) -> Iterator[tuple[ast.Node, _Path]]:
        # Recurse first so nested subtractions are checked even
        # when the outer expression isn't @Nat-typed.
        yield from _path_binary(expr, path, smt)
        if self._rows_taking(expr, "nat_sub"):
            # Both operands are @Nat-typed (#520).  A literal operand
            # is an `Int`, so `@Nat.0 - 1` and `0 - 1` are `@Int`
            # subtractions, with the overflow obligation below, and
            # binding one into a @Nat slot is the narrowing that
            # checks its sign (#552).
            self._check_subtraction_obligation(
                decl, expr, smt, path.env, path.facts,
            )
        elif expr.op in (ast.BinOp.DIV, ast.BinOp.MOD):
            # #680: integer division/modulo by zero traps at runtime
            # (`i64.div_s` / `i64.rem_s`).  Emit a `divisor != 0`
            # obligation unless the divisor is a non-zero integer
            # literal (`x / 5` — trivially safe, exempt like #520's
            # pure-literal subtractions).  `_check_div_zero_obligation`
            # itself skips a Real-sorted (float) divisor, since
            # `f64.div` by zero yields inf/NaN rather than trapping.
            if self._rows_taking(expr, "div_zero"):
                self._check_div_zero_obligation(
                    decl, expr, smt, path.env, path.facts,
                )
            if (expr.op == ast.BinOp.DIV
                    and self._rows_taking(expr, "int_overflow")):
                # #1598: a signed quotient whose divisor can be -1 leaves
                # the range at INT_MIN / -1; the table lists that row.
                self._check_quotient_obligation(
                    decl, expr, smt, path.env, path.facts,
                )
        elif expr.op in (ast.BinOp.ADD, ast.BinOp.SUB, ast.BinOp.MUL):
            # #798: @Int/@Nat add/sub/mul wrap at the i64 boundary and
            # now trap, so each carries an `int_overflow` range obligation.
            # @Nat subtraction is underflow (nat_sub, handled above), not
            # high-overflow, so it is excluded here.  `_overflow_arith_type`
            # classifies on the operands' COMMON type, so an @Int add
            # narrowed into a @Nat slot is still an @Int add (#798).
            # #1417: the verifier fails CLOSED with the emitter.  An
            # unclassified operand pair skipped the OBLIGATION here just
            # as it skipped the guard in codegen, so a site the emitter
            # now guards would carry no record to count it — the same
            # desync one component over.  An unknown width reads as
            # `Int`, which is the wider signed interpretation and the
            # safe reading of the pair (R-1412 F5).
            if self._rows_taking(expr, "int_overflow"):
                self._check_overflow_obligation(
                    decl, expr, smt, path.env, path.facts,
                )

    def _operation_unary(
        self, decl: ast.FnDecl, expr: ast.UnaryExpr, path: _Path, smt: SmtContext,
    ) -> Iterator[tuple[ast.Node, _Path]]:
        yield expr.operand, path
        # #1875: the negation of an `Int` is `0 - x`, whose result for
        # `x = -2^63` leaves the range: the subtraction's range obligation,
        # where the table lists the row.
        if self._rows_taking(expr, "int_overflow"):
            self._check_overflow_obligation(
                decl, expr, smt, path.env, path.facts,
            )

    def _operation_match(
        self, decl: ast.FnDecl, expr: ast.MatchExpr, path: _Path, smt: SmtContext,
    ) -> Iterator[tuple[ast.Node, _Path]]:
        yield expr.scrutinee, path
        scrutinee_z3 = smt.translate_expr(expr.scrutinee, path.env)
        for index, match_arm in enumerate(expr.arms):
            # #1403: through the one arm-context derivation, which is
            # what gives this walk the facts the arm establishes.  It is
            # the walk that discharges every §6.4.3 safety obligation AND
            # every body `assert`, and it was the one consumer that asked
            # for the env and the discriminant but not the facts — so an
            # `assert` that follows from a bound payload's declared type
            # could never prove, and `Some(@PosInt) -> 100 / @PosInt.0`
            # was refused E526 although the payload's own type says the
            # divisor is positive.
            #
            # The reach is EVERY obligation this walk discharges, not the
            # assert alone, and deliberately so: one arm establishes one
            # set of facts, and a `/`, an `arr[i]` and an `assert` in it
            # are all discharged from the same context (#1415 review, F1).
            # The disclosure rule then reaches all of them for free:
            # where the producer's own obligation left the fact
            # unestablished, `_subpattern_source_facts` routes it to
            # `smt._tainted_facts` and returns none, so `check_valid`
            # withholds it and the site falls to its runtime guard.
            # `_record_undecided_safety` is what makes that fall SAY so,
            # rather than recording a silent `tier3`.
            arm = self._enter_match_arm(
                expr.scrutinee, scrutinee_z3, match_arm.pattern,
                smt, path.env,
                earlier=[a.pattern for a in expr.arms[:index]],
                body=match_arm.body,
            )
            with smt.branch(arm.condition):
                yield match_arm, _Path(arm.assuming(path.facts), arm.env)

    def _operation_index(
        self, decl: ast.FnDecl, expr: ast.IndexExpr, path: _Path, smt: SmtContext,
    ) -> Iterator[tuple[ast.Node, _Path]]:
        # #680: `arr[i]` carries a `0 <= i < array_length(arr)` bounds
        # obligation.  Recurse into the collection and index first (each
        # may host a nested division / subtraction / index), then check
        # this site.  Index sites inside closure / quantifier-predicate
        # bodies are reached through the fresh-scope descent (#779):
        # slot-dependent / captured-length sites fall to Tier-3 (beyond
        # the fresh scope's fragment, #427; the runtime bounds trap
        # backs them) while literal-only shapes classify exactly.
        yield expr.collection, path
        yield expr.index, path
        if self._rows_taking(expr, "index_bounds"):
            self._check_index_bounds_obligation(
                decl, expr, smt, path.env, path.facts,
            )

    def _operation_assert(
        self, decl: ast.FnDecl, expr: ast.AssertExpr, path: _Path, smt: SmtContext,
    ) -> Iterator[tuple[ast.Node, _Path]]:
        # #800: the asserted predicate is itself a Tier-1 proof obligation
        # (spec §6.2.5) — prove it here.  Also recurse into it for any
        # trapping op it hosts (`assert(@Int.0 / @Int.1 > 0)`).
        if self._rows_taking(expr, "assert"):
            self._check_assert_obligation(
                decl, expr, smt, path.env, path.facts,
            )
        yield expr.expr, path

    def _operation_assume(
        self, decl: ast.FnDecl, expr: ast.AssumeExpr, path: _Path, smt: SmtContext,
    ) -> Iterator[tuple[ast.Node, _Path]]:
        # An assumed condition is taken on trust (no proof obligation);
        # still recurse for any trapping op inside it (#680 review).
        #
        # #1345: spec 6.2.6 requires a warning for EVERY `assume`.  It is
        # an escape hatch and an unsound one — if the assumption is false
        # the program may do anything — so a reader who sees a clean
        # verify is entitled to know one was taken on trust.  Counted here
        # too, which is what makes `VerifySummary.assumptions` a real
        # number rather than the hardcoded 0 it was.
        self._warning(
            expr,
            f"Unverified assumption in '{decl.name}': taken on trust, "
            f"not proved.",
            rationale=(
                "`assume` tells the verifier to accept a predicate "
                "without proof. If it does not hold at run time the "
                "program's behaviour is undefined, and every obligation "
                "discharged from it inherits that."
            ),
            spec_ref='Chapter 6, Section 6.2.6 "Assumptions (`assume`)"',
            error_code="W003",
        )
        yield expr.expr, path

    def _operation_interpolation(
        self, decl: ast.FnDecl, expr: ast.InterpolatedString, path: _Path, smt: SmtContext,
    ) -> Iterator[tuple[ast.Node, _Path]]:
        # An interpolated expression can host a trapping op
        # (`"x: \(@Int.0 / @Int.1)"`) — recurse into each part, mirroring
        # the @Nat-binding walker (#680 review).
        for part in expr.parts:
            if isinstance(part, ast.Expr):
                yield part, path

    def _lookup_constructor_info(self, name: str) -> ConstructorInfo | None:
        """Find a constructor's info from either registry.

        ``lookup_constructor`` searches only the flat ``constructors``
        dict that built-ins (``Some`` / ``Ok`` / …) register into;
        :py:meth:`_register_data` files user ``data`` constructors under
        ``data_types[...].constructors`` instead, so look there too.  An
        imported module's constructors live in neither — they are harvested
        into ``_module_constructors`` and consulted last (#747 site 4).
        """
        ci = self.env.lookup_constructor(name)
        if ci is not None:
            return ci
        for adt in self.env.data_types.values():
            if name in adt.constructors:
                return adt.constructors[name]
        return self._module_constructors.get(name)

    def _obligate_binding_triple(
        self,
        decl: ast.FnDecl,
        value: ast.Expr,
        formal: Type | None,
        smt: SmtContext,
        slot_env: SlotEnv,
        assumptions: list[object],
        *,
        site: str,
    ) -> None:
        """The refined-first / @Nat binding-obligation pair for a
        single value flowing into a typed slot (#1203 — shared by the
        handler state-init, state-update, get-resume, State-put, and
        `throw`-payload sites; the older call-argument and constructor-field
        copies carry site-specific side-table subtleties and stay inline).

        Whether a check guards each site is its row's, in the obligation
        table (#1695): an undecided record here is ``tier3``, and
        :meth:`_settle_rows` discloses it where the row has no check (a
        handler write boundary lowers no refinement predicate; the `throw`
        payload's row, #1268, has one).
        """
        refined = self._refined_binding_target(value, formal)
        if (refined := self._refined_site(value, refined)) is not None:
            self._check_refined_binding_obligation(
                decl, value, refined, smt, slot_env, assumptions,
                site=site,
            )
        elif self._head_rows(value, "nat_bind"):
            self._check_nat_binding_obligation(
                decl, value, smt, slot_env, assumptions,
                site=site,
            )
        # #1410 (PR review F6): a refinement written INSIDE the formal, at
        # every site this triple serves — an effect operation's argument
        # (spec §2.6.4 names it, and the call-argument loop never reaches it:
        # a bare op has no `param_types`), a `State` write, a `throw` payload,
        # a handler's state init, a `resume` value.  Measured before this arm:
        # `throw(mkint(x))` under `Exn<Option<PosInt>>`, with the handler
        # clause forwarding its binder on, was `tier1_verified: 9`, exit 0,
        # every contract `verified` — and the run refuted the consumer's
        # postcondition.  Alongside the chain, not in it: the arms above claim
        # the formal's HEAD.  None of these is a function boundary, so
        # codegen's component decomposition does not run and the nested
        # positions are unguarded whatever the head's guard does.
        self._check_nested_refinement_obligation(
            decl, value, self._nested_refinement_formal(value, formal),
            smt, slot_env, assumptions, site=site,
        )

    def _check_state_decl_divergence(
        self, decl: ast.FnDecl, expr: ast.HandleExpr,
    ) -> None:
        """The per-instantiation twin of the checker's E336 (#1206): a
        GENERIC handler's ``handle[State<T>](@Concrete = ...)`` defers the
        cell/declaration equality at the generic site (TypeVar on the cell
        side), and nothing re-checked it once ``T`` went concrete — the
        declared annotation could lie at every instantiation with check,
        verify, and run all green (PR #1202 adversarial round, F3).

        Generic instances are verified as monomorphized CLONES whose
        TypeExprs are textually substituted, so resolving both sides here
        sees the instantiated types; divergence records a ``violated``
        obligation (E533) — violations are never dropped by the
        per-instance aggregation, which prefixes the failing
        instantiations — plus its paired diagnostic.  Both phases share
        :func:`vera.types.state_cell_decl_equal`, so the concrete gate and
        this recheck cannot drift.  Non-generic code never reaches this
        (the checker's E336 gates first; verify runs only check-clean
        programs), and an UNinstantiated generic still carries the
        TypeVar and defers.  The check judges every instance first, at the
        call that chooses it (E533, :func:`vera.typed.judge`, #1679), so on
        a checked program this records nothing: it is the backstop, and the
        `state_decl` obligation kind it records goes with the one obligation
        table (#1695)."""
        eff = expr.effect
        if (not isinstance(eff, ast.EffectRef)
                or eff.name != "State"
                or not eff.type_args
                or len(eff.type_args) != 1
                or expr.state is None):
            return
        cell = self._written_type(eff.type_args[0])
        declared = self._written_type(expr.state.type_expr)
        if (isinstance(cell, UnknownType)
                or isinstance(declared, UnknownType)
                or contains_typevar(cell)
                or contains_typevar(declared)
                or state_cell_decl_equal(cell, declared)):
            return
        # Obligation and diagnostic share ONE anchor (the init expr —
        # a TypeExpr is not an Expr, and the aggregate emitter pairs a
        # diagnostic to its obligation by exact (severity, line, column),
        # so split anchors buried the crafted message under the
        # synthesized fallback with its generic assert/requires guidance
        # — round-3 review).
        node = expr.state.init_expr
        self._record_obligation(
            decl.name, "state_decl", expr.state.init_expr, "violated",
            error_code="E533",
        )
        self._error(
            node,
            f"Handler state is declared @{pretty_type(declared)} but the "
            f"handled effect's cell type is State<{pretty_type(cell)}> at "
            f"this instantiation.",
            rationale="For the builtin State effect the handler state "
                      "declaration IS the State<T> cell; a generic "
                      "handler defers the E336 equality check at the "
                      "generic site (TypeVar cell), so a divergent "
                      "concrete declaration resurfaces here, where the "
                      "instantiation made both sides concrete.",
            fix="Declare the handler state as @T (the effect's own type "
                "parameter) so every instantiation matches, or make the "
                "handler non-generic with the concrete cell type.",
            spec_ref='Chapter 7, Section 7.5.1 "Handler Syntax"',
            error_code="E533",
        )

    def _handler_cell_type(self, expr: ast.HandleExpr) -> Type | None:
        """The handler's state CELL type — the effect's ``State<T>`` type
        argument when present (#1203; the declared ``with`` annotation can
        diverge from it and must not drive the obligations), falling back
        to the declared annotation for non-State or unparameterised
        forms."""
        eff = expr.effect
        if (isinstance(eff, ast.EffectRef) and eff.name == "State"
                and eff.type_args):
            return self._written_type(eff.type_args[0])
        if expr.state is not None:
            return self._written_type(expr.state.type_expr)
        return None

    def _handler_op_payload_type(
        self, expr: ast.HandleExpr, clause: ast.HandlerClause,
    ) -> Type | None:
        """The type the handler's operation delivers to *clause*'s binder.

        `Exn<T>`'s `throw` payload and `State<T>`'s `put` argument are both
        the effect's own type argument, read from the annotation the way
        :py:meth:`_handler_cell_type` reads it — the cell/payload type, not
        a `with` annotation that can diverge from it (#1206).  Every other
        operation delivers something the binder cannot narrow: `get` takes
        `@Unit`.
        """
        eff = expr.effect
        if not isinstance(eff, ast.EffectRef) or not eff.type_args:
            return None
        if (eff.name, clause.op_name) in (("Exn", "throw"), ("State", "put")):
            return self._written_type(eff.type_args[0])
        return None

    def _element_narrows(
        self, payload: Type | None, binder: Type | None,
    ) -> bool:
        """Does binding a *payload*-typed value at *binder* narrow an ELEMENT?

        The same question :func:`narrowing.narrows_into_refinement` answers
        about a type's own chain, asked one level in — per element POSITION,
        so a `Map` whose values narrow and whose keys do not still answers
        yes, and a carrier the payload does not even share is not compared
        position-wise against nothing.

        This is what a slot-level test cannot see: `@Array<Pos>` carries no
        predicate of its own, so a walk that reads only the slot's chain
        finds an empty set and concludes that nothing narrows (#1430's
        comment on the handler-clause binder).
        """
        # Through the ONE strip helper, which walks a refinement CHAIN: a
        # binder typed `{ @Array<Pos> | array_length(…) > 0 }` is a
        # refinement over a carrier, and asking `element_carriers` for the
        # unstripped type came back empty — so the element narrowing was
        # never recorded and only the outer predicate was (CodeRabbit,
        # PR #1447).  `element_carriers` unwraps one level of its own; a
        # chain needs this one.
        positions = carriers.element_carriers(self._strip_refinements(binder))
        if not positions:
            return False
        source = {
            c.kind: c
            for c in carriers.element_carriers(
                self._strip_refinements(payload))
        }
        for carrier in positions:
            other = source.get(carrier.kind)
            if narrowing.narrows_into_refinement(
                    self._refinement_chain_of(
                        other.element_type if other is not None else None),
                    self._refinement_chain_of(carrier.element_type)):
                return True
        return False

    def _obligate_clause_binder(
        self, decl: ast.FnDecl, expr: ast.HandleExpr, smt: SmtContext,
    ) -> None:
        """Obligate a handler-clause binder declared NARROWER than the
        payload it receives (#1445, #1448).

        A clause binder is a binder position like any other — it is
        `ast.HandlerClause.params` in :data:`vera.binders.BINDER_FIELDS`, and
        the site name comes from there rather than being spelled here, so the
        string this records under and the one code generation emits under are
        the same string by construction.

        Neither spelling was on the record.  The `@Nat` one over `Exn`
        appeared to be — a `nat_to_int(@Nat.0)` in the clause body raises its
        own obligation — but that is a CALL argument in the body, not the
        bind, and it vanishes when the body makes no such call; the `State`
        spelling and both refined spellings recorded nothing at all.

        The obligation is Tier 3 by nature rather than by failure to prove:
        the bound value is whatever reaches the operation, and no throw or
        put site pins it, so there is no term to discharge against and a
        static proof would have to hold for every value of the payload type.
        That is precisely the case a runtime guard exists for, which is why
        the honest record is a demotion carrying codegen's answer rather than
        a refutation.
        """
        site = binders.site_of(ast.HandlerClause, "params")
        for clause in expr.clauses:
            if not clause.params:
                continue
            payload = self._handler_op_payload_type(expr, clause)
            if payload is None:
                continue
            binder = self._written_type(clause.params[0])
            # The reason is spelled out at each call site rather than shared
            # through a local: `test_no_demotion_site_hardcodes_a_solver_reason`
            # reads these arguments structurally, and a bare Name is
            # unclassifiable to it — which is the point, since a shared
            # constant is exactly how a solver-outcome string would slip past
            # unread.  This text names something known WITHOUT asking the
            # solver, so an inline literal is the shape that gate wants.
            # THE narrowing question, asked once: `narrows_into_refinement`
            # over the CONJOINED chains, with the semantic-type oracle.  The
            # emitter asks the same function with its own oracle, so the two
            # cannot answer differently — which they did, in both directions,
            # while each had a condition of its own (R-1465 review): this
            # side tested whether the PAYLOAD was refined, exempting a
            # stricter binder over a refined payload, and the emitter
            # compared refinement-preserving family NAMES, which does not.
            # Which KIND of record, then whether it narrows.  A bare `@Nat`
            # is a `PrimitiveType`, not a `RefinedType` — its `>= 0` is baked
            # into `declare_nat` — and #552/#747 keep the `nat_bind` and
            # `refine_bind` paths disjoint for it, so the refined arm asks
            # only about a binder that IS refined.  The narrowing question
            # itself is the shared one either way; this selects which of the
            # two records answers it, exactly as the emitter's sign leg and
            # predicate leg are separate.
            refined_rows = self._binder_rows(
                clause.params[0], "refine_bind", any_path=True)
            if refined_rows and self._is_refined_type(binder):
                # #1430: a binder can narrow BOTH ways at once —
                # `{ @Array<Pos> | array_length(…) > 0 }` adds a predicate of
                # its own AND element refinements one level in — and the
                # guard planted here lowers the outer predicate only.  So the
                # record may not claim more than that check covers: with an
                # element narrowing present at a position the element walk is
                # not wired at, it discloses.  Measured before this: the
                # record read `tier3` while `[0 - 5]` satisfied the outer
                # predicate, reached the clause body and ran (CodeRabbit,
                # PR #1447).
                if self._element_narrows(payload, binder):
                    # Both halves narrow and only the outer one is lowered
                    # here, so the record may not claim the element half.
                    # The reason is an inline literal per branch, which is
                    # what `test_no_demotion_site_hardcodes_a_solver_reason`
                    # requires of every Tier-3 recorder: a composed string is
                    # unclassifiable to it, and that gate exists so a
                    # SOLVER-outcome reason cannot be fixed at a call site.
                    self._record_refined_bind_tier3(
                        decl, clause.body, site,

                        reason=(
                            "the bound value is the payload the operation "
                            "delivers, which no throw or put site pins, and "
                            "the refinements its elements carry are checked "
                            "at no boundary this position reaches"
                        ),
                        # Undecided at every row the binder has, below
                        # its head too (`any_path` above).
                        components=True,
                    )
                else:
                    self._record_refined_bind_tier3(
                        decl, clause.body, site,
                        reason=(
                            "the bound value is the payload the operation "
                            "delivers, which no throw or put site pins, so "
                            "there is no term to test it against"
                        ),
                        components=True,
                    )
            elif self._binder_rows(clause.params[0], "nat_bind", any_path=True):
                self._record_nat_bind_tier3(
                    decl, clause.body, site, "tier3",

                    reason=(
                        "the bound value is the payload the operation "
                        "delivers, which no throw or put site pins, so "
                        "there is no term to test it against"
                    ),
                    components=True,
                )
            elif refined_rows:
                # #1430: the refinement may be written one level IN — on an
                # array element, a map value — and then the binder's own
                # chain is EMPTY, so neither arm above sees anything to
                # obligate and the position was silent.  Measured on
                # `release/v0.2.0`: `handle[Exn<Array<Int>>] { throw(
                # @Array<Pos>) -> … }` over `throw([0 - 5])` verified clean,
                # compiled to no guard, and ran.  The element question is the
                # same question one level in, so it is asked of the same
                # registry the element fact and the element guard read.
                self._record_refined_bind_tier3(
                    decl, clause.body, site,
                    reason=(
                        "the bound value is the payload the operation "
                        "delivers, which no throw or put site pins, so "
                        "there is no term to test its elements against"
                    ),
                    components=True,
                )

    #: The tail ``resume(v)``'s argument (#1203): the lowering rule's
    #: :func:`vera.lowering.tail_resume_arg`, which code generation's
    #: get-result guard reads too, so the obligation and the guard read one
    #: descent.
    _tail_resume_value = staticmethod(tail_resume_arg)

    def _discharge_binding_rows(
        self,
        decl: ast.FnDecl,
        expr: ast.Expr,
        smt: SmtContext,
        slot_env: SlotEnv,
        assumptions: list[object],
        *,
        return_leaves: frozenset[object] = frozenset(),
    ) -> None:
        """Discharge the binding rows of *expr*: the second pass of the one
        traversal (:meth:`_discharge_operation_rows` states the two passes and
        why they bind a `let` differently), ``value >= 0`` at @Int→@Nat
        narrowing sites and a refinement's predicate at a refined one, each
        where the table lists a row.

        The binding-site generalisation of #520
        (:py:meth:`_discharge_operation_rows`).  Fires wherever
        an @Int-typed value flows into a freshly-declared @Nat slot:

        * ``let @Nat = <Int>``                  — let bindings;
        * ``f(<Int>)`` with an @Nat formal      — call arguments;
        * ``E.op(<Int>)`` with an @Nat formal   — effect-operation args;
        * ``Ctor(<Int>)`` with an @Nat field    — constructor fields;
        * ``match <Int> { @Nat -> ... }``       — top-level match binds;
        * ``match opt { Some(@Nat.0) -> }``      — ADT sub-pattern binds;
        * ``let Tuple<@Nat, ...> = <source>``   — tuple destructures
          (a literal ``Tuple(...)`` or, by projection, a non-literal
          source).

        At a *generic* constructor field, effect-op formal, or function
        formal fixed to @Nat only at the call site, the instantiated @Nat
        target is recovered from the checker's semantic-type side-table
        (:py:meth:`_nat_binding_target` / :py:meth:`_target_type_of`, #747).

        The obligation fires when ``_narrows_into_nat(value)`` — either a
        genuine @Int narrowing, or a statically-@Nat value whose tree
        contains a pure-literal subtraction (``0 - 1``) that #520 defers.
        This keeps #552 disjoint from #520's @Nat-@Nat (with @Nat origin)
        obligation so the two never co-fire on one site.  Path conditions
        are tracked via ``smt._path_conditions`` so
        :py:meth:`SmtContext.check_valid` discharges each obligation under
        the in-scope branch guards.

        At a projection site (ADT sub-pattern bind or non-literal tuple
        destructure) the bound value's Z3 term is an uninterpreted accessor
        carrying no non-negativity fact, so only a *genuine* narrowing — a
        source component the checker types as non-@Nat — is obligated; an
        already-@Nat source is skipped to avoid a spurious E503.  A source
        the SMT layer cannot project into components (an ``if``-expression
        over tuples, which it does not model as a datatype) is surfaced as a
        Tier-3 obligation: the codegen-guarded sites (let, tuple
        destructure, top-level match-bind, ADT sub-pattern, concrete
        constructor-field, and *all* call-arguments — concrete directly,
        generic where the formal's recorded instantiation is ``@Nat``) are
        recorded ``tier3_runtime``
        (backed by the codegen ``i64.lt_s`` guard), while the genuinely
        unguarded narrowings — the operation argument of a user-declared
        effect or of the builtin ``Exn`` ``throw`` (#1268), and
        the generic-instantiated constructor field (constructors carry no
        per-field @Nat mono metadata) — are surfaced as E504, neither
        statically proven nor runtime-checked (#747; the ``guarded`` flag
        threaded to :py:meth:`_record_nat_bind_tier3` decides which).  The
        builtin State ``put`` argument and the get-clause ``resume`` value
        are the exception since #1203: obligated at the "State-op" sites
        and codegen-guarded on BOTH dispatch paths (clause-inlined and
        bare intrinsic), so they record ``tier3_runtime``.

        `vera.fold.contexts` reaches every position.  The classes whose arm
        does more than read its children on its own path are steps in
        `_binding_step`, each obligating its sites where the recursive walk
        obligated them, between the children it walks.
        """
        start = _Path(assumptions, slot_env)
        frame = self._fn_frames[-1] if self._fn_frames else None
        # The value rows each node holds: a row no step discharges where its
        # value is bound (a value the requirement reaches only by the
        # hand-down, through a join or a container's insert) is left to its
        # check once the function is done (#1836).
        reached: list[tuple[ast.Expr, list[obligation_table.Row]]] = []
        for node, path in fold.contexts(
                expr, self._binding_step(decl, smt), start):
            if self._evaluated_at is None:
                self._discharge_walked_rows(decl, node)
                if (frame is not None and frame.rows is not None
                        and isinstance(node, ast.Expr)):
                    held = self._value_rows(node, frame.rows)
                    if held:
                        reached.append((node, held))
                    self._note_below_head(frame, node, smt, path)
            if (return_leaves and isinstance(node, ast.Expr)
                    and obligation_table.ObligationTable._key(node)
                    in return_leaves):
                # A `@Nat` return's value leaf: `leaf >= 0` under the path
                # conditions of the branches that reach it and the bindings
                # in scope there, its own record at its row.
                self._check_nat_binding_obligation(
                    decl, node, smt, path.env, list(path.facts),
                    site="return type",
                )
        if reached and frame is not None:
            self._discharge_unbound_values(frame, reached)

    def _value_rows(
        self, node: ast.Expr, rows: list[obligation_table.Row],
    ) -> list[obligation_table.Row]:
        """The head narrowing rows standing at the value *node* in the
        body's evaluation, bar a composite walk's and a return's."""
        key = obligation_table.ObligationTable._key(node)
        return [r for r in rows if r.kind in ("refine_bind", "nat_bind")
                and not r.path and r.evaluation == obligation_table.BODY
                and r.source is None and not self._walked(r)
                and obligation_table.ObligationTable._key(r.node) == key]

    def _note_below_head(
        self, frame: _FnFrame, node: ast.Expr, smt: SmtContext, path: _Path,
    ) -> None:
        """Decide, where the walk meets it, each row below the head that
        takes the value *node* (#1542 rule 3): the component, read off the
        value's term along the binder's steps and the row's path, against
        the row's refinement, under the facts in force here.  The outcome is
        kept for :meth:`_sweep_below_head`, which records it for each row no
        position discharged."""
        if frame.below_head_keys is None:
            frame.below_head_keys = {
                obligation_table.ObligationTable._key(
                    r.source.value if r.source is not None else r.node)
                for r in _below_head_rows(frame)}
        key = obligation_table.ObligationTable._key(node)
        if key not in frame.below_head_keys:
            return
        rows = [r for r in _below_head_rows(frame)
                if r.id not in frame.below_head_in_arm
                and obligation_table.ObligationTable._key(
                    r.source.value if r.source is not None else r.node) == key]
        if rows:
            self._decide_below_head_sites(
                frame, node, smt.translate_expr(node, path.env), rows,
                list(path.facts), smt)

    def _decide_below_head_sites(
        self, frame: _FnFrame, node: ast.Expr, val: object,
        rows: list[obligation_table.Row], facts: list[object],
        smt: SmtContext,
    ) -> None:
        """Group *rows*, each taking the value *node* (whose term is *val*),
        into sites (one per binder and path) and keep each site's outcome,
        decided under *facts* and the path conditions in force, for
        :meth:`_sweep_below_head`."""
        sites: dict[tuple[object, ...], list[obligation_table.Row]] = {}
        for r in rows:
            sites.setdefault((r.content_key, r.path), []).append(r)
        for site_rows in sites.values():
            frame.below_head.append((node, site_rows, self._decide_below_head(
                node, val, site_rows[0], facts, smt)))

    def _arm_below_head_rows(
        self, expr: ast.MatchExpr,
    ) -> list[list[obligation_table.Row]] | None:
        """The rows below the head of each arm's binders of *expr* (the
        arm's own binding pattern and every sub-pattern binder), one list per
        arm, marked as decided in their arm (:meth:`_note_arm_below_head`)
        so the scrutinee's position does not decide them; ``None`` where the
        binding walk notes no row below a head here."""
        frame = self._fn_frames[-1] if self._fn_frames else None
        if (self._evaluated_at is not None or frame is None
                or frame.rows is None):
            return None
        scrutinee = obligation_table.ObligationTable._key(expr.scrutinee)
        below = [r for r in _below_head_rows(frame)
                 if r.source is not None
                 and obligation_table.ObligationTable._key(
                     r.source.value) == scrutinee]
        per_arm: list[list[obligation_table.Row]] = []
        for match_arm in expr.arms:
            binders = {obligation_table.ObligationTable._key(n)
                       for n in obligation_table.pattern_nodes(
                           match_arm.pattern)
                       if isinstance(n, ast.BindingPattern)}
            mine = [r for r in below
                    if obligation_table.ObligationTable._key(r.node)
                    in binders]
            frame.below_head_in_arm.update(r.id for r in mine)
            per_arm.append(mine)
        return per_arm

    def _note_arm_below_head(
        self, rows: list[obligation_table.Row], scrutinee: ast.Expr,
        scrutinee_z3: object, path: _Path, smt: SmtContext,
    ) -> None:
        """Decide one `match` arm's rows below its binders' heads inside the
        arm (#1542 rule 3): the arm's condition and the negation of every
        exact earlier arm are on the path conditions, as they are for the
        head narrowing of the same binders, and the scrutinee's term is the
        one the arm's condition is stated over (with none, each row is
        Tier 3, as at the scrutinee's position)."""
        frame = self._fn_frames[-1] if self._fn_frames else None
        if not rows or frame is None:
            return
        self._decide_below_head_sites(
            frame, scrutinee, scrutinee_z3, rows, list(path.facts), smt)

    def _decide_below_head(
        self, node: ast.Expr, val: object, row: obligation_table.Row,
        facts: list[object], smt: SmtContext,
    ) -> BelowHead:
        """The outcome of one row below the head:
        ``verified``, ``violated``, or ``tier3`` with why.  The one place a
        component's row is decided, from that component alone.

        A recursive position's row is refused only where a level the program
        writes is false for every value (spec §2.6.4): ``Link(1, Link(50,
        End))`` at a ``Chain`` of values below 10.  One with a level of
        unknown value is not known to meet the type, and is Tier 3."""
        steps = tuple(f"{c}.{i}" for c, i in (
            row.source.steps if row.source is not None else ())) + row.path
        # #1925: a binding's row, at the value it binds (an arm binder's at the
        # scrutinee), with the facts learned up to it.  The goal is translated
        # at that point too: what its translation learns (an array literal's
        # length, a callee's `ensures`) is stamped where it is learned, and
        # the query reads nothing stamped later.
        with self._deciding(
                smt, row.kind, node, inclusive=True):
            projected = (None if val is None
                         else _project_components(val, steps))
            # The row's refinement as the checker recorded it, read over the
            # linked program the solver translates (#1694).
            target = self._linked_type(row.target)
            # A recursive position's row holds the component to its data type
            # whole (#1930): the goal is what that type states of a value at a
            # recursive position (`_recursive_refinement_fact`), `refines_K`,
            # which a value already holding it meets, and a construction
            # earns from the levels it writes (`_recursive_earnings`).
            recursive = isinstance(target, AdtType)
            pred = (None if projected is None or target is None
                    else self._recursive_position_goal(
                        smt, target, projected[0]) if isinstance(target, AdtType)
                    else self._translate_refined_predicate(
                        smt, target, projected[0]))
            if (projected is None and val is not None and row.source is None
                    and row.whole is not None):
                # A carrier's element has no accessor: every element is asked.
                stated, complete = self._nested_refinement_facts(
                    smt, self._linked_type(row.whole), cast(z3.ExprRef, val),
                    at=row.path)
                if complete and stated:
                    projected = cast(z3.ExprRef, val), []
                    pred = z3.And(*stated) if len(stated) > 1 else stated[0]
            if projected is None or pred is None:
                return BelowHead("tier3", None, self._nested_unstatable_reason(row.target))
            guards = projected[1]
            goal = z3.Implies(z3.And(*guards), pred) if guards else pred
            if recursive:
                # #1930: a construction at the position earns `refines_K` from
                # the level it writes, where that level is whole.
                earned = self._recursive_earnings(smt, [pred])
                facts = [*facts, *earned]
            # The narrowing this row is the obligation of is the binder's: its
            # value is the component the source's steps take apart, and a fact
            # read off the binder's declared type is this row's own goal
            # (#1897's *own*), never a premise of it.  Over the whole source
            # value, which no narrowing gave a type, nothing was excluded, and
            # the binder's own fact read back "proved" the row (disclosed).
            binder = (None if row.source is None or not row.source.steps
                      else _project_components(val, tuple(
                          f"{c}.{i}" for c, i in row.source.steps)))
            own = val if binder is None else binder[0]
            result = smt.check_valid(goal, facts, own=own)
            if recursive and result.status != "verified":
                # `refines_K` is defined only at the terms a program names
                # (#1930), so a model that makes it false of any other is
                # no value the type refuses.  Only its definition read the
                # other way refutes it: a value of the type has every level
                # written, and one of those is never true.
                never = result.status == "violated" and smt.check_valid(
                    z3.Not(goal), [*facts, *(
                        z3.Implies(e.arg(1), e.arg(0)) for e in earned)],
                    own=own).status == "verified"
                if never:
                    return BelowHead(
                        "violated", result.counterexample, "", result.refuted)
                return BelowHead("tier3", None, _RECURSIVE_POSITION_REASON)
            placeholder = self._refuted_only_over_a_placeholder(
                smt, val, z3.Not(goal), result, facts)
        if placeholder:
            return BelowHead("tier3", None, _PLACEHOLDER_REFINEMENT_REASON)
        if result.status in ("verified", "violated"):
            return BelowHead(
                result.status, result.counterexample, "", result.refuted)
        return BelowHead("tier3", None, self._undecided_reason(result.status))

    def _sweep_below_head(self, frame: _FnFrame) -> None:
        """Record every refinement row below a value's head that no position
        discharged, once the function is done (#1542 rule 3, spec §2.6.4),
        from the outcome the walk decided where it met the value
        (:meth:`_note_below_head`): a proof, a refusal (E505), or Tier 3,
        which `_settle_rows` discloses (E506) where no check guards the row.
        It reads the table's rows, not a list of positions, so a row at any
        position is reached: a binder, an array element, a ``map_insert``
        or ``set_add`` argument, a clause's value."""
        done = {i for rec in frame.made for i in rec.rows}
        decl = frame.decl
        for node, rows, (status, cex, reason, refuted) in frame.below_head:
            if any(r.id in done for r in rows):
                continue
            ids = tuple(r.id for r in rows)
            site = ("pattern binder" if rows[0].source is not None
                    else "component position")
            if status == "verified":
                self._record_obligation(
                    decl.name, "refine_bind", node, "verified", rows=ids)
            elif status == "violated":
                self._record_obligation(
                    decl.name, "refine_bind", node, "violated",
                    error_code="E505", counterexample=cex, rows=ids)
                self._report_nested_refinement(
                    decl, node, rows[0].target, site, cex, refuted=refuted)
            else:
                self._record_obligation(
                    decl.name, "refine_bind", node, "tier3",
                    error_code="E506", rows=ids)
                self._note_static_reason(self.obligations[-1], reason)
                self._report_refined_runtime(decl, node, site, reason)

    def _discharge_unbound_values(
        self, frame: _FnFrame,
        reached: list[tuple[ast.Expr, list[obligation_table.Row]]],
    ) -> None:
        """Hand each value row no step of the walk discharged to
        `_leave_hand_down_rows`: no position the walk reached holds the
        value to the row's target, so the requirement is the table's
        hand-down alone (#1836)."""
        done = {i for rec in frame.made for i in rec.rows}
        for node, rows in reached:
            left = [r for r in rows if r.id not in done]
            if left:
                frame.hand_down.append((node, left))
                done |= {r.id for r in left}

    def _leave_hand_down_rows(self, frame: _FnFrame) -> None:
        """Record ``tier3`` each value row (refined or `@Nat`) the binding
        walk reached that no position discharged once the function is done:
        no position
        holds the value to a refinement of its own (the return's container
        descent does, for a value it reaches), so the requirement is the
        table's hand-down alone (a container's insert, a join), and the row
        is left to the check that reads it (#1836)."""
        done = {i for rec in frame.made for i in rec.rows}
        for node, rows in frame.hand_down:
            for kind in ("refine_bind", "nat_bind"):
                left = [r for r in rows if r.kind == kind and r.id not in done]
                if left:
                    self._record_obligation(
                        frame.decl.name, kind, node, "tier3",
                        rows=tuple(r.id for r in left))
                    done |= {r.id for r in left}

    def _binding_step(
        self, decl: ast.FnDecl, smt: SmtContext,
    ) -> fold.Step[_Path]:
        """The binding pass's arms, by class.

        Every other class reads its children on its own path: a unary
        operand, an index expression's collection and index, an
        interpolated string's expression parts, an assertion's or an
        assumption's condition, a quantifier's domain and predicate, a
        handler state's initialiser, and the leaves (literals, slot refs,
        `@T.result`, a nullary constructor, and `old` / `new`, which the
        walk meets in an `ensures` clause and which hold no expression).

        Expression containers that hold arbitrary sub-expressions: a
        narrowing nested inside one (e.g. `[takes_nat(@Int.0)]`) must
        still be visited.

        PR #1202 review: an assert/assume CONDITION can host a
        narrowing binding site (`assert(takes_nat(0 - 5) > 0)`) —
        the primitive-op and calls walkers already descend these;
        without the descent the nat-binding walker recorded nothing and
        a provably-negative argument passed silently.

        #779: the quantifier DOMAIN is enclosing-scope code (full
        precision); the predicate is an AnonFn, whose step reads
        its body under the fresh-scope env.  (Latent: that arm's
        return obligations cite `_compile_lifted_closure`, but
        quantifier predicates are INLINED by `_translate_quantifier`,
        not lifted — moot today because the checker-accepted non-Bool
        predicate shapes fail codegen before any guard could run.)

        A handler clause's `with` update writes its handler's cell, which
        the clause's own step cannot see: *cells* holds the cell type of
        each handler whose clauses the walk is in, innermost last, and a
        clause's step is handed the innermost one when it is created.
        """
        cells: list[Type | None] = []
        arms: dict[type[ast.Node], Callable[
            [ast.FnDecl, Any, _Path, SmtContext],
            Iterator[tuple[ast.Node, _Path]]]] = {
            ast.FnCall: self._binding_fn_call,
            ast.ConstructorCall: self._binding_constructor_call,
            ast.QualifiedCall: self._binding_qualified_call,
            ast.AnonFn: self._binding_closure,
            ast.IfExpr: lambda decl, e, path, smt: _path_if(e, path, smt),
            ast.Block: self._binding_block,
            ast.BinaryExpr: lambda decl, e, path, smt: _path_binary(e, path, smt),
            ast.MatchExpr: self._binding_match,
            ast.ArrayLit: self._binding_array,
            ast.HandleExpr: (
                lambda decl, e, path, smt:
                self._binding_handle(decl, e, path, smt, cells)),
        }

        def step(node: ast.Node, path: _Path) -> Iterator[tuple[ast.Node, _Path]] | None:
            if type(node) is ast.HandlerClause:
                return self._binding_clause(decl, node, path, smt, cells[-1])
            arm = arms.get(type(node))
            return None if arm is None else arm(decl, node, path, smt)

        return step

    def _binding_fn_call(
        self, decl: ast.FnDecl, expr: ast.FnCall, path: _Path, smt: SmtContext,
    ) -> Iterator[tuple[ast.Node, _Path]]:
        if expr.name == "apply_fn" and expr.args:
            # `apply_fn(closure, a0, a1, …)` is a checker special form (no
            # `param_types`), so it is excluded from the generic call-arg path
            # below; obligate each argument against its recovered closure
            # formal here.  Codegen guards the call_indirect argument
            # (`_translate_apply_fn`), so guarded.
            formals = self._closure_arg_param_types(expr.args[0])
            if formals is not None:
                for arg, resolved_formal in zip(expr.args[1:], formals):
                    # #1024: refined-FIRST, mirroring the generic call-argument
                    # path (Site 2 below).  A refinement-over-@Nat closure formal
                    # (e.g. `{ @Nat | @Nat.0 > 0 }`) IS a @Nat type
                    # (`_is_nat_type` unwraps the base), so pre-fix the #1017 arm
                    # below claimed it and discharged only the base's `>= 0` —
                    # leaving the STRICT predicate unobligated, a false Tier-1
                    # (`apply_fn(clo, 0)` verified clean and ran silently).
                    # Discharge the FULL predicate here so the refinement is not
                    # reduced to `>= 0`.  `_refined_binding_target` takes the
                    # RESOLVED formal (a concrete refined formal, or a generic one
                    # instantiated to a RefinedType at this site).  Codegen guards
                    # the argument at the call, against the function type's
                    # formal (`_guard_closure_argument`, #1861): the closure
                    # that runs can be wider than its type.
                    refined_target = self._refined_binding_target(
                        arg, resolved_formal)
                    if (refined_target := self._refined_site(arg, refined_target)) is not None:
                        self._check_refined_binding_obligation(
                            decl, arg, refined_target, smt, path.env,
                            path.facts, site="closure argument",

                        )
                    # #1017: the @Int -> @Nat NARROWING.  A provably-negative
                    # @Int argument narrowing into a
                    # @Nat closure formal was a false Tier-1 (no obligation) with
                    # no runtime backstop — mirror the generic call-argument
                    # narrowing (Site 2 below): obligate the argument against its
                    # recovered @Nat formal.  Codegen guards the call_indirect
                    # argument (`_translate_apply_fn`), so `guarded=True`.
                    elif self._nat_value_site(
                            decl, arg, self._nat_binding_target(arg, resolved_formal)):
                        self._check_nat_binding_obligation(
                            decl, arg, smt, path.env, path.facts,
                            site="closure argument",
                        )
                    # #1410, the closure-boundary twin of the call argument.
                    # `apply_fn` is a checker special form with no
                    # `param_types`, so the generic loop never reaches it —
                    # the same structural gap the review found for a bare
                    # effect operation (F6).  Measured before this arm:
                    # `apply_fn(clo, mkint(x))` into an `Option<PosInt>`
                    # closure formal raised nothing for the argument, the
                    # lifted body's `consume` proved its postcondition, and
                    # the run refuted it.  The formal is the RESOLVED closure
                    # parameter, and the guard question is the boundary one —
                    # codegen decomposes a closure's refined formal at the
                    # lifted prologue exactly as it does a function's — so
                    # the derivation is shared rather than forced.
                    self._check_nested_refinement_obligation(
                        decl, arg, resolved_formal, smt, path.env,
                        path.facts, site="closure argument",
                    )
            for arg in expr.args:
                yield arg, path
        else:
            if carriers.constructing_call(expr) is not None:
                # #1943: an insert builds a container where it stands, as an
                # array literal and a `Tuple` do (`_binding_array`, the
                # `Tuple` arm of `_binding_constructor_call`), so its key,
                # value and element are descended from the type its position
                # states (the checker's recorded target), wherever the
                # position is: a call's argument as well as a `let`.  Below
                # a refined head the head's obligation stops the descent, as
                # at a `let` (#1945).
                target = self._target_type_of(expr)
                if target is not None and not isinstance(target, RefinedType):
                    self._descend_construction_container(
                        decl, expr, target, smt, path.env, path.facts,
                        site="construction",
                    )
            yield from self._binding_call(decl, expr, path, smt, bare=True)

    def _binding_call(
        self, decl: ast.FnDecl, expr: ast.FnCall | ast.ModuleCall, path: _Path, smt: SmtContext,
        bare: bool = False,
    ) -> Iterator[tuple[ast.Node, _Path]]:
        # Site 2: @Nat formal parameters narrowing an @Int argument.  *bare*
        # is a call by a bare name (an `FnCall`), which may name an effect
        # operation; a module-qualified call never does.
        callee: object | None = self._callee_in_scope(expr, smt)
        param_types = getattr(callee, "param_types", None)
        if param_types is None and bare:
            # #1203/#1268: a BARE effect operation has no
            # function-registry entry, so the formal loop below never
            # fired and its argument carried no obligation at all —
            # `put(@Int.0)` against a @Nat cell was verify-clean while
            # `vera run` stored a negative, and `throw(0 - 5)` under
            # `effects(<Exn<Nat>>)` was verify-clean while `vera run`
            # returned -5 through the @Nat payload.  The gate is
            # STRUCTURAL — does this name resolve to an operation —
            # rather than a list of the built-in names that motivated
            # each fix: a list is a claim about every name not on it, and
            # the first version's claim was false, obligating a bare
            # user-effect op spelled `put` while the same narrowing
            # through one spelled `emit` stayed silent (PR review round
            # 1).  Both spec §2.6.4 and KNOWN_ISSUES' #754 row say every
            # narrowing binding site is obligated, effect-operation
            # arguments included, so the name-keyed version contradicted
            # the documented rule as well as itself.  Resolution is the
            # innermost handled effect declaring the name, else the
            # ordered registry; a bare call the checker accepted that
            # resolves to no operation (a built-in function, say) simply
            # obligates nothing.  The checker's #747 side-table records
            # the instantiated target, so the refined/nat pair
            # runs with formal=None (table-driven).
            #
            # The guarded flag is COMPUTED, not hardcoded (PR #1202
            # adversarial round — a hardcoded True claimed a runtime
            # check the bare intrinsic path did not have): the builtin
            # State ops are guarded on both dispatch paths (the
            # clause-inlined store and the bare intrinsic call, which
            # keys the guard off the dispatch target's cell type), which
            # is why the test is the op's PARENT EFFECT and not its name
            # — a user effect's `put` is no more guarded than its
            # `emit`.  `Exn`'s `throw` joined `State` at the guarded end
            # in #1268: its payload now takes the same sign guards at the
            # op-call site plus the §2.6.5 predicate guard for a REFINED
            # payload, so it is the one op whose refined arm is guarded
            # too (`refined_guarded` below).  Everything else is still
            # the #754 unguarded class and discloses E504/E506: a
            # user-effect op of any name, which reaches no cell
            # (`_effect_op_cells`) a guard could be keyed on.  A `resume`
            # value is obligated from the HandleExpr arm instead, where the clause's effect identity is known;
            # `resume` resolves to no operation here, so the two cannot
            # both fire.
            op = None
            for eff_name in reversed(self._walk_handled_effects):
                info = self.env.lookup_effect(eff_name)
                if info is not None and expr.name in info.operations:
                    op = info.operations[expr.name]
                    break
            if op is None:
                op = self.env.lookup_effect_op(expr.name)
            if op is not None:
                op_site = ("State-op argument"
                           if op.parent_effect == "State"
                           else "effect-operation argument")
                for arg in expr.args:
                    self._obligate_binding_triple(
                        decl, arg, None, smt, path.env, path.facts,
                        site=op_site,

                        # #1268 for the `throw` payload, #1439 for the
                        # `State` writes — both read from the shared
                        # site table, so this leg and the qualified one
                        # below cannot answer differently.
                    )
        if param_types is not None:
            # A generic function whose `TypeVar` formal is fixed to @Nat
            # by context (e.g. `T = Nat`) is recovered from the checker's
            # recorded instantiation (`_nat_binding_target` -> the target
            # side-table, #747), so it obligates like a concretely-@Nat
            # formal — as for generic constructor fields and effect-op
            # formals.
            # The targets are the ones the call's translation guards the
            # callee's facts with (#1706): this arm obligates the ones an
            # argument NARROWS into, the guard requires all of them.
            for owed in self._argument_targets(expr.args, param_types):
                arg = owed.arg
                # #746: a refined formal is the matched half of param-assume
                # (R1) — the caller proves the argument satisfies the
                # refinement here.  `_refined_binding_target` recovers a
                # concrete refined formal AND a generic formal instantiated
                # to a RefinedType at this call site (from the side-table).
                # Refined-first so a refinement-over-@Nat formal discharges
                # its full predicate rather than only `>= 0` (R9).
                refined_target = owed.refined
                if (refined_target := self._refined_site(arg, refined_target)) is not None:
                    self._check_refined_binding_obligation(
                        decl, arg, refined_target, smt, path.env,
                        path.facts, site="call argument",

                    )
                elif self._nat_value_site(decl, arg, owed.nat):
                    self._check_nat_binding_obligation(
                        decl, arg, smt, path.env, path.facts,
                        site="call argument",
                        # Codegen-guarded for a USER callee: a concrete
                        # @Nat formal guards directly, and a generic formal
                        # fixed to @Nat is guarded from the argument's
                        # recorded target, the table this arm read
                        # (`_guard_nat_instantiated_arg`): the clone is
                        # named from the arguments' own types, so
                        # `pick(-3, 5)` at `Nat` calls `pick$Int`.  A
                        # built-in guards its type-variable formals the
                        # same way, and one of them plants no guard at
                        # all, so the flag is READ FROM the measured
                        # inventory rather than assumed (#1362).

                    )
                # #1410: a refinement written INSIDE the formal — an ADT
                # payload, a tuple component — is assumed by the callee's
                # single modular proof, so the caller establishes it here.
                # The arms above claim the formal's HEAD only; this one
                # claims what its structure contains, so it rides
                # ALONGSIDE them rather than joining the elif chain (a
                # `{ @Tuple<PosInt, Int> | P }` formal carries both, and
                # they are different facts about one value).
                self._check_nested_refinement_obligation(
                    decl, arg, owed.nested,
                    smt, path.env, path.facts, site="call argument",
                    callee=expr.name,
                )
        for arg in expr.args:
            yield arg, path

    def _binding_closure(
        self, decl: ast.FnDecl, expr: ast.AnonFn, path: _Path, smt: SmtContext,
    ) -> Iterator[tuple[ast.Node, _Path]]:
        # The closure body is opaque to the SMT layer (its params/captures
        # are not in the outer slot env — translating the body here would
        # mis-resolve a closure param onto an outer same-named slot and
        # could prove a FALSE Tier-1), so its RETURN obligations are
        # SHALLOW-syntactic (opacity-forced, never Tier-1), while the body
        # ITSELF is walked separately below under the #779 fresh-scope
        # empty env.  The closure's return rows decide (#1836).
        # #1032: a REFINED closure return — the return-side dual of the
        # #1024 formal narrowing at the apply_fn branch above.  Pre-fix
        # `fn(@Int -> @Pos) { @Int.0 }` returned -5 (or 0, which clears the
        # @Nat base's `>= 0`) through the refined slot on a verify-clean
        # program: no arm here claimed a RefinedType return, and codegen's
        # #984 leaf gate excluded refinements assuming a boundary guard
        # that did not exist.  Refined-FIRST, ahead of the narrowing arm
        # below, for the same reason as everywhere else: the refinement's
        # FULL predicate is the boundary invariant.  Same
        # shallow-syntactic, opacity-forced treatment as its siblings
        # (always tier3, never a false Tier-1 — the named refined-return
        # path discharges via SMT, but this body is opaque): codegen guards
        # the lifted body's return value (`_compile_lifted_closure`, the
        # closure mirror of `_compile_postconditions`' refined-return
        # guard), except over an erased `@Unit` base, which has no local to
        # check — recorded honestly unguarded, as at every other site.
        # Deliberately UNGATED (unlike the argument side's
        # `_narrows_into_refined`): the closure body is opaque, so even a
        # body already typed at the refined type could carry a raw leaf
        # through a join — obligating every refined return keeps the
        # obligation stream exactly matched to codegen's unconditional
        # guard (the lockstep invariant), at worst one redundant tier3 on
        # an identity-shaped closure.
        # The arm is the return type's own refinement: a refined COMPONENT
        # of the return is the boundary's check, left to it below with the
        # `Nat` ones, each in its own record.
        if (self._is_refined_type(self._written_type(expr.return_type))
                and self._rows_taking(expr.body, "refine_bind")):
            self._record_refined_bind_tier3(
                decl, expr.body, "closure return",

                reason=(
                    "a closure body is opaque to the verifier, so its "
                    "returned value is never translated and the predicate "
                    "has nothing to be tested against"
                ),
            )
        # #984: the @Int -> @Nat NARROWING — a
        # bare @Int closure body narrowing into a @Nat closure RETURN can be
        # negative (`fn(@Int -> @Nat) { @Int.0 }` applied to -5 returned -5
        # through the @Nat slot on a verify-clean program: the #758 return
        # nat-bind hole reachable only through `_compile_lifted_closure`).
        # Shallow-syntactic, opacity-forced treatment
        # (never a FALSE Tier-1): record tier3 guarded, backed by codegen's
        # per-narrowing-leaf `>= 0` guard in `_compile_lifted_closure`.  A
        # refinement OVER @Nat is a RefinedType with its own boundary
        # predicate, claimed by the refined-first #1032 arm above — so this
        # arm sees only the bare @Nat primitive and the two never co-fire
        # on one site.
        elif (self._is_nat_type(self._written_type(expr.return_type))
                and self._rows_taking(expr.body, "nat_bind")):
            self._record_nat_bind_tier3(
                decl, expr.body,
                _CLOSURE_RETURN_SITE,  # pragma: no mutate — equivalent: `_record_nat_bind_tier3` reads no `site`
                "tier3")
        # #779/#985: descend into the closure BODY under an EMPTY slot
        # environment — the fresh-scope walk.  Interior slot-dependent
        # binding sites are obligated Tier-3, while literal-only shapes
        # classify exactly — a manifest `let @Nat = 0 - 5` is a loud
        # E503 (a slot
        # reference never resolves onto an outer same-named slot, so no
        # FALSE Tier-1 is possible; the lifted closure's interior
        # codegen guards back them), and a NESTED AnonFn re-enters this
        # arm so its own return narrowing obligations record —
        # the #985 residual of the shallow single-level treatment above.
        self._discharge_boundary_components(
            decl, expr.body, expr.return_type, refinements=True)
        yield from _path_closure(expr, path, smt)  # pragma: no mutate — equivalent: `_path_closure` reads neither the path nor the context: a closure body is walked with a fresh path

    def _binding_constructor_call(
        self, decl: ast.FnDecl, expr: ast.ConstructorCall, path: _Path, smt: SmtContext,
    ) -> Iterator[tuple[ast.Node, _Path]]:
        # @Nat constructor fields narrowing an @Int argument.  A
        # concretely-@Nat field obligates directly (#552); a generic
        # field (TypeVar) instantiated to @Nat at this call site is
        # resolved via the checker's recorded instantiated target
        # (`_nat_binding_target` -> the semantic-type side-table, #747).
        ci = self._lookup_constructor_info(expr.name)
        if ci is not None and ci.field_types is not None:
            # #1943: the construction is descended from the type its
            # position states (the checker's recorded target), as an array
            # literal, a `Tuple` and an insert are, so a field written in
            # place is held to that type's field at any depth; the loop
            # below decides what the descent did not reach.  Below a refined
            # head the position's head obligation stops the descent, as at a
            # `let` (`_obligate_construction_component`), which is #1945's.
            target = self._target_type_of(expr)
            if target is not None and not isinstance(target, RefinedType):
                self._descend_construction_container(
                    decl, expr, target, smt, path.env, path.facts,
                    site="constructor field",
                )
            for arg, field_ty in zip(expr.args, ci.field_types):
                # #1943: the construction descent reaches a field written in
                # place from the type its position states, under the same
                # memo; a field it recorded is not recorded twice.
                memo_key = (id(decl), ast.span_key(arg), "constructor field")
                before = len(self.obligations)
                # #746: a refined field obligates the argument against its
                # predicate (refined-first); `_refined_binding_target` also
                # recovers a generic field instantiated to a RefinedType.
                refined_target = self._refined_binding_target(arg, field_ty)
                if memo_key in self._construction_obligated:
                    pass
                elif (refined_target := self._refined_site(arg, refined_target)) is not None:
                    self._check_refined_binding_obligation(
                        decl, arg, refined_target, smt, path.env,
                        path.facts, site="constructor field",

                    )
                elif self._nat_value_site(
                        decl, arg, self._nat_binding_target(arg, field_ty)):
                    self._check_nat_binding_obligation(
                        decl, arg, smt, path.env, path.facts,
                        site="constructor field",
                        # Codegen guards a concrete @Nat field from the
                        # layout bitmap and — since #757 — a GENERIC field
                        # instantiated to @Nat here from the argument's own
                        # recorded target, which is the same table (and the
                        # same question) `_nat_binding_target` above just
                        # consulted.  Reaching this arm therefore means the
                        # guard is emitted, by either route.

                    )
                if len(self.obligations) > before:
                    self._construction_obligated.add(memo_key)
                # #1410 (PR review F3): a field whose TYPE writes a
                # refinement on a component.  A field like
                # `data Box { MkBox(Option<PosInt>) }` is claimed by none
                # of the arms above, which read the field's HEAD, so the
                # exclusion the argument rule makes for a construction was
                # false of this shape: `consume(MkBox(mkint(x)))` was
                # skipped as a construction while its own site claimed
                # nothing, the payload was obligated nowhere, and the run
                # refuted the consumer's postcondition.
                #
                # The target goes through `_nested_refinement_formal`,
                # which is the recovery every other binding-obligation
                # target makes (#747): a GENERIC constructor's declared
                # field is a `TypeVar`, and only the checker's recorded
                # instantiation says what it became.  Without that,
                # `data Box<T> { MkBox(T) }` built at
                # `Box<Option<PosInt>>` raised nothing at all, while the
                # concrete spelling of the same program was refuted
                # (PR #1420 review).  A constructor field is not a
                # function boundary, so nothing guards it.
                self._check_nested_refinement_obligation(
                    decl, arg,
                    self._nested_refinement_formal(arg, field_ty),
                    smt, path.env, path.facts,
                    site="constructor field",
                )
        else:
            # `Tuple` (and any other built-in carrier) is NOT user-
            # registered, so `_lookup_constructor_info` is None and the
            # field-obligation loop above is skipped — which left a refined
            # component built in value / call-argument / return position
            # UNobligated, a false Tier-1 / silent negative (the user-ADT
            # case above already obligates its fields).  Recover the
            # component *target* types from the construction site's expected
            # type and obligate each refined / @Nat component, mirroring the
            # field path (#746; PR-review-found gap, the #758 analogue for
            # refinement components).  guarded=False — codegen does not
            # component-guard a tuple value.
            target = self._target_type_of(expr)
            if isinstance(target, RefinedType):
                # A refinement OVER a tuple (`{ @Tuple<PosInt, Int> | P }`)
                # hides the `Tuple` base, so unwrap it before reading the
                # component types — else the refined components are
                # statically UNobligated (a false Tier-1, though codegen
                # runtime-guards them) (CR PR-review).
                target = target.base
            comp_types = (
                target.type_args
                if isinstance(target, AdtType)
                and len(target.type_args) == len(expr.args)
                else ()
            )
            # One descent, shared with the container walk and with the
            # enclosing `let`'s declared type: each of the three routes
            # can reach the same component, and a second recording of one
            # obligation inflates `len(obligations)`.  The guardedness
            # each arm claims is per SITE, from the two rosters above,
            # rather than restated at each call.
            for arg, comp_ty in zip(expr.args, comp_types):
                # One descent, shared with the container walk and
                # with the enclosing `let`'s declared type: each of
                # the three routes can reach the same component, and
                # a second recording of one obligation inflates
                # `len(obligations)`.  Guardedness is per SITE, from
                # the rosters, rather than restated at each call.
                self._obligate_construction_component(
                    decl, arg, comp_ty, smt, path.env, path.facts,
                    site="tuple component",
                )
                # #1410 (PR review F3), the built-in carrier's twin: a
                # tuple component whose own type writes a refinement on
                # a component of ITS structure.  Construction guards no
                # component, so unguarded.
                self._check_nested_refinement_obligation(
                    decl, arg, comp_ty, smt, path.env, path.facts,
                    site="tuple component",
                )
        for arg in expr.args:
            yield arg, path

    def _binding_qualified_call(
        self, decl: ast.FnDecl, expr: ast.QualifiedCall, path: _Path, smt: SmtContext,
    ) -> Iterator[tuple[ast.Node, _Path]]:
        # Effect operations (e.g. `IO.sleep : Nat -> Unit`) narrow an
        # @Int argument into a @Nat formal just like a plain call.
        op = self.env.lookup_effect_op(expr.name, qualifier=expr.qualifier)
        param_types = getattr(op, "param_types", None)
        if param_types is not None:
            # Guardedness is the BARE arm's rule, on the same key (#1268).
            # The QUALIFIED spelling is the same operation at the same
            # boundary — codegen's `State.put` / `Exn.throw` arms
            # synthesize a bare node and delegate to the very dispatcher
            # that emits the guards — so the two spellings must record
            # identical statuses or the obligation stream says the
            # boundary moved when only the syntax did.  This arm still
            # said "codegen does NOT yet guard effect-op arguments",
            # stale since #1203 gave `State`'s write boundaries their
            # guards and false again since #1268 gave `throw`'s payload
            # the sign guard AND the predicate guard: `Exn.throw(v)` was
            # guarded at run time and disclosed E504/E506 as if it were
            # not.  The qualifier NAMES the effect, so `op.parent_effect`
            # is exactly the bare arm's resolved answer with no
            # innermost-handler search needed.  Everything else stays the
            # #754 unguarded class (`IO.sleep`'s `@Nat` formal, a
            # user-declared effect's op) and discloses honestly.
            op_effect = getattr(op, "parent_effect", None)
            op_site = ("State-op argument" if op_effect == "State"
                       else "effect-operation argument")
            # The SHARED pair, not a local copy of it.  A concretely-@Nat
            # formal obligates directly (#552); a generic (TypeVar)
            # formal — `E<T>.wait` instantiated as `E<Nat>` — is resolved
            # via the checker's recorded instantiated target
            # (`_nat_binding_target`, #747), as for generic constructor
            # fields; and a refined formal obligates its predicate
            # refined-FIRST (#746), the side-table recovering a generic
            # formal instantiated to a RefinedType.  Routing through
            # `_obligate_binding_triple` means the arms cannot drift
            # apart by omission (PR #1325 review).
            for arg, formal in zip(expr.args, param_types):
                # Guardedness is PER FORMAL since #754.  Two routes reach
                # a guard and they answer different questions: `State`
                # and `Exn` are guarded whatever their formal says,
                # because their formal IS a type variable and the cell
                # supplies the width; every other operation is guarded
                # exactly when its DECLARED formal resolves to a concrete
                # `@Nat` or `@Int`, which is the condition codegen's
                # `_guard_effect_op_arg` reads off the same registry.  A
                # generic formal instantiated to `@Nat` at this call site
                # is obligated (the side-table sees it) and NOT guarded
                # (the declaration codegen reads does not), so the two
                # must be asked separately rather than folded into one
                # per-operation flag.
                self._obligate_binding_triple(
                    decl, arg, formal, smt, path.env, path.facts,
                    site=op_site,

                    # #1268 gave the `throw` payload the refinement
                    # predicate, and #1439 the `State` write boundaries
                    # — the init, `put`'s argument, and a clause's
                    # `with @T = …` override — so both write families
                    # now lower it.  Read from the shared site table
                    # rather than restated here, so the classification
                    # and the emitter move together.
                )
        for arg in expr.args:
            yield arg, path

    def _binding_block(
        self, decl: ast.FnDecl, expr: ast.Block, path: _Path, smt: SmtContext,
    ) -> Iterator[tuple[ast.Node, _Path]]:
        cur_env = path.env
        # Block-local assumptions: a refined/@Nat slot bound by a let or
        # destructure in this block seeds its *source* type's invariant
        # here, so a later re-narrowing in the same block can discharge
        # against it (#746).  We copy rather than mutate the shared
        # `path.facts` list: a seeded fact is valid only within this
        # block's scope — leaking it into a sibling scope (e.g. across
        # match arms, which share the caller's `path.facts`) would be
        # unsound (a fact established on one arm's binding does not hold on
        # another's).
        block_assumptions = list(path.facts)
        for stmt in expr.statements:
            # Each statement is read on the path so far, the block-local
            # list included: a `let`'s or a destructure's value before its
            # binders are pushed, and a statement-position expression, walked
            # for @Nat narrowing obligations
            # (test_narrow_stmt_position_obligated).
            yield stmt, _Path(block_assumptions, cur_env)
            if isinstance(stmt, ast.LetStmt):
                # Site 1: `let @Nat = <Int>` / `let @Refined = <value>`.
                let_ty = self._written_type(stmt.type_expr)
                # Refined-first: a refinement-over-@Nat let discharges its
                # full predicate (`>= 0 && P`) rather than only `>= 0` via
                # the nat path; a bare @Nat let stays on the nat path (R9).
                if (let_target := self._refined_site(
                        stmt.value, let_ty)) is not None:
                    self._check_refined_binding_obligation(
                        decl, stmt.value, let_target, smt, cur_env,
                        block_assumptions,
                        site="let binding",
                    )
                elif self._head_rows(stmt.value, "nat_bind"):
                    self._check_nat_binding_obligation(
                        decl, stmt.value, smt, cur_env, block_assumptions,
                        site="let binding",
                    )
                elif isinstance(let_ty, AdtType) and let_ty.type_args:
                    # A CONTAINER let: the scalar arms above see a
                    # `Map`/`Array`/`Tuple` and decline, so before #1426's
                    # third pass the component a container was declared to
                    # hold was obligated only when the value's own node
                    # carried a recorded target.  The declared type is
                    # threaded down instead, which reaches the shapes
                    # where the table is silent (a nested literal's inner
                    # element, a `map_insert` value).
                    self._obligate_construction_component(
                        decl, stmt.value, let_ty, smt, cur_env,
                        block_assumptions, site="let binding",
                    )
                # #1410 (PR review F4b): a `let` whose declared type writes
                # a refinement on a COMPONENT publishes that claim to every
                # later reader of the slot, and nothing established it —
                # `let @Option<PosInt> = mkint(x)` was Tier-1 clean, exit 0,
                # and refuted at run time.  Obligated here so the slot's
                # declared type is a fact by the time anything reads it.
                # Alongside the arms above, not in the chain: they claim the
                # let type's HEAD, this one what its structure contains.
                # `guarded=False` for the reason the refined arm above is
                # also False: codegen's component decomposition runs at a
                # FUNCTION boundary, and a `let` is not one.  Deriving the
                # flag from the target type claimed a runtime check for a
                # `let @Tuple<PosInt, Int>` that nothing at that site
                # emits — the #1362 shape, and inconsistent with its own
                # neighbour three lines up (PR #1420 review).
                self._check_nested_refinement_obligation(
                    decl, stmt.value, let_ty, smt, cur_env,
                    block_assumptions, site="let binding",
                )
                # Rebind the let slot in cur_env so a later obligation
                # translates against this value, not a stale outer binding
                # of the same slot name.  When the RHS translates, `val` is
                # its exact term — and `translate_expr` already asserts a
                # refined-return predicate / `declare_nat`'s `>= 0` on a
                # call result (#746), so a later re-narrowing of the bound
                # slot (`let @NonNeg = @PosInt.0` after `let @PosInt =
                # mk()`) discharges with no extra seeding here.  An
                # untranslatable RHS (e.g. `let @Int = E.next(())`) falls
                # back to a fresh slot var carrying its type invariant only,
                # so the stale outer binding is never reused for a later
                # obligation — mirrors the destructure path (PR #748).  We
                # deliberately do NOT seed the resolved source type over a
                # fresh fallback var: a fresh var is disconnected from the
                # value, so asserting its declared type would be an
                # unchecked assumption (and the checker types `0 - 5` as
                # `Nat`, so `>= 0` over the value `-5` would vacuously
                # discharge later obligations).
                bound = self._apply_let_binding(
                    stmt, smt, cur_env,
                    policy=BlockBindingPolicy.FRESH_VAR,
                )
                if bound is not None:  # FRESH_VAR never halts
                    cur_env = bound
            elif isinstance(stmt, ast.LetDestruct):
                for te in stmt.type_bindings:
                    self._discharge_walked_rows(decl, te)
                # `let Tuple<@Nat, ...> = <source>`.  A literal-constructor
                # source (`Tuple(<Int>, ...)`) pairs each binding with a
                # translatable sub-expression, obligated directly; a
                # non-literal source (#747 site 2) is projected
                # component-wise out of the translated RHS, now that the
                # SMT layer models a tuple as a projectable datatype.
                lit_args: tuple[ast.Expr, ...] = ()
                if (isinstance(stmt.value, ast.ConstructorCall)
                        and stmt.value.name == stmt.constructor):
                    lit_args = stmt.value.args
                    for te, sub in zip(stmt.type_bindings, lit_args):
                        comp_ty = self._written_type(te)
                        # #746: a refined tuple component obligates its
                        # sub-expression against the predicate (refined-
                        # first, mirroring the let site).
                        comp_target = (self._binder_target(te, comp_ty)
                                       or self._refined_site(sub, comp_ty))
                        if comp_target is not None:
                            if self._narrowing_binder(
                                    decl, te, "refine_bind",
                                    self._narrows_into_refined(sub, comp_target)):
                                self._check_refined_binding_obligation(
                                    decl, sub, comp_target, smt, cur_env,
                                    block_assumptions,
                                    site="tuple destructure",
                                )
                                self._leave_binder_rows(decl, te, "refine_bind")
                        elif ((self._binder_rows(te, "nat_bind")
                               or self._head_rows(sub, "nat_bind"))
                              and self._narrowing_binder(
                                  decl, te, "nat_bind",
                                  self._narrows_into_nat(sub))):
                            self._check_nat_binding_obligation(
                                decl, sub, smt, cur_env, block_assumptions,
                                site="tuple destructure",
                            )
                else:
                    # Non-literal source (#747): project the tuple
                    # components out of the translated RHS and obligate
                    # each @Nat narrowing.
                    self._obligate_destructure_narrowings(
                        decl, stmt, smt, cur_env, block_assumptions)
                # Rebind every destructured slot in cur_env so a later
                # obligation translates against the destructured value, not
                # a stale outer binding of the same slot name (PR #748).  A
                # literal component is translated in the *outer* env first
                # (avoiding same-type self-shadowing); a non-literal source —
                # or a component the SMT layer can't translate — falls back
                # to a fresh slot var carrying only its type invariant, so
                # the stale outer binding is never reused.
                #
                # #746: alongside the rebind, seed the bound slot's *source*
                # component type fact into the block assumptions so a later
                # re-narrowing of that slot can discharge.  The fact is read
                # from the RHS's resolved type — its constructor's field
                # `i`, instantiated against it (`src_args`) — and is
                # only seeded when (a) the source value PROVABLY has that
                # type and (b) the component is non-literal — see the gate
                # below.  It is never the (possibly-unproven) target
                # sub-pattern type, so a component whose source genuinely
                # lacks the fact still obligates and (correctly) errors.
                src_tuple_ty = self._resolved_type_of(stmt.value)
                if isinstance(src_tuple_ty, RefinedType):
                    # A refined tuple source (`{ @Tuple<PosInt, Int> | P }`)
                    # hides the `Tuple` base; unwrap it so the component
                    # source facts are seeded — else a later re-narrowing of
                    # a component (`@PosInt.0` into `@NonNeg`) wrongly errors
                    # E505 for want of the invariant the source carries (CR
                    # PR-review).
                    src_tuple_ty = src_tuple_ty.base
                # Binding i is the constructor's field i: its type is
                # the field's declared type instantiated against the
                # source's arguments, not argument i — which it is only
                # for a `Tuple`.  Read by index, `MkBox(Int, T)` bound
                # from a `Box<Nat>` seeded the `Int` field with `Nat`'s
                # `>= 0` and PROVED a later `let @Nat = @Int.0` at Tier 1
                # (PR #1537 review).
                src_ctor = self._destructure_ctor_name(stmt, src_tuple_ty)
                src_args = (
                    self._instantiated_field_types(src_ctor, src_tuple_ty)
                    if src_ctor is not None
                    and isinstance(src_tuple_ty, AdtType)
                    else None
                ) or ()
                # A source whose declared type the value PROVABLY has — a
                # `SlotRef` (a param/let access, guaranteed by R1's param-
                # assume / the let's own checked binding) or a call (its
                # callee discharged the return type) — lets us seed the
                # source component type's fact (below).  A literal
                # `ConstructorCall`, an `if`/`match`, or an arithmetic
                # source is EXCLUDED: the checker types those optimistically
                # (e.g. `Tuple(0 - 5, ...)` and `if ... Tuple(0 - 1, ...)`
                # are both typed `Tuple<Nat, Nat>`), embedding a deferred,
                # still-unproven narrowing — seeding `Nat`'s `>= 0` over the
                # value `-5`/`-1` would assert a falsehood and vacuously
                # discharge every later obligation.
                source_guaranteed = isinstance(
                    stmt.value,
                    (ast.SlotRef, ast.FnCall, ast.ModuleCall),
                )
                # #1413: the THIRD reader.  "A call — its callee
                # discharged the return type" is precisely the premise
                # disclosure withdraws, so a guaranteed source is not
                # guaranteed when this run disclosed it.  A `SlotRef`
                # source is answered by its TERM (translating one is an
                # env lookup, recording no obligation) and a call by its
                # callee, which covers a forwarding wrapper too; the
                # translation is skipped outright unless some disclosure
                # is live, so a clean program pays nothing.
                src_term = None
                if source_guaranteed and self._disclosure_is_live(smt):
                    src_term = (
                        smt.translate_expr(stmt.value, cur_env)
                        if isinstance(stmt.value, ast.SlotRef) else None
                    )
                pushed: list[tuple[str, object]] = []
                seeds: list[object] = []
                for i, te in enumerate(stmt.type_bindings):
                    type_name = smt._type_expr_to_slot_name(te)
                    if type_name is None:
                        continue
                    slot_val: object | None = None
                    if i < len(lit_args):
                        # Literal component: exact value; no seed needed.
                        slot_val = self._literal_component(
                            smt, lit_args[i], te, cur_env)
                    if slot_val is None:
                        # Non-literal / untranslatable component: a fresh var
                        # invalidates the stale outer binding (PR #748).
                        slot_val = self._fresh_slot_var(smt, te)
                        if slot_val is not None:
                            # #1897: a narrowed component is the narrowed
                            # value, whatever stands in for it here.
                            self._note_narrowed_binder(
                                stmt.value, ((stmt.constructor, i),),
                                slot_val, smt)
                    if slot_val is not None:
                        pushed.append((type_name, slot_val))
                        # #746: seed the source component type's fact over
                        # the bound var, so a later re-narrowing of this slot
                        # (`let @NonNeg = @PosInt.0`) discharges against it.
                        # Only for a guaranteed source and a non-literal
                        # component (a literal's slot var is its exact value,
                        # which carries its own entailments) — never the
                        # (possibly-unproven) target sub-pattern type, so a
                        # component whose source genuinely lacks the fact
                        # still obligates and (correctly) errors.
                        if (source_guaranteed and i >= len(lit_args)
                                and i < len(src_args)):
                            comp_fact = self._term_source_fact(
                                smt, src_args[i], slot_val)
                            if comp_fact is not None:
                                # Through the shared gate.  Withholding
                                # moves a BLOCK-scoped seed onto a
                                # FUNCTION-scoped list, which widens only
                                # the second (tainted) attempt — the one
                                # whose sole outcome is a `disclosed`
                                # demotion.  A fact leaking past its block
                                # can therefore cost a Tier-1 proof
                                # elsewhere in the function, never grant
                                # one; the arm facts have been carried the
                                # same way since #1363.  What it holds
                                # apart is stamped at the value's exit,
                                # where the component is bound (#1925).
                                with smt.stamped_at(stmt.value, entry=False):
                                    seeds.extend(self._established_facts(
                                        [comp_fact], source=stmt.value,
                                        term=src_term, smt=smt))
                for tn, sv in pushed:
                    cur_env = cur_env.push(tn, sv)
                block_assumptions.extend(seeds)
            # #804: a bare assert/assume contributes its predicate as a fact
            # for LATER siblings (the assume-half of the WP rule).  Appended
            # to the block-local `block_assumptions` copy — positional (later
            # statements + trailing expr only) and block-scoped (the copy is
            # discarded at block exit, so a branch fact never leaks).
            fact = self._assumed_block_fact(stmt, smt, cur_env)
            if fact is not None:
                block_assumptions.append(fact)
        yield expr.expr, _Path(block_assumptions, cur_env)

    def _binding_match(
        self, decl: ast.FnDecl, expr: ast.MatchExpr, path: _Path, smt: SmtContext,
    ) -> Iterator[tuple[ast.Node, _Path]]:
        # The rows below the heads of the arms' binders are decided in their
        # arms, so they are marked before the scrutinee's position is met.
        arm_rows = self._arm_below_head_rows(expr)
        yield expr.scrutinee, path
        scrutinee_z3 = smt.translate_expr(expr.scrutinee, path.env)
        for index, match_arm in enumerate(expr.arms):
            # #1403: through the one arm-context derivation.  Its
            # untranslatable case is what fixes this walk's own defect —
            # it minted the fresh binders UNTRACKED, so
            # `_contains_opaque_shadow` could not see them, the gate that
            # filters refutations never engaged, and a correct program was
            # refused E505 on a placeholder Z3 was free to pick a
            # violating value for.
            #
            # Prove the arm's @Nat narrowing obligations AND walk its body
            # under the arm's discriminant condition.  A sub-pattern field
            # accessor is only read when the arm is taken, so discharging
            # it must assume the constructor matched — otherwise Z3 may
            # witness a negative payload in a branch that never reads it,
            # a false E503 (CR #756).  An irrefutable pattern has no
            # discriminant of its own; after an exact earlier arm it
            # carries that arm's negation (#1576).
            arm = self._enter_match_arm(
                expr.scrutinee, scrutinee_z3, match_arm.pattern,
                smt, path.env,
                earlier=[a.pattern for a in expr.arms[:index]],
                body=match_arm.body,
            )
            arm_env = arm.env
            with smt.branch(arm.condition):
                # Site 4: top-level `match <value> { @Nat / @Refined -> }`.
                arm_assumptions = list(path.facts)
                if isinstance(match_arm.pattern, ast.BindingPattern):
                    pat_ty = self._written_type(match_arm.pattern.type_expr)
                    # Refined-first (R9): a refinement-over-@Nat bind
                    # discharges its full predicate, not only `>= 0`.
                    narrows = False
                    if (pat_target := self._binder_target(
                            match_arm.pattern, pat_ty)) is not None:
                        narrows = self._narrows_into_refined(
                            expr.scrutinee, pat_target)
                    if pat_target is not None and self._narrowing_binder(
                            decl, match_arm.pattern, "refine_bind", narrows):
                        self._check_refined_binding_obligation(
                            decl, expr.scrutinee, pat_target, smt, path.env,
                            path.facts, site="match binding",
                        )
                    elif (pat_target is None
                            and self._binder_rows(match_arm.pattern, "nat_bind")
                            and self._narrowing_binder(
                                decl, match_arm.pattern, "nat_bind",
                                self._narrows_into_nat(expr.scrutinee))):
                        self._check_nat_binding_obligation(
                            decl, expr.scrutinee, smt, path.env,
                            path.facts, site="match binding",
                        )
                elif isinstance(match_arm.pattern, ast.ConstructorPattern):
                    # Site 1 (#747): @Nat sub-patterns narrowing a
                    # non-@Nat ADT field — the @Int payload of
                    # `Some(@Nat.0)` on an `Option<Int>` scrutinee.
                    #
                    # This OBLIGATES; the facts each bound field carries
                    # from its source type come from `arm_ctx`, which is
                    # where every consumer now gets them.  They used to be
                    # returned from here as well, so the same derivation
                    # ran twice for this one walk and once for everybody
                    # else — which is how three readers came to disagree
                    # about what an arm establishes (#1403).
                    self._obligate_subpattern_narrowings(
                        decl, expr.scrutinee, scrutinee_z3,
                        match_arm.pattern, smt, path.env, path.facts,
                    )
                if arm_rows is not None:
                    # #1542 rule 3: under the same facts as the head
                    # narrowings above.
                    self._note_arm_below_head(
                        arm_rows[index], expr.scrutinee, scrutinee_z3, path,
                        smt)
                # A downstream narrowing that depends on a binding's own
                # invariant discharges from the arm's facts instead of
                # reporting a false E503 (CR).
                self._discharge_pattern_walks(decl, match_arm.pattern)
                arm_assumptions = arm.assuming(arm_assumptions)
                yield match_arm, _Path(arm_assumptions, arm_env)

    def _binding_array(
        self, decl: ast.FnDecl, expr: ast.ArrayLit, path: _Path, smt: SmtContext,
    ) -> Iterator[tuple[ast.Node, _Path]]:
        # Every element obligation at this construction position —
        # refined predicate and `@Nat` narrowing — goes through the
        # one typed descent, refined-FIRST (R9).  Recording any of them here
        # instead would be a SECOND route to the same obligation: the
        # enclosing `let` reaches these same nodes through its declared
        # type, which is the only source that survives for a nested
        # literal or a `map_insert` value, and two routes recording one
        # obligation inflates `len(obligations)`.
        target = self._target_type_of(expr)
        base = target.base if isinstance(target, RefinedType) else target
        elem_ty = (
            base.type_args[0]
            if isinstance(base, AdtType) and base.name == "Array"
            and base.type_args
            else None
        )
        if elem_ty is not None:
            for elem in expr.elements:
                self._obligate_construction_component(
                    decl, elem, elem_ty, smt, path.env, path.facts,
                    site="array element",
                )
        for elem in expr.elements:
            yield elem, path

    def _binding_handle(
        self, decl: ast.FnDecl, expr: ast.HandleExpr, path: _Path, smt: SmtContext,
        cells: list[Type | None],
    ) -> Iterator[tuple[ast.Node, _Path]]:
        # #1445/#1448: the clause BINDERS, before anything else in
        # this arm — they are obligated whether or not the handler
        # declares state, and an `Exn` handler declares none.
        self._obligate_clause_binder(decl, expr, smt)
        for clause in expr.clauses:
            if clause.params:
                self._discharge_walked_rows(decl, clause.params[0])
        # #779: state-init and BODY are enclosing-scope code; clause
        # bodies and state updates bind the operation's fresh
        # parameters (and the handler state slot), so they walk under
        # the empty fresh-scope env, as the primitive-op and calls walks
        # read them (`_path_handle`).
        if expr.state is not None:
            # #1203: the state-init BINDS into the state CELL — whose
            # type is the effect's `State<T>` type argument, NOT the
            # declared `with` annotation (the checker rejects a
            # concrete mismatch as E336 (#1206), but a generic
            # handler's TypeVar cell defers that check and the
            # divergence can reappear at instantiation, so the
            # obligations keep keying off the cell; pre-E336, keying
            # off the annotation let `(@Int = <neg>)` on a
            # `State<Nat>` handler bypass the obligation entirely —
            # PR #1202 adversarial round).  Same refined/nat pair as a let binding,
            # at enclosing-scope precision (a `requires` can prove it
            # Tier-1).  Codegen guards the init store, so guarded=True
            # for the sign-bit pair; the refined predicate has NO
            # handler-boundary guard, so that arm discloses honestly.
            self._check_state_decl_divergence(decl, expr)
            state_ty = self._handler_cell_type(expr)
            self._obligate_binding_triple(
                decl, expr.state.init_expr, state_ty, smt, path.env,
                path.facts, site="handler state init",

            )
            yield expr.state, path
        # The handled effect's NAME wraps the BODY walk ONLY — the
        # checker marks the effect handled around `_synth_expr(body)`
        # alone (control.py: the state init and the clauses are
        # checked BEFORE the push), so a bare `put` in a nested
        # handler's init or clause body belongs to the ENCLOSING
        # context.  Round-9 review: the wider push claimed the
        # builtin State guard for an init/clause put the checker
        # typed as a user effect's op.  `_verify_fn` resets the
        # stack per function as leak insurance.
        if isinstance(expr.effect, ast.EffectRef):
            self._walk_handled_effects.append(expr.effect.name)
        try:
            yield expr.body, path
        finally:
            if isinstance(expr.effect, ast.EffectRef):
                self._walk_handled_effects.pop()
        cell_ty = self._handler_cell_type(expr)
        # The resume obligation below is builtin-State-specific: its
        # guarded=True promise is the STATE clause inlining's wrapper.
        # A user effect declaring an op named `get` gets no such
        # guard, so it must not enter this arm (round-4 review).
        is_builtin_state = (
            isinstance(expr.effect, ast.EffectRef)
            and expr.effect.name == "State"
        )
        for clause in expr.clauses:
            # #1203: a State GET clause's tail `resume(v)` is the op's
            # cell-typed RESULT — obligate a narrowing resume
            # value here, where the effect identity is known (the
            # FnCall walk cannot see the enclosing handler).  Fresh
            # clause scope: slot-dependent values record Tier-3,
            # guarded=True (codegen wraps the get-clause body's net
            # value — run-differential-backed).
            if (is_builtin_state and cell_ty is not None
                    and clause.op_name == "get"):
                r_arg = self._tail_resume_value(clause.body)
                if r_arg is not None:
                    resumed = _Path.fresh()
                    self._obligate_binding_triple(
                        decl, r_arg, cell_ty, smt, resumed.env, resumed.facts,
                        site="State-op resume",

                    )
            cells.append(cell_ty)
            try:
                yield clause, _Path.fresh()
            finally:
                cells.pop()

    def _binding_clause(
        self, decl: ast.FnDecl, clause: ast.HandlerClause, path: _Path,
        smt: SmtContext, cell_ty: Type | None,
    ) -> Iterator[tuple[ast.Node, _Path]]:
        # A clause's body and its `with` update are read on fresh paths
        # (`_Path.fresh()`, which its handler's step gives it), and the
        # update's own obligation is checked between them.
        yield clause.body, path
        if clause.state_update is not None:
            # #1203: `with @T = <expr>` WRITES the state cell — the
            # same binding triple against the CELL type (preferring
            # the effect's `State<T>` argument over the declared
            # annotation, as at the init), under the fresh clause
            # env (slot-dependent updates record Tier-3; a
            # literal-negative is loud).
            upd_ty = (cell_ty if cell_ty is not None
                      else self._written_type(
                          clause.state_update[0]))
            written = _Path.fresh()
            self._obligate_binding_triple(
                decl, clause.state_update[1], upd_ty, smt,
                written.env, written.facts, site="handler state update",

            )
            yield clause.state_update[1], _Path.fresh()

    def _is_opaque_shadow(self, term: z3.ExprRef) -> bool:
        """True iff *term* is a fresh const pushed to shadow a stale outer slot
        for an untranslatable ``let`` / destructure (#680 review).  An
        obligation over such an unknown value must fall to Tier-3 — it can be
        neither proven safe nor treated as a real counterexample (a stale
        outer's facts must not discharge it)."""
        return any(term.eq(s) for s in self._opaque_shadows)

    def _contains_opaque_shadow(self, term: z3.ExprRef) -> bool:
        """True iff *term* IS, or structurally CONTAINS, an opaque shadow const
        (#680 review).  :py:meth:`_is_opaque_shadow` matches only a direct
        operand; a compound divisor like ``shadow + 1`` embeds the shadow, so
        its value is equally unknown and must fall to Tier-3 rather than yield
        a spurious Z3 counterexample (``shadow = -1`` ⇒ ``shadow + 1 = 0``)."""
        if self._is_opaque_shadow(term):
            return True
        return any(self._contains_opaque_shadow(c) for c in term.children())

    def _refuted_only_over_a_placeholder(
        self,
        smt: SmtContext,
        value: object,
        violation: object,
        result: SmtResult,
        assumptions: list[object],
        *,
        in_range: bool = False,
    ) -> bool:
        """Whether a failed narrowing of *value* was refuted only over a
        placeholder, so it is Tier 3 rather than a violation (#1480 review).
        *in_range* is the row's own query's (`SmtContext.check_valid`).

        The `@Nat` narrowing's twin of the #1460 re-ask
        `_check_refined_binding_obligation` makes: a *value* that is, or
        embeds, a placeholder a walk bound for a `let`, destructure or
        `match` binder whose value does not translate (`_opaque_shadows`)
        names no value the program produces, so its countermodel is not a
        violation unless *violation* holds for EVERY value the placeholder
        could take.  The narrowing's own runtime guard is the check.  #1480
        records narrowings in a `requires`, an `ensures` and a measure, where
        a `match` over a value that does not translate reaches one.
        """
        if result.status == "verified" or not self._contains_opaque_shadow(
                value):
            return False
        return smt.check_valid(
            violation, list(assumptions),
            in_range=in_range).status != "verified"

    @contextlib.contextmanager
    def _deciding(
        self, smt: SmtContext, kind: ObligationKind, node: ast.Node, *,
        inclusive: bool,
    ) -> Iterator[None]:
        """Decide the *kind* row at *node* in the block: its queries are made
        at the row's point (`SmtContext.at_row`), and are about it."""
        with self._about(kind, node), smt.at_row(node, inclusive=inclusive):
            yield

    def _about(
        self, kind: waiting.AskedKind, node: ast.Node,
    ) -> contextlib.AbstractContextManager[None]:
        """The scope of what the solver is asked of the *kind* obligation at
        *node* (#2145), which stands where its record does
        (:meth:`_located_at`)."""
        return waiting.about(
            kind, self._current_file, self._located_at(node))

    def _about_call(
        self, precondition: ast.Contract, call: ast.Node,
    ) -> contextlib.AbstractContextManager[None]:
        """The scope of what the solver is asked of *precondition* at *call*:
        the call's own obligation, where it has one.  A call in a callee's
        contract or in a refinement predicate has none here
        (:meth:`_record_call_obligations`), so what is asked of it is part of
        what it is translated for."""
        if (self._repeats_predicate_call(call)
                or self._call_pre_rows(precondition, call) == []):
            return contextlib.nullcontext()
        return self._about("call_pre", call)

    @contextlib.contextmanager
    def _asking_of(self, name: str, node: ast.Node) -> Iterator[None]:
        """The solver is asked, in the block, about the declaration *name*,
        as the program writes the name (:meth:`displayed`)."""
        if self._linked is not None and "$" in name:
            from vera.binding import display_link_names
            [name] = display_link_names([name], self._fn_source_names())
        with waiting.asking(waiting.Asked(
                name, "body", self._current_file, 0, 0, self.timeout_ms).at(
                "body", self._current_file, _site_span(node))):
            yield

    def _check_subtraction_obligation(
        self,
        decl: ast.FnDecl,
        expr: ast.BinaryExpr,
        smt: SmtContext,
        slot_env: SlotEnv,
        assumptions: list[object],
    ) -> None:
        """Discharge the ``lhs >= rhs`` obligation at a single site.

        On success, records a ``verified`` obligation (Tier 1).  On failure,
        records a ``violated`` obligation and emits an E502 error with a Z3
        counterexample.  Path conditions in
        ``smt._path_conditions`` are picked up automatically by
        :py:meth:`SmtContext.check_valid`.
        """
        with self._deciding(
                smt, "nat_sub", expr, inclusive=False):  # #1925
            lhs = smt.translate_expr(expr.left, slot_env)
            rhs = smt.translate_expr(expr.right, slot_env)
            if lhs is None or rhs is None:  # standard path under the #779 empty env
                self._record_obligation(decl.name, "nat_sub", expr, "tier3")
                return
            if self._is_opaque_shadow(lhs) or self._is_opaque_shadow(rhs):
                # An operand is an opaque shadow (an untranslatable let that
                # rebound a stale outer slot): its value is unknown, so Tier-3
                # rather than a false E502 on the unconstrained shadow.
                self._record_obligation(decl.name, "nat_sub", expr, "tier3")
                return

            obligation = lhs >= rhs
            # #1928: a `Nat` row asks what a type states of a value, so it
            # requires a call's whole guard, the range parts included.
            result = smt.check_valid(obligation, list(assumptions), in_range=True)

            if (
                result.status != "verified"
                and (self._contains_opaque_shadow(lhs)
                     or self._contains_opaque_shadow(rhs))
                and smt.check_valid(
                    lhs < rhs, list(assumptions), in_range=True).status
                != "verified"
            ):
                # A compound operand embeds an opaque shadow (`shadow + 1`): the
                # `lhs >= rhs` counterexample depends on the unknown shadow, and
                # `lhs < rhs` isn't valid either, so Tier-3 — not a false E502.
                # The direct-shadow guard above catches only a bare operand (#680
                # review, the subtraction analogue of the compound-divisor fix).
                self._record_obligation(decl.name, "nat_sub", expr, "tier3")
                return

            if result.status == "verified":
                self._record_obligation(decl.name, "nat_sub", expr, "verified")
            elif result.status == "violated":
                self._record_obligation(
                    decl.name, "nat_sub", expr, "violated",
                    error_code="E502",
                    counterexample=result.counterexample,
                )
                self._report_underflow(
                    decl, expr, result.counterexample,
                    clause=self._discharging_clause(
                        smt, obligation, assumptions, result.counterexample,
                        site_env=slot_env,
                        exprs=(ast.BinaryExpr(
                            ast.BinOp.GE, expr.left, expr.right),)))
            else:
                # Solver timeout — or #1199's "opaque" (the goal mentions an
                # effect-op stand-in), which is plain Tier-3, not a timeout.
                self._record_undecided_safety(
                    decl, "nat_sub", expr, result,
                    subject=f"Subtraction in '{decl.name}'",
                    otherwise="tier3" if result.status == "opaque" else "timeout",
                )

    def _check_div_zero_obligation(
        self,
        decl: ast.FnDecl,
        expr: ast.BinaryExpr,
        smt: SmtContext,
        slot_env: SlotEnv,
        assumptions: list[object],
    ) -> None:
        """Discharge the ``divisor != 0`` obligation at one ``/``/``%`` site (#680).

        Integer division/modulo by zero is Tier-1-decidable (the divisor is
        a concrete integer term), so this mirrors
        :py:meth:`_check_subtraction_obligation`: ``verified`` →
        ``tier1_verified``, ``violated`` → loud E526 with a counterexample,
        solver ``unknown`` → Tier 3.  Two early exits keep it sound without
        false positives: a Real-sorted (float) divisor is skipped — ``f64.div``
        by zero yields inf/NaN, not a trap — and an untranslatable divisor
        falls to Tier 3 (the codegen ``divide_by_zero`` trap is the guard).
        Path conditions in ``smt._path_conditions`` are picked up
        automatically by :py:meth:`SmtContext.check_valid`.
        """
        with self._deciding(
                smt, "div_zero", expr, inclusive=False):  # #1925
            # Float division (Real-sorted) does not trap on a zero divisor —
            # `f64.div` yields inf/NaN.  Exempt it up front by the divisor's
            # *resolved type*, BEFORE the None / opaque-shadow recordings below: an
            # untranslatable or destructured `@Float64` divisor never reaches the
            # later Real-sort check, so without this it would get a bogus `div_zero`
            # obligation (#680 review, PR #778).
            divisor_ty = self._resolved_type_of(expr.right)
            if divisor_ty is not None and self._is_float64_type(divisor_ty):
                return
            divisor = smt.translate_expr(expr.right, slot_env)
            if divisor is None:
                # Untranslatable divisor — no Tier-1 term to check; the runtime
                # `divide_by_zero` trap is the guarantee.
                self._record_obligation(decl.name, "div_zero", expr, "tier3")
                return
            if self._is_opaque_shadow(divisor):
                # The divisor is an opaque shadow (an untranslatable let that
                # rebound a stale outer slot): its value is unknown, so Tier-3 —
                # a stale outer's `requires(... != 0)` must not falsely discharge
                # it, and its unconstrained zero is not a real counterexample.
                self._record_obligation(decl.name, "div_zero", expr, "tier3")
                return
            if divisor.sort() != z3.IntSort():
                # Float division (Real sort) does not trap on a zero divisor —
                # `f64.div` produces inf/NaN.  Not a primitive-safety obligation.
                return

            obligation = divisor != z3.IntVal(0)
            result = smt.check_valid(obligation, list(assumptions))

            if (
                result.status != "verified"
                and self._contains_opaque_shadow(divisor)
                and smt.check_valid(
                    divisor == z3.IntVal(0), list(assumptions),
                ).status != "verified"
            ):
                # The divisor embeds an opaque shadow (`shadow + 1`): `!= 0` is not
                # provable, but neither is `== 0` — the counterexample depends on
                # the unknown shadow, so Tier-3, not a false E526.  `_is_opaque_
                # shadow` above catches only a *direct* shadow operand (#680 review).
                self._record_obligation(decl.name, "div_zero", expr, "tier3")
                return

            if result.status == "verified":
                self._record_obligation(decl.name, "div_zero", expr, "verified")
            elif result.status == "violated":
                self._record_obligation(
                    decl.name, "div_zero", expr, "violated",
                    error_code="E526",
                    counterexample=result.counterexample,
                )
                self._report_div_by_zero(
                    decl, expr, result.counterexample,
                    clause=self._discharging_clause(
                        smt, obligation, assumptions, result.counterexample,
                        site_env=slot_env,
                        exprs=(ast.BinaryExpr(
                            ast.BinOp.NEQ, expr.right, ast.IntLit(0)),)))
            else:
                # Solver timeout — or #1199's "opaque" (the goal mentions an
                # effect-op stand-in), which is plain Tier-3, not a timeout.
                self._record_undecided_safety(
                    decl, "div_zero", expr, result,
                    subject=f"Division in '{decl.name}'",
                    otherwise="tier3" if result.status == "opaque" else "timeout",
                )

    def _check_assert_obligation(
        self,
        decl: ast.FnDecl,
        expr: ast.AssertExpr,
        smt: SmtContext,
        slot_env: SlotEnv,
        assumptions: list[object],
    ) -> None:
        """Discharge the obligation that a body ``assert(P)`` holds (#800, spec
        §6.2.5).

        Two-check, mirroring the index-bounds discharge (#680): prove ``P`` →
        ``verified``; else prove ``¬P`` (``P`` is false in every reachable
        state, so the assert always traps) → loud E507; else Tier 3 (the
        §11.14.1 ``assertion_failed`` check is the runtime guard).  Path conditions
        from enclosing ``if`` / ``match`` branches live in
        ``smt._path_conditions`` and are picked up by ``check_valid``, so a
        branch-guarded assert discharges from its guard.  An untranslatable
        predicate falls to Tier 3, as does solver `unknown` on either check —
        so this kind never records `timeout` (both fold into `tier3_runtime`).
        """
        with self._deciding(
                smt, "assert", expr, inclusive=False):  # #1925
            pred = smt.translate_expr(expr.expr, slot_env)
            if pred is None or pred.sort() != z3.BoolSort():
                # Untranslatable / non-Bool predicate — the runtime trap is the
                # only guarantee.
                self._record_obligation(decl.name, "assert", expr, "tier3",
                                        error_code="E535")
                self._assert_runtime_checked_warning(decl, expr)
                return
            result = smt.check_valid(pred, list(assumptions))
            if result.status == "verified":
                self._record_obligation(decl.name, "assert", expr, "verified")
                return
            if result.status == "ended":
                # Before the negation is asked, here and at each site that
                # asks two questions: ended facts may contradict the path,
                # and a goal they prove is Tier 3, not refuted (#2074).
                self._record_ended(
                    decl, "assert", expr, f"Assertion in '{decl.name}'",
                    closing="Assertion will be checked at runtime.")
                return
            # Not provable.  Is it provably FALSE (the assert can never hold)?
            if smt.check_valid(
                z3.Not(pred), list(assumptions),
            ).status == "verified":
                self._record_obligation(
                    decl.name, "assert", expr, "violated",
                    error_code="E507",
                    counterexample=result.counterexample,
                )
                self._report_assert_violation(decl, expr, result.counterexample)
                return
            # Sometimes true, sometimes false (or solver unknown) → Tier 3.
            self._record_obligation(decl.name, "assert", expr, "tier3",
                                    error_code="E535")
            self._assert_runtime_checked_warning(decl, expr)

    def _assert_runtime_checked_warning(
        self, decl: ast.FnDecl, expr: ast.Expr,
    ) -> None:
        """Spec 6.5's MUST: a runtime-checked contract says so (#1345).

        `requires` and `ensures` have carried this warning since E521/E522/
        E524; `assert` fell to a runtime check silently, so a reader saw the
        tier count move without being told which construct moved it.  Scoped
        to the CONTRACT constructs of Chapter 6 — the primitive-operation
        safety obligations of 6.4.3 (overflow, division, index bounds) are
        not contracts and keep their own reporting.
        """
        self._warning(
            expr,
            f"Cannot statically verify assertion in '{decl.name}'. "
            f"Assertion will be checked at runtime.",
            rationale=(
                "The solver neither proved the predicate nor refuted it, so "
                "the assertion falls to a runtime check that traps if it "
                "fails."
            ),
            spec_ref='Chapter 6, Section 6.5 "Runtime Contract Checking"',
            error_code="E535",
            tier=3,
        )

    def _check_index_bounds_obligation(
        self,
        decl: ast.FnDecl,
        expr: ast.IndexExpr,
        smt: SmtContext,
        slot_env: SlotEnv,
        assumptions: list[object],
    ) -> None:
        """Discharge the ``0 <= i < array_length(arr)`` obligation at one
        ``arr[i]`` site (#680).

        Array length is an *uninterpreted* SMT function, so bounds reasoning
        is beyond the Tier-1 decidable fragment in general (spec §6.4.3,
        #427).  A two-check keeps ``vera verify`` honest without false
        positives on safe-but-dynamic indices:

        1. ``0 <= i && i < length`` valid → **Tier 1** (a literal, refinement,
           precondition, or path condition pins the length);
        2. else ``i < 0 || i >= length`` valid → provably out of bounds →
           **loud E527** (a statically-known length the index exceeds);
        3. else (opaque / dynamic length) → **honest Tier 3**, guarded by the
           codegen ``out_of_bounds`` trap.

        An untranslatable collection / index, or a collection whose Z3 sort
        is not a recognised array sort, also falls to Tier 3.  The
        accumulated array-literal ``length == N`` axiom lives on
        ``smt.solver`` and is visible to :py:meth:`SmtContext.check_valid`;
        ``array_length``'s ``>= 0`` is asserted only when the contract
        itself references ``array_length(...)`` (its absence can only push
        toward Tier 3, never a false E527).
        """
        with self._deciding(
                smt, "index_bounds", expr, inclusive=False):  # #1925
            coll = smt.translate_expr(expr.collection, slot_env)
            idx = smt.translate_expr(expr.index, slot_env)
            if (coll is None or idx is None
                    or smt.sort_kind(coll.sort()) is not SortKind.ARRAY):
                # Untranslatable, or an unrecognised array representation — no
                # Tier-1 length model.  Codegen's `index_out_of_bounds` check
                # guards it at run time.
                self._record_obligation(decl.name, "index_bounds", expr, "tier3")
                return

            length = smt._get_length_fn(coll.sort())(coll)

            in_bounds = z3.And(idx >= 0, idx < length)
            result = smt.check_valid(in_bounds, list(assumptions))
            if result.status == "verified":
                self._record_obligation(
                    decl.name, "index_bounds", expr, "verified",
                )
                return
            if result.status == "ended":
                self._record_ended(
                    decl, "index_bounds", expr,
                    f"Index bound in '{decl.name}'", closing=_TRAP_GUARDS)
                return

            # Not provably in bounds.  Distinguish a real, statically-decidable
            # bug (provably OUT of bounds) from an opaque length we cannot decide.
            out_of_bounds = z3.Or(idx < 0, idx >= length)
            oob = smt.check_valid(out_of_bounds, list(assumptions))
            if oob.status == "verified":
                self._record_obligation(
                    decl.name, "index_bounds", expr, "violated",
                    error_code="E527",
                    counterexample=result.counterexample,
                )
                self._report_index_oob(decl, expr, result.counterexample)
            else:
                # Opaque / dynamic length — beyond Tier 1 (#427); runtime-guarded.
                self._record_undecided_safety(
                    decl, "index_bounds", expr, result,
                    subject=f"Index bound in '{decl.name}'",
                    otherwise="tier3",
                )

    def _overflow_int_type(self, expr: ast.Expr) -> str | None:
        """Return ``"Int"`` / ``"Nat"`` if *expr* resolves to a wrapping machine
        integer (an i64), else ``None``.

        A single-expression classifier over the checker's resolved type;
        :py:meth:`_overflow_arith_type` combines the two operands of an
        arithmetic site into the operation's type.
        """
        ty = self._resolved_type_of(expr)
        if ty is None:
            return None
        if self._is_nat_type(ty):
            return "Nat"
        if self._is_int_type(ty):
            return "Int"
        return None

    def _overflow_arith_fail_closed(
        self, expr: ast.BinaryExpr,
    ) -> str | None:
        """:py:meth:`_overflow_arith_type`, defaulting an UNKNOWN width to
        ``Int`` but leaving a non-integer operation alone (#1417, R-1412 F5).

        The plain classifier answers ``None`` for two different situations
        and the fail-closed default is right for only one of them.  An
        operand whose type the table cannot supply is the case #1417 is
        about: the width is unknown, the emitter guards it as ``Int``, and
        an obligation has to exist to count that guard.  An operand that is
        a `@Float64` — or a `String`, or anything else that does not wrap —
        is not integer arithmetic at all, and defaulting it obligates a
        site no guard is emitted for.  Measured: without this split,
        `@Float64.0 + 1.5` acquired an `int_overflow` record and the
        corpus's Tier-3 count went from 130 to 232.

        So the default applies only when neither operand is POSITIVELY a
        non-wrapping type — an unresolved operand keeps the fail-closed
        reading, a resolved non-integer one is skipped.
        """
        known = self._overflow_arith_type(expr)
        if known is not None:
            return known
        for side in (expr.left, expr.right):
            ty = self._resolved_type_of(side)
            if ty is not None and not (
                    self._is_int_type(ty) or self._is_nat_type(ty)):
                return None
        return "Int"

    def _overflow_arith_type(self, expr: ast.BinaryExpr) -> str | None:
        """The type of the ``+``/``-``/``*`` in *expr* — the operands' common
        type, NOT the possibly-narrowed result type: ``Int`` if EITHER operand
        is ``@Int``, else ``Nat`` if both are ``@Nat``, ``None`` where an
        operand's type is unknown (#1417).  Both run at i64, so the type
        decides one thing, that a ``@Nat`` subtraction is the ``nat_sub``
        underflow obligation rather than this one (#798).
        """
        lt = self._overflow_int_type(expr.left)
        rt = self._overflow_int_type(expr.right)
        if lt is None or rt is None:
            return None
        return "Int" if "Int" in (lt, rt) else "Nat"

    def _check_overflow_obligation(
        self,
        decl: ast.FnDecl,
        expr: ast.BinaryExpr | ast.FnCall | ast.UnaryExpr,
        smt: SmtContext,
        slot_env: SlotEnv,
        assumptions: list[object],
    ) -> None:
        """Discharge the i64 range obligation at one ``+``/``-``/``*``
        site (#798), or at one ``abs`` call or negation (#1875), whose
        result ``-x`` leaves the range for ``x = -2^63``.

        ``@Int`` / ``@Nat`` arithmetic wraps at the machine boundary, and per
        #798 a wrapping op now traps at runtime, so each site carries a "result
        stays in range" obligation.  A two-check mirrors
        :py:meth:`_check_index_bounds_obligation`, keeping ``vera verify``
        honest without false positives on dynamic operands:

        1. ``lo <= result <= hi`` valid → **Tier 1** (bounds pin the result);
        2. else ``result < lo || result > hi`` valid → provably overflows →
           **loud E528** (e.g. a literal ``MAX_i64 + 1``);
        3. else (dynamic operands) → **honest Tier 3**, guarded by the codegen
           overflow trap.

        The range is i64 for ``@Int`` and ``@Nat`` alike.  An untranslatable /
        non-integer result, or one embedding an opaque shadow (an untranslatable
        ``let`` that rebound a stale outer slot), also falls to Tier 3 — its
        value is unknown, so neither a Tier-1 discharge nor a false E528.
        """
        with self._deciding(
                smt, "int_overflow", expr, inclusive=False):  # #1925
            # #1417 / R-1412 F5: fails CLOSED, like its caller and like the
            # emitter.  Returning here on an unclassified pair dropped the
            # obligation for exactly the site codegen now guards, which is the
            # desync the fail-closed default exists to remove.  An unknown width
            # reads as `Int`, the wider signed interpretation of the pair.
            result = smt.translate_expr(expr, slot_env)
            if (result is None
                    or result.sort() != z3.IntSort()
                    or self._contains_opaque_shadow(result)):
                self._record_obligation(decl.name, "int_overflow", expr, "tier3")
                return

            lo, hi = z3.IntVal(_I64_MIN), z3.IntVal(_I64_MAX)

            in_range = z3.And(result >= lo, result <= hi)
            safe = smt.check_valid(in_range, list(assumptions), in_range=True)
            if safe.status == "verified":
                self._record_obligation(decl.name, "int_overflow", expr, "verified")
                return
            if safe.status == "ended":
                self._record_ended(
                    decl, "int_overflow", expr,
                    f"Arithmetic in '{decl.name}'", closing=_TRAP_GUARDS)
                return

            # Not provably in range.  Distinguish a real, statically-decidable bug
            # (provably OUT of range) from dynamic operands we cannot decide.
            out_of_range = z3.Or(result < lo, result > hi)
            bad = smt.check_valid(out_of_range, list(assumptions), in_range=True)
            if bad.status == "verified":
                self._record_obligation(
                    decl.name, "int_overflow", expr, "violated",
                    error_code="E528",
                    counterexample=safe.counterexample,
                )
                self._report_overflow(decl, expr, safe.counterexample)
            else:
                # Dynamic operands — beyond Tier 1; the codegen overflow trap guards.
                self._record_undecided_safety(
                    decl, "int_overflow", expr, safe,
                    subject=f"Arithmetic in '{decl.name}'",
                    otherwise="tier3",
                )

    def _check_quotient_obligation(
        self,
        decl: ast.FnDecl,
        expr: ast.BinaryExpr,
        smt: SmtContext,
        slot_env: SlotEnv,
        assumptions: list[object],
    ) -> None:
        """Discharge a signed quotient's range row (#1598): ``a / b`` leaves
        the i64 range exactly at ``a == INT_MIN && b == -1``, the one pair
        whose quotient, ``2^63``, no ``Int`` holds.  Proved where the facts
        exclude that pair (a positive divisor, a dividend above
        ``INT_MIN``), refuted (E528) where they force it, else the runtime
        check guards it."""
        with self._deciding(
                smt, "int_overflow", expr, inclusive=False):  # #1925
            left = smt.translate_expr(expr.left, slot_env)
            right = smt.translate_expr(expr.right, slot_env)
            if (left is None or right is None
                    or left.sort() != z3.IntSort() or right.sort() != z3.IntSort()
                    or self._contains_opaque_shadow(left)
                    or self._contains_opaque_shadow(right)):
                self._record_obligation(decl.name, "int_overflow", expr, "tier3")
                return
            overflow = z3.And(left == z3.IntVal(_I64_MIN), right == z3.IntVal(-1))
            safe = smt.check_valid(
                z3.Not(overflow), list(assumptions), in_range=True)
            if safe.status == "verified":
                self._record_obligation(decl.name, "int_overflow", expr, "verified")
                return
            if safe.status == "ended":
                self._record_ended(
                    decl, "int_overflow", expr,
                    f"Arithmetic in '{decl.name}'", closing=_TRAP_GUARDS)
                return
            bad = smt.check_valid(overflow, list(assumptions), in_range=True)
            if bad.status == "verified":
                self._record_obligation(
                    decl.name, "int_overflow", expr, "violated",
                    error_code="E528", counterexample=safe.counterexample,
                )
                self._report_overflow(decl, expr, safe.counterexample)
                return
            self._record_undecided_safety(
                decl, "int_overflow", expr, safe,
                subject=f"Arithmetic in '{decl.name}'", otherwise="tier3",
            )

    def _is_builtin_call(self, name: str) -> bool:
        """Whether a bare call to *name* here reaches the BUILT-IN — not a
        `where` helper or a user function that shadows its name."""
        lookup = self._fn_lookup_in_scope
        info = (lookup(name) if lookup is not None
                else self.env.lookup_function(name))
        return info is None or (
            info.span is None and not info.param_type_exprs)

    def _check_float_to_int_domain_obligation(
        self,
        decl: ast.FnDecl,
        call: ast.Expr,
        arg: ast.Expr,
        conversion: str,
        smt: SmtContext,
        slot_env: SlotEnv,
    ) -> None:
        """Discharge the ``float_to_int`` domain obligation at one site (#807).

        ``float_to_int(x)`` TRAPS — as ``float_conversion``, the domain check
        codegen emits before its ``i64.trunc_f64_s`` (#1479) — when ``x`` is
        ``NaN``, ``±Inf``, or when ``trunc(x)`` falls outside
        ``[i64.MIN, i64.MAX]``.  ``floor``, ``ceil`` and ``round`` make the
        same check after ``f64.floor``, ``f64.ceil`` or ``round``'s own step
        (#1480), so they carry the same obligation over the value that step
        produces.  So each site carries a "``x`` is finite and in range"
        obligation, mirroring div-by-zero (#801) and overflow (#798):

        - a CONCRETE finite in-range argument → **Tier 1** (verified);
        - a concrete ``NaN`` / ``Inf`` / out-of-range argument → provable trap →
          **loud E529**;
        - a symbolic argument → **honest Tier 3**, guarded by that
          ``float_conversion`` check.

        Concrete-gated: Z3's symbolic ``FP``↔``Real`` reasoning is unreliable
        (it returns spurious counterexamples — see :mod:`vera.smt`'s
        ``int_to_float`` note), so a symbolic argument defers straight to Tier 3
        rather than risk a spurious discharge or a false E529.  A concrete FP
        literal is classified directly (exact, no solver call), so no
        ``assumptions`` are consulted — nothing a precondition could assert can
        change the value of a literal.

        *conversion* names the built-in whose truncation *arg* reaches
        (:data:`_FLOAT_CONVERSIONS`), and *call* is where the site is
        located.
        """
        with self._deciding(
                smt, "float_to_int_domain", call, inclusive=False):  # #1925
            spec = _FLOAT_CONVERSIONS[conversion]
            x = smt.translate_expr(arg, slot_env)
            if not isinstance(x, z3.FPRef):
                # Untranslatable argument → Tier 3.
                self._record_obligation(
                    decl.name, "float_to_int_domain", call, "tier3",
                )
                return
            xs = z3.simplify(x)
            if not z3.is_fp_value(xs):
                # Symbolic argument → Tier 3 (codegen trunc trap guards).
                self._record_obligation(
                    decl.name, "float_to_int_domain", call, "tier3",
                )
                return

            # Concrete FP literal — classify the domain directly: the value the
            # built-in's rounding step produces (#1480; `float_to_int` truncates),
            # which `i64.trunc_f64_s` then converts.
            is_nan = z3.is_true(z3.simplify(z3.fpIsNaN(xs)))
            is_inf = z3.is_true(z3.simplify(z3.fpIsInf(xs)))
            in_range = False
            if not is_nan and not is_inf:
                real = z3.simplify(z3.fpToReal(xs))
                if z3.is_rational_value(real):
                    rounded = spec.rounding(real.as_fraction())
                    in_range = _I64_MIN <= rounded <= _I64_MAX

            if not is_nan and not is_inf and in_range:
                self._record_obligation(
                    decl.name, "float_to_int_domain", call, "verified",
                )
            else:
                self._record_obligation(
                    decl.name, "float_to_int_domain", call, "violated",
                    error_code="E529",
                )
                self._report_float_to_int_domain(
                    decl, call, conversion, is_nan, is_inf)

    def _guarded_binder_value(
        self, smt: SmtContext, te: ast.TypeExpr, value: object | None,
    ) -> object | None:
        """*value*, a placeholder for a binder declared *te*, recorded as
        satisfying the binder's refinement (#1480 review).

        A binder whose value does not translate is bound to a fresh value:
        a `let`, a destructured component, a `match` arm's binder under a
        scrutinee that does not translate.  Codegen guards every refined
        bind (§2.6.5, `_emit_bind_refine_guard`) before anything in the
        binder's scope runs, so wherever the value can be read its
        predicate holds, and a call precondition or an `assert` over it is
        discharged under that predicate.  Left as a
        bare value of the base sort, `need_pos(@Pos.0)` under
        `match get(()) { Some(@Pos) -> … }` was refused E501 on a program
        whose call cannot fail.

        Only where the guard exists: the obligation table's refinement guard
        (`_table_guards_refinement`), which code generation reads too (an
        erased base, a refinement over a refinement, has none).  The predicate is read through
        `_established_facts`, the one gate for a declared-type fact, and
        recorded on the value (`SmtContext.assume_of_value`), so a query
        reads it exactly when it reads the value.  The bind's own
        obligation is over the SOURCE value, which never mentions this
        placeholder, so the fact never proves the guard it stands behind.
        """
        if value is None:
            return None
        ty = self._written_type(te)
        if not self._table_guards_refinement(ty):
            return value
        pred = self._translate_refined_predicate(smt, ty, value)
        if pred is None:
            return value
        for fact in self._established_facts(
                [pred], source=None, term=value, smt=smt):
            # Where the bind runs: under the path to it and the bindings of
            # the calls being modelled, never on a path it is not on.
            smt.assume_of_value(
                value, smt._guard_fact(fact), everywhere=True)
        return value

    def _guarded_binder_values(
        self,
        scrutinee: ast.Expr,
        scrutinee_z3: object,
        pattern: ast.Pattern,
        smt: SmtContext,
        taken: list[object],
    ) -> dict[int, object]:
        """The fresh values a `match` arm binds its guarded refined binders
        to, keyed by the id of the value each would otherwise receive
        (#1480 review).

        The translated twin of :py:meth:`_guarded_binder_value`.  A binder
        declared at a refinement its value's type does not establish NARROWS,
        and codegen guards that bind (§2.6.5) before anything in the arm runs,
        so inside the arm the binder's predicate holds whether or not the
        scrutinee translates: `match mk(x) { Some(@Pos) -> need_pos(@Pos.0),
        … }` cannot fail the call, and a violating payload traps at the bind.
        Read as the bare projection, the binder knew nothing, and the call
        was refused E501.

        The projection is what the bind's OWN obligation is over
        (`_obligate_subpattern_narrowings`), so the predicate is never
        recorded on it: that would prove the guard from itself.  The binder
        is bound to a fresh value instead, and `taken ⟹ (fresh == projection
        ∧ P(fresh))` is given only to a query that reads the fresh value
        (`SmtContext.assume_of_value`).  *taken* is what the arm's bind runs
        under: the path to the `match`, and the arm's pattern (after every
        earlier arm's failing, in the translation's If-chain).  The guard is
        there because a fresh value can outlive the arm inside the `match`'s
        own translated value, where a query about the result reads it on
        paths the arm was not taken.  Only where the guard exists (the
        table's, `_table_guards_refinement`).  A bare `@Nat` binder that
        narrows an `Int` takes the same reading with `>= 0` for its
        predicate, where its `nat_bind` row is guarded
        (`_nat_bind_guarded`, #1563).
        """
        out: dict[int, object] = {}
        if scrutinee_z3 is None:
            return out
        guard = z3.And(*taken)  # an empty conjunction is true

        def bind_fresh(term: z3.ExprRef, target: Type,
                       binder: ast.BindingPattern | None = None,
                       value: ast.Expr | None = None) -> None:
            fresh = z3.FreshConst(term.sort(), "guarded")  # pragma: no mutate — equivalent: the prefix only names the constant; every reader keys it by its id, and no diagnostic or model walk matches a name but `_opaque_`
            pred: object | None
            if target == NAT:
                # #1563: a `@Nat` binder narrowing an `Int` is guarded by the
                # sign check its `nat_bind` row carries, so its `>= 0` holds
                # for the rest of its scope, guarded or refused, as a refined
                # binder's predicate does.
                if binder is None or not self._nat_bind_guarded(binder, value):
                    return
                pred = fresh >= 0
            else:
                if not self._table_guards_refinement(target):
                    return
                pred = self._translate_refined_predicate(smt, target, fresh)
            if pred is None:
                return
            facts = self._established_facts(
                [pred], source=None, term=fresh, smt=smt)
            if not facts:
                # #1897: in a function whose table holds an unchecked
                # narrowing the fresh value is noted unestablished as it is
                # minted, so its own predicate is withheld and no guarded
                # value is recorded for it.  The call translation's withheld
                # route (`SmtContext._assume_callee_facts`) rests on this:
                # with no guarded value recorded there, its facts need no
                # rewrite over projections.
                return
            smt.assume_of_value(
                fresh, z3.Implies(guard, z3.And(fresh == term, *facts)),
                everywhere=True)
            if smt._mentions_stand_in(term):
                # The fresh value IS a stand-in's value, so no refutation may
                # rest on it either (#1696, R4): its guard says its predicate
                # and nothing else, as the stand-in's type did.
                smt._taint(fresh, (term,))
            # An assumption that reads the fresh value is stated over the
            # projection instead (`SmtContext.assume`).
            smt.record_guarded_value(fresh, term)
            if smt.term_is_disclosed(term):
                # The fresh value IS the projection's value, so it carries
                # the projection's disclosure (#1406, `_inherit_disclosure`'s
                # rule): a function forwarding it still forwards a disclosed
                # value.  Its predicate is the guard's, not the producer's,
                # which is why it was established above first.
                smt._disclosed_terms.append(fresh)
                sites = smt.disclosed_term_sites(term)
                if sites:
                    smt._disclosed_term_sites.setdefault(
                        fresh.get_id(), []).extend(sites)
            out[term.get_id()] = fresh

        if isinstance(pattern, ast.BindingPattern):
            target = self._written_type(pattern.type_expr)
            # `_narrows_into_refined` is False for a target that is no
            # refinement, so it alone decides the refined reading.
            if self._narrows_into_refined(scrutinee, target):
                bind_fresh(scrutinee_z3, target)
            elif target == NAT:
                bind_fresh(scrutinee_z3, target, pattern, scrutinee)
        elif isinstance(pattern, ast.ConstructorPattern):
            self._guarded_subpattern_values(
                self._resolved_type_of(scrutinee), scrutinee_z3, pattern,
                smt, bind_fresh)
        return out

    def _nat_bind_guarded(
        self, binder: ast.BindingPattern, value: ast.Expr | None = None,
    ) -> bool:
        """Whether the table lists a guarded `nat_bind` row for *binder*: a
        `match` binder's row stands at the pattern, a destructure's at its
        type expression, and a `let`'s, whose binder `guarded_binding` reads
        as a binding pattern, at its *value*."""
        nodes: tuple[ast.Node, ...] = (binder, binder.type_expr)
        if value is not None:
            nodes = (*nodes, value)
        return any(
            row.guard.check
            for node in nodes
            for row in self._table.rows_of(
                node, "nat_bind",
                path=None,  # pragma: no mutate — equivalent: a binder's `nat_bind` row is its node's head row, at the empty path the default asks for (`pattern_rows`, `destructure_rows`, `narrowing_rows`' head), and no row at a binder, its type expression or a scalar `let` value has a path
                evaluation=None))

    def _guarded_subpattern_values(
        self,
        scrut_ty: Type | None,
        scrut_term: z3.ExprRef,
        pattern: ast.ConstructorPattern,
        smt: SmtContext,
        bind_fresh: Callable[..., None],
    ) -> None:
        """Visit each refined sub-pattern binder that narrows its field, at
        any depth, with its projected field — exactly the binders
        :py:meth:`_obligate_subpattern_narrowings` obligates as a refinement
        bind, which are the ones codegen guards."""
        field_types = self._instantiated_field_types(pattern.name, scrut_ty)
        if field_types is None:
            return
        try:
            sort = scrut_term.sort()
            idx = smt._find_ctor_index(sort, pattern.name)
        except Exception:  # pragma: no cover — non-datatype scrutinee  # noqa: BLE001
            return
        if idx is None:
            return
        for i, (sub, field_ty) in enumerate(
                zip(pattern.sub_patterns, field_types)):
            term = sort.accessor(idx, i)(scrut_term)
            if isinstance(sub, ast.ConstructorPattern):
                self._guarded_subpattern_values(
                    field_ty, term, sub, smt, bind_fresh)
            elif isinstance(sub, ast.BindingPattern):
                target = self._written_type(sub.type_expr)
                if (self._is_refined_type(target)
                        and self._refined_field_narrows(target, field_ty)):
                    bind_fresh(term, target)
                elif target == NAT:
                    bind_fresh(term, target, sub)

    def _fresh_slot_var(
        self, smt: SmtContext, te: ast.TypeExpr,
    ) -> object | None:
        """The stand-in for a binding whose value this walk cannot know, of
        the binding type's sort, carrying its base's fact (#1696;
        `SmtContext.bound_stand_in`, which says why it is the walk's own and
        why its refinement is not stated on it).

        A `let`, a destructured component or a `match` binder the SMT layer
        cannot read binds to it, so a later obligation never reads the
        stale outer binding of the same slot name (CodeRabbit, PR #748).
        Dispatches on the *resolved* type, so a scalar reached through an
        alias (``type Count = Nat``), a container and a data type alike get
        their sort; returns ``None`` only for a type with no sort at all.

        Every such value is tracked in ``_opaque_shadows``: an obligation
        refuted only over it is Tier 3 behind its guard, never a refusal on
        a value the program never produces (#1470), in a body as in a
        contract position (#1480).
        """
        result = smt.bound_stand_in(self._written_type(te))
        if result is not None:
            self._opaque_shadows.append(result)
        return result

    @contextlib.contextmanager
    def _placeholders_tracked(self) -> Iterator[None]:
        """Walk a position #1480 obligates with its placeholders tracked
        (#1480 review; `_track_fresh_placeholders`).

        Every obligation #1480 records is a check the compiled program makes
        where it evaluates it, so none of them may be refused on a value the
        verifier cannot state.  The narrowing walk binds a `let` or a
        destructured component it cannot translate to a fresh value, and in
        the body leaves it untracked; in a `requires`, an `ensures`, a
        measure or a predicate, the narrowings are #1480's own, so the value
        is tracked and `_refuted_only_over_a_placeholder` reads it.
        """
        saved = self._track_fresh_placeholders
        self._track_fresh_placeholders = True
        try:
            yield
        finally:
            self._track_fresh_placeholders = saved

    def _fresh_pattern_env(
        self, pattern: ast.Pattern, env: SlotEnv, smt: SmtContext,
        track: bool = False,
    ) -> SlotEnv:
        """Bind *pattern*'s slots to fresh, unconstrained SMT vars.

        Used when a `match` scrutinee is untranslatable (``translate_expr``
        returned ``None``) so the arm cannot bind its pattern slots to
        scrutinee projections.  Without fresh slots ``arm_env`` would keep the
        outer ``slot_env``, and an obligation in the arm would read a *stale*
        outer slot of the same name instead of the pattern binding that
        shadows it (CR #756).  Mirrors the ``LetDestruct`` ``_fresh_slot_var``
        guard.  A non-scalar slot (ADT / tuple / array) has no scalar SMT
        sort, but a *nested* obligation in the arm can still project a
        narrowing field out of it, so it is invalidated too — shadowed by a
        fresh const of its own sort when an outer binding exists.

        Each binder's stand-in is tracked in ``self._opaque_shadows``
        (`_fresh_slot_var`, #1696), so a trapping-primitive obligation over
        it (division / subtraction) falls to Tier-3 instead of a *false
        E526 / E502* — the fresh var carries no ``!= 0`` invariant, so
        without the shadow tag it would read as a real zero counterexample
        (#680 review, the match-arm analogue of the untranslatable-`let`
        shadow).  ``track=True`` tracks the shadow of a stale outer binding
        the same way, for a slot whose type has no sort of its own.
        """
        if isinstance(pattern, ast.BindingPattern):
            slot_name = smt._type_expr_to_slot_name(pattern.type_expr)
            if slot_name is None:
                return env
            fresh = self._guarded_binder_value(
                smt, pattern.type_expr,
                self._fresh_slot_var(smt, pattern.type_expr))
            if fresh is None:
                # A slot whose type has no sort: `_fresh_slot_var` can't type
                # it, but if an outer binding of the same slot exists a
                # nested projection in the arm would read it as STALE.
                # Shadow it with a fresh const of the same sort to invalidate
                # it (CR #756).  With no outer binding there is nothing
                # stale, and an unbound slot already projects fresh.
                stale = env.resolve(slot_name, 0)
                if stale is None:
                    return env
                fresh = z3.FreshConst(stale.sort(), prefix="patbind")
                if track:
                    self._opaque_shadows.append(fresh)
            return env.push(slot_name, fresh)
        if isinstance(pattern, ast.ConstructorPattern):
            cur = env
            for sub in pattern.sub_patterns:
                cur = self._fresh_pattern_env(sub, cur, smt, track=track)
            return cur
        return env


    @staticmethod
    def _callee_guards_in_its_prologue(callee: str) -> bool:
        """Whether *callee* has a prologue a boundary guard can live in.

        A user function is compiled by `_compile_fn`, whose prologue plants
        the parameter guards — the `@Nat` sign check, the §2.6.5 predicate,
        the element walk.  A BUILT-IN has no such prologue: its translator
        emits the operation, and whatever it checks it checks for its own
        reasons.  So "is this call argument guarded?" turns on this question
        first, whatever KIND of guard is being claimed, and both callers ask
        it here rather than each spelling out a builtin test of its own —
        which is how the element arm came to claim a `tier3` for
        `array_length(a[0])` while the module carried no element loop at all
        (#1362, #1430; PR #1447 review F1).
        """
        return callee not in _builtin_fn_names()


    def _declared_ret_type_name(self, call: ast.Expr) -> str | None:
        """The DECLARED return type name of *call*'s callee, or None.

        Codegen's oracle reads its own inference tables; the equivalent here is
        the registered signature, which is what those tables are built from.
        """
        name = getattr(call, "name", None)
        if not isinstance(name, str):
            return None
        info = self._fn_in_scope(name)
        ret = getattr(info, "return_type", None) if info is not None else None
        return getattr(ret, "name", None)

    def _check_nat_binding_obligation(
        self,
        decl: ast.FnDecl,
        value_node: ast.Expr,
        smt: SmtContext,
        slot_env: SlotEnv,
        assumptions: list[object],
        *,
        site: str,
    ) -> None:
        """Discharge a ``value >= 0`` obligation at one @Nat binding site.

        Mirrors :py:meth:`_check_subtraction_obligation`: on success
        records a ``verified`` obligation (Tier 1); on a Z3 counterexample a
        ``violated`` obligation plus an E503 error.  When the value is
        untranslatable or the solver times out it records ``tier3``, and
        whether a check guards the site is its row's (#1695):
        :meth:`_settle_rows` keeps it ``tier3`` where the row has a check and
        discloses it (E504, excluded from the totals) where it has none
        (#747; see :py:meth:`_record_nat_bind_tier3`).  Path conditions in
        ``smt._path_conditions`` are folded in automatically by
        :py:meth:`SmtContext.check_valid`.
        """
        with self._deciding(
                smt, "nat_bind", value_node, inclusive=True):  # #1925
            val = smt.translate_expr(value_node, slot_env)
            if val is None:
                self._record_nat_bind_tier3(
                    decl, value_node, site, "tier3",
                    reason=(
                        "the narrowed value is outside the SMT layer's decidable "
                        "fragment, so there is no term to test `>= 0` against"
                    ))
                return

            obligation = val >= 0
            # #1928: as a `nat_sub` row, the whole guard.
            result = smt.check_valid(
                obligation, list(assumptions), own=val, in_range=True)

            if self._refuted_only_over_a_placeholder(
                    smt, val, val < 0, result, assumptions, in_range=True):
                self._record_nat_bind_tier3(
                    decl, value_node, site, "tier3",
                    reason=_PLACEHOLDER_NARROWING_REASON)
                return
            if result.status == "verified":
                self._record_obligation(decl.name, "nat_bind", value_node, "verified")
            elif result.status == "violated":
                self._record_obligation(
                    decl.name, "nat_bind", value_node, "violated",
                    error_code="E503",
                    counterexample=result.counterexample,
                )
                self._report_nat_binding(
                    decl, value_node, site, result.counterexample,
                    clause=self._discharging_clause(
                        smt, obligation, assumptions, result.counterexample,
                        site_env=slot_env,
                        exprs=(ast.BinaryExpr(
                            ast.BinOp.GE, _block_value(value_node),
                            ast.IntLit(0)),)))
            elif result.status == "ended":
                self._record_ended(
                    decl, "nat_bind", value_node,
                    f"The @Nat narrowing of the {site} in '{decl.name}'",
                    closing=_NARROWING_GUARDS)
            else:  # pragma: no cover — defensive; see comment
                # Solver timeout — or #1199's "opaque" (the goal mentions an
                # effect-op stand-in), which is plain Tier-3, not a timeout.
                # Not currently reached by any test: the nat-bind walks record
                # an opaque/untranslatable SOURCE upstream (before check_valid),
                # so this leg is defensive routing for a goal that embeds an
                # opaque term some other way.
                self._record_nat_bind_tier3(
                    decl, value_node, site,
                    "tier3" if result.status in ("opaque", "disclosed")
                    else "timeout",

                    reason=self._undecided_reason(result.status))

    def _check_nat_binding_obligation_term(
        self,
        decl: ast.FnDecl,
        term: object,
        smt: SmtContext,
        assumptions: list[object],
        *,
        site: str,
        node: ast.Expr,
    ) -> None:
        """Discharge ``term >= 0`` for a *projected* value — an ADT
        sub-pattern field or a non-literal destructure component — whose
        Z3 term we already have (#747).

        Unlike :py:meth:`_check_nat_binding_obligation` the value is an
        uninterpreted field accessor, not an AST expression, so there is
        no translation step and no ``let``-style Tier-3 downgrade: an
        undischarged obligation is a genuine E503 (the accessor is
        unconstrained, so Z3 witnesses the negative payload).  Codegen
        independently runtime-guards these projection sites (``data.py``);
        this method's accounting is purely the static verdict.  *node*
        gives the diagnostic location.
        """
        with self._deciding(
                smt, "nat_bind", node, inclusive=True):  # #1925
            obligation = term >= 0  # type: ignore[operator]
            # #1928: as a `nat_sub` row, the whole guard.
            result = smt.check_valid(
                obligation, list(assumptions), own=term, in_range=True)
            if self._refuted_only_over_a_placeholder(
                    smt, term, term < 0,  # type: ignore[operator]
                    result, assumptions, in_range=True):
                self._record_nat_bind_tier3(
                    decl, node, site, "tier3",
                    reason=_PLACEHOLDER_NARROWING_REASON)
                return
            if result.status == "verified":
                self._record_obligation(decl.name, "nat_bind", node, "verified")
            elif result.status == "violated":
                self._record_obligation(
                    decl.name, "nat_bind", node, "violated",
                    error_code="E503", counterexample=result.counterexample,
                )
                self._report_nat_binding(
                    decl, node, site, result.counterexample,
                    clause=self._discharging_clause(
                        smt, obligation, assumptions, result.counterexample))
            elif result.status == "ended":
                self._record_ended(
                    decl, "nat_bind", node,
                    f"The @Nat narrowing of the {site} in '{decl.name}'",
                    closing=_NARROWING_GUARDS)
            else:  # pragma: no cover — defensive; see comment
                # Solver timeout — or #1199's "opaque" (the term mentions an
                # effect-op stand-in), which is plain Tier-3, not a timeout.
                # Not currently reached by any test (the walks record opaque
                # sources upstream); kept as defensive routing.  Projection
                # sites (sub-pattern / destructure) are unconditionally
                # codegen-guarded.
                self._record_nat_bind_tier3(
                    decl, node, site,
                    "tier3" if result.status in ("opaque", "disclosed")
                    else "timeout")

    def _closure_arg_param_types(
        self, closure_arg: ast.Expr,
    ) -> tuple[Type, ...] | None:
        """The parameter types of the closure an ``apply_fn`` applies
        (#820): those of the function type the checker gave *closure_arg*,
        whatever its shape — a closure literal, a slot, a call that returns
        one, a cell read.  Code generation lowers the application from the
        same type (#1516, #1525), so the argument is obligated wherever the
        module applies the closure: read from the operand's syntax, a call
        that returns the closure raised nothing, and its argument reached
        the closure's formal unchecked.  ``None`` for an operand the checker
        did not type as a function."""
        ty = self._resolved_type_of(closure_arg)
        ty = base_type(ty) if ty is not None else None
        if isinstance(ty, FunctionType):
            return tuple(ty.params)
        return None

    def _check_refined_binding_obligation(
        self,
        decl: ast.FnDecl,
        value_node: ast.Expr,
        refined_ty: Type,
        smt: SmtContext,
        slot_env: SlotEnv,
        assumptions: list[object],
        *,
        site: str,
    ) -> None:
        """Discharge a refinement-predicate obligation at one binding site.

        The #746 generalisation of :py:meth:`_check_nat_binding_obligation`
        from the baked-in ``value >= 0`` to the refinement's arbitrary
        translated predicate.  Translates *value_node*, substitutes it for the
        refinement binder via :py:meth:`_translate_refined_predicate`, then
        discharges with ``check_valid`` (folding in
        ``smt._path_conditions``): on success ``tier1_verified``; on a Z3
        counterexample an E505 error.

        When the predicate has no SMT sort to reason over, a CONCRETE value is
        still decided rather than disclosed — :py:meth:`_concrete_refined_verdict`
        (#1251(b)) — so ``handle[State<Small>](@Small = 200)`` over
        ``{ @Byte | @Byte.0 < 10 }`` is an E505 naming 200 instead of a Tier-3
        that lets the program run and return a value the refinement forbids.

        Anything short of a verdict is surfaced as an E506 warning, never a
        silent ``tier1_verified`` (R7), and the warning NAMES which of them it
        was (#1251) — the four causes ask the reader to change different
        things, so folding them into one sentence misinforms whichever reader
        gets the other one:

        * the VALUE did not translate, so there is no term to test against;
        * the refinement's BASE is one the verifier does not model, so the
          predicate was never handed a value — see
          :py:meth:`_refined_untranslatable_reason`, which names the base;
        * the PREDICATE is outside the decidable fragment; or
        * the solver returned no verdict — ``unknown``, or the #1199
          ``opaque`` countermodel, distinguished by
          :py:meth:`_undecided_reason`.

        Whether codegen runtime-guards the site is its row's, in the
        obligation table (#1695), never this method's: an undecided record is
        ``tier3``, and :meth:`_settle_rows` discloses it where the row has no
        check.
        """
        with self._deciding(
                smt, "refine_bind", value_node, inclusive=True):  # #1925
            val = smt.translate_expr(value_node, slot_env)
            if val is None:
                self._record_refined_bind_tier3(
                    decl, value_node, site,
                    reason=(
                        "the value being narrowed is outside the SMT layer's "
                        "decidable fragment, so there is no term to test the "
                        "predicate against"
                    ),
                )
                return

            known = smt.known_form(value_node, slot_env)
            goal = self._translate_refined_predicate(
                smt, refined_ty, val, known=known)
            if goal is None:
                # #1251(b): the predicate has no SMT sort to reason over, but the
                # VALUE may still be a literal — and a predicate instantiated on a
                # literal is arithmetic, not inference.  `200 < 10` decides.
                concrete = self._concrete_refined_verdict(
                    smt, refined_ty, val, known=known)
                if concrete is None:
                    self._record_refined_bind_tier3(
                        decl, value_node, site,
                        reason=self._refined_untranslatable_reason(refined_ty),
                    )
                elif concrete[0]:
                    # P holds of the value, so `premises => P` is valid whatever
                    # the premises are — including premises no state satisfies.
                    # Nothing the path can say changes that, which is why this
                    # side needs no reachability question (and why asking one
                    # could only add a timeout to a settled answer).
                    self._record_obligation(
                        decl.name, "refine_bind", value_node, "verified")
                else:
                    self._reject_or_excuse_concrete_violation(
                        decl, value_node, refined_ty, smt, assumptions,
                        site=site, value=concrete[1],
                    )
                return

            result = smt.check_valid(goal, list(assumptions), own=val)

            if result.status == "verified":
                # #1460: the PROOF is taken first, and the opaque-shadow gate
                # below consults it rather than running ahead of it.  The gate
                # exists to filter REFUTATIONS whose countermodel names a value
                # the program cannot produce; a predicate true for every value is
                # also satisfiable, so running it first intercepted proofs too and
                # an earned Tier 1 became `tier3` / E506.  Nothing is proved here
                # that was not provable before — the same query, asked before the
                # filter instead of after it.
                self._record_obligation(
                    decl.name, "refine_bind", value_node, "verified")
                return

            if self._contains_opaque_shadow(val):
                # The value TRANSLATED, but into a placeholder standing for a
                # slot the SMT layer could not read — a destructure component
                # from a non-literal source, say.  Z3 will happily pick a
                # violating assignment for an unconstrained const, and such a
                # countermodel names no value the program can produce: a
                # `Tuple(5, 7)` source whose components are opaque here reported
                # `violated` / E505 while `vera run` returned cleanly, and a
                # genuinely negative source produced a BYTE-IDENTICAL stream,
                # which is the tell that the refusal was unconditional rather
                # than analysed (R-1412 N4).
                #
                # But EMBEDDING a placeholder is not the same as DEPENDING on
                # it, and only the second earns Tier 3.  `@Int.0 - @Int.0` over
                # an opaque component is 0 whatever the component is, so its
                # violation holds for every assignment and the refutation is
                # real — the program traps.  Withdrawing that would lose a
                # refusal the compiler can make on a program it can prove wrong
                # (R-1412 N6).  So the predicate is asked whether ANY assignment
                # of the placeholders satisfies it: satisfiable means the
                # countermodel was about one particular unreachable value and
                # Tier 3 is right; unsatisfiable means it holds of all of them
                # and the refutation stands.  An unknown answer takes Tier 3,
                # the direction that claims less.
                import z3 as z3mod
                unsat = smt.check_valid(z3mod.Not(goal), list(assumptions))
                if unsat.status != "verified":
                    self._record_refined_bind_tier3(
                        decl, value_node, site,
                        reason=(
                            "the value being narrowed is, or embeds, a "
                            "placeholder for a slot rebound by a `let` or "
                            "destructure the SMT layer could not translate, and "
                            "the predicate is satisfiable for some value that "
                            "placeholder could take, so the countermodel names "
                            "no value the program can produce"
                        ),
                    )
                    return

            if result.status == "violated":
                self._record_obligation(
                    decl.name, "refine_bind", value_node, "violated",
                    error_code="E505",
                    counterexample=result.counterexample,
                )
                self._report_refined_binding(
                    decl, value_node, refined_ty, site, result.counterexample,
                    refuted=result.refuted,
                    clause=self._refined_clause(
                        smt, refined_ty, value_node, goal, assumptions,
                        result.counterexample, slot_env))
            else:  # pragma: no cover — no solver verdict (unknown / #1199 opaque)
                self._record_refined_bind_tier3(
                    decl, value_node, site,
                    reason=self._undecided_reason(result.status),
                )
    # -----------------------------------------------------------------
    # #1410 — refinements written INSIDE a formal's type
    # -----------------------------------------------------------------

    def _adt_constructor_names(self, ty: AdtType) -> tuple[str, ...]:
        """*ty*'s constructor names, or ``()`` when the ADT is unknown here.

        Registry first, exactly as :py:meth:`_instantiated_field_types` orders
        it — locally declared ADTs, then an imported one's constructors, which
        live in neither registry and are recovered from the harvested module
        table.  The variadic built-in ``Tuple`` carrier is registered nowhere,
        so it is named last and only when the registries had nothing: #1397
        reserves the name in the DATA namespace and #1408 extends that to the
        constructor namespace (E158), so the lookup can now fail for the
        carrier alone — but the ordering does not lean on that, since a
        narrowed reservation would find a user declaration here rather than
        be shadowed by the carrier.
        """
        info = self.env.data_types.get(ty.name)
        if info is not None:
            return tuple(info.constructors)
        imported = tuple(
            name for name, ci in self._module_constructors.items()
            if ci.parent_type == ty.name
        )
        if imported:
            return imported
        return ("Tuple",) if ty.name == "Tuple" else ()

    def _payload_field_types(
        self, ctor: str, ty: Type | None,
    ) -> tuple[Type, ...] | None:
        """*ctor*'s instantiated field types, with a NULLARY constructor
        answering the empty tuple rather than ``None`` (#1410).

        :py:meth:`_instantiated_field_types` folds "this constructor has no
        fields" and "I cannot read this constructor's fields" into one
        ``None``.  That is right for its own callers — both leave a
        sub-pattern unchecked — and wrong for the walks below, which have to
        FAIL CLOSED on the second: a nullary constructor carries no payload to
        refine and must not close a walk, while an unreadable instantiation
        exposes positions the walk cannot see and must.  ``Option``'s ``None``
        is the everyday case, so the two cannot be conflated in either
        direction.
        """
        ci = self._lookup_constructor_info(ctor)
        if ci is not None and ci.field_types is None:
            return ()
        return self._instantiated_field_types(ctor, ty)

    @staticmethod
    def _all_leaves_construct(expr: ast.Expr) -> bool:
        """Whether EVERY value-producing leaf of *expr* is a construction
        written there (#1410) — the one exclusion the nested-refinement
        obligation makes, because each field of such a construction is its
        own row, against the type asked here.

        ``all``, not ``any``.  An earlier draft took ``any`` from
        :py:func:`_is_locally_constructed`, where it is right for the opposite
        reason: that test decides whether to WITHHOLD a fact, so one
        outstanding arm has to withhold.  This one decides whether to SKIP an
        obligation, so one outstanding arm has to keep it — measured, PR #1420
        review F2: `consume(if c then { Some(7) } else { mkint(x) })` recorded
        the constructed arm's own field obligation and nothing for the join,
        `consume`'s postcondition proved, and the run took the other arm and
        refuted it.

        Read from the syntax alone.  A slot bound to a construction is none
        here, though its term is one: its fields were rows against the type
        its `let` declares, so `let @Option<Low> = Some(x); @Option<Low>.0`
        returned as an `@Option<Pos>` was proved from `Low`'s row (#2072).
        Its obligation is asked, of a term that holds the construction, so
        nothing is lost.  Nor is any leaf translated: what a call in one arm
        promises was given to the code after the join.

        A ``handle`` is no construction, whatever its body is.  The
        construction descent does not enter one, so a construction inside
        carries no record of its own, and the value the handle translates to
        — its body's, for a `State` handler whose clauses each resume once
        (#1696) — must not stand in for one: the obligation stays with this
        position.
        """
        if isinstance(expr, ast.HandleExpr):
            return False
        arms = narrowing.flow_arms(expr)
        if arms is not None:
            return bool(arms) and all(
                ContractVerifier._all_leaves_construct(arm) for arm in arms)
        return isinstance(
            expr, (ast.ConstructorCall, ast.NullaryConstructor, ast.ArrayLit))

    def _nested_refinement_formal(
        self, arg: ast.Expr, formal: Type | None,
    ) -> Type | None:
        """The instantiated target type to read *arg*'s nested refinements off
        (#1410) — the structural analogue of
        :py:meth:`_refined_binding_target`'s generic-formal resolution.

        A concretely-typed formal answers directly.  A ``TypeVar`` formal —
        or none at all, which is a bare effect operation's argument — is
        recovered from the checker's recorded instantiated target for *arg*,
        the same side-table (#747) every other binding-obligation target
        reads.
        """
        if formal is not None and not contains_typevar(formal):
            return formal
        return self._target_type_of(arg)

    @staticmethod
    def _strip_refinements(ty: Type | None) -> Type | None:
        """*ty* with every leading refinement removed (#1410).

        A refinement OVER a refinement (`type Tiny = { @Pos | @Pos.0 < 10 }`
        where `Pos = { @Int | @Int.0 > 0 }`) is a HEAD refinement twice over,
        not a component one — the refined-first arms own both predicates, and
        codegen refuses the shape outright with E618.  Unwrapping a single
        level left `Pos` showing as something "inside" `Tiny`, so the nested
        rule raised a second obligation for a position that is not a
        component: measured as a duplicate E506 on
        `tests/test_exn_throw_payload_1268.py`'s nested-payload cell, whose
        whole point is that the shape promises exactly one thing and gets
        exactly one record.
        """
        while isinstance(ty, RefinedType):
            ty = ty.base
        return ty

    def _has_nested_refinement(
        self, ty: Type | None, _seen: frozenset[str] = frozenset(),
    ) -> bool:
        """Whether *ty* carries a ``RefinedType`` strictly INSIDE its structure
        — an ADT payload, a tuple component, an array element (#1410).

        A refinement at the HEAD (``@PosInt``, or ``{ @Option<Int> | P }``) is
        the refined-first arms' business and is deliberately not counted: the
        head is unwrapped first, and only what the base contains answers here.
        Descends type arguments AND constructor field types, because a
        refinement can be written in either — ``Option<PosInt>`` puts it in the
        argument, ``data Rec = MkRec(@PosInt)`` in the field.  ``_seen`` stops
        a recursive ADT (``data List = Cons(@PosInt, List) | Nil``) rather than
        descending forever; the effect is that a refinement reachable ONLY
        through a cycle is not counted, which is a missing obligation, never a
        false claim.
        """
        return self._contains_refinement(self._strip_refinements(ty), _seen)

    @staticmethod
    def _type_key(ty: Type) -> str:
        """A structural identity for *ty*, for the cycle guards below (#1410).

        The guards key on this rather than on the ADT's NAME.  A name-keyed
        set cannot tell recursion from nesting: `Option<Option<PosInt>>` adds
        ``Option`` on the way down and then prunes its own type argument as
        though it were a cycle, so the payload refinement is invisible and the
        obligation is never emitted — measured, PR #1420 review F1, with the
        program Tier-1 clean and the run refuting it, and again as F7 for
        `Tuple<Tuple<PosInt, Int>, Int>`, a position codegen DOES guard.
        A structural key distinguishes the two: nesting produces a different
        key at each level and descends, while a genuine cycle
        (`data List<T> { Cons(T, List<T>), Nil }`) reproduces its key exactly
        and stops.  ``repr`` is used because a `RefinedType` carries a
        predicate AST, which is not hashable, and because the rendered form
        (`pretty_type`) elides predicates to `...` — two different refinements
        over one base would collide there, and a collision prunes, which is
        the unsound direction.
        """
        return repr(ty)

    def _contains_refinement(
        self, ty: Type | None, seen: frozenset[str],
    ) -> bool:
        """The head-inclusive walk :py:meth:`_has_nested_refinement` drives:
        whether a ``RefinedType`` is reachable from *ty* through type
        arguments and constructor fields, without passing a type in *seen*.

        Each type is visited once per call (#1911).  The walk used to carry
        a path-local copy of *seen*, so a type reached twice (an argument
        that is also the field holding it: ``Some`` of an ``Option<T>``, a
        ``Future<T>``'s value, a ``Tuple``'s components) was walked twice,
        and the work doubled with each level of nesting.  One *visited* set,
        shared by the whole walk, answers the same question: a refinement
        reachable at all is reachable by a path that repeats no type, and a
        depth-first walk that skips a type it has already entered still
        finds it.  A type skipped that way answers no for this visit only;
        nothing is remembered past the call, so a type entered while its own
        back edge was cut off is never recorded as refinement-free.
        """
        return self._refinement_reachable(ty, set(seen))

    def _refinement_reachable(self, ty: Type | None, visited: set[str]) -> bool:
        """One step of :py:meth:`_contains_refinement`'s walk, *visited*
        shared by every step of the call (#1911)."""
        if isinstance(ty, RefinedType):
            return True
        if not isinstance(ty, AdtType):
            return False
        key = self._type_key(ty)
        if key in visited:
            return False
        visited.add(key)
        if any(self._refinement_reachable(a, visited) for a in ty.type_args):
            return True
        for ctor in self._adt_constructor_names(ty):
            fields = self._payload_field_types(ctor, ty)
            if fields and any(
                    self._refinement_reachable(ft, visited) for ft in fields):
                return True
        return False


    def _nested_refinement_facts(
        self,
        smt: SmtContext,
        ty: Type | None,
        term: z3.ExprRef,
        _seen: frozenset[str] = frozenset(),
        at: tuple[str, ...] | None = None,
    ) -> tuple[list[z3.ExprRef], bool]:
        """``(facts, complete)`` — what *ty*'s nested refinements say about
        *term* (#1410).

        With *at*, a row's path (``obligations.table.Row.path``), what they
        say at that one position alone, the goal of that row.

        Each fact is the field's predicate under the constructor's recognizer:
        ``is_Some(t) => Some_0(t) > 0``.  A single-constructor carrier (a
        tuple) needs no recognizer, so its component facts are unconditional.

        *complete* is False when a position could not be expressed — a
        recursive ADT the walk had to stop at, an ``Array`` element (stating
        "every element satisfies P" needs a quantifier over indices, beyond
        what the array encoding models), a predicate outside the fragment, or
        a term with no datatype sort.  A ``verified`` over an incomplete goal
        is not a full discharge, and the caller does not report it as one.
        """
        base = self._strip_refinements(ty)
        # #1429: a NON-REGULAR declaration has no fixed point to walk to.
        # Every level of `Nest<Option<T>>` instantiates a type key nothing has
        # seen, so the `seen` sets below never close and the walk does not
        # return — which is why the SMT layer declines to model such a type
        # rather than bounding its descent.  This walk recurses through the
        # same constructor fields, so it asks the same derivation and declines
        # for the same reason.  Measured: `verify()` on a non-regular
        # declaration did not come back, through `_contains_refinement` on the
        # R1 parameter path.
        if not smt.type_is_regular(base):
            return [], False
        if not self._contains_refinement(base, frozenset()):
            return [], True
        element_positions = carriers.element_carriers(base)
        if element_positions:
            return self._carrier_element_facts(
                smt, element_positions, term, _seen, at)
        if isinstance(base, AdtType) and self._type_key(base) in _seen:
            # #1430 stage 2: the walk has reached the type again.  Instead of
            # giving up, state the goal as the type's OWN predicate and let a
            # defining axiom relate it to one level of structure.
            return self._recursive_refinement_fact(smt, base, term, _seen)
        if not isinstance(base, AdtType):
            # Neither a carrier (handled above) nor a type with constructor
            # decomposition: the refinement is real and this walk cannot
            # state it.
            return [], False
        try:
            sort = term.sort()
            nctors = sort.num_constructors()
        except (AttributeError, z3.Z3Exception):
            return [], False
        if nctors == 0:  # pragma: no cover — a datatype always has one
            return [], False
        deeper = _seen | {self._type_key(base)}
        facts: list[z3.ExprRef] = []
        complete = True
        for i in range(nctors):
            ctor = sort.constructor(i)
            if ctor.arity() == 0:
                continue  # nullary: no payload to refine
            field_types = self._payload_field_types(ctor.name(), base)
            if field_types is None or len(field_types) != ctor.arity():
                complete = False
                continue
            recognizer = sort.recognizer(i)(term) if nctors > 1 else None
            for j, field_ty in enumerate(field_types):
                if not self._contains_refinement(field_ty, frozenset()):
                    continue
                if at is not None:
                    name, _, index = at[0].rpartition(".")
                    if index != str(j) or not _same_constructor(
                            name, ctor.name()):
                        continue
                rest = at[1:] if at is not None else None
                field_term = sort.accessor(i, j)(term)
                if isinstance(field_ty, RefinedType) and not rest:
                    pred = self._translate_refined_predicate(
                        smt, field_ty, field_term)
                    if pred is None:
                        complete = False
                    else:
                        facts.append(pred if recognizer is None
                                     else z3.Implies(recognizer, pred))
                    if rest is not None:
                        continue
                sub_facts, sub_complete = self._nested_refinement_facts(
                    smt, field_ty, field_term, deeper, rest or None)
                facts.extend(
                    sub_facts if recognizer is None
                    else [z3.Implies(recognizer, sf) for sf in sub_facts]
                )
                complete = complete and sub_complete
        return facts, complete

    #: Element bases codegen can emit a boundary element-guard for — the
    #: verifier's mirror of `_element_guard_parts`'s stride table
    #: (#1430).  Kept as data next to the predicate that reads it so the two
    #: halves of the #1362 invariant — a `guarded` claim must match what
    #: codegen actually emits — can be differentially compared rather than
    #: trusted to agree.
    _GUARDABLE_ELEMENT_BASES = frozenset({
        "Int", "Nat", "Float64", "Bool", "Byte",
    })

    #: Element-sequence projections the guard emitter can plant (#1430).  The
    #: identity is an ``Array``, whose ``(ptr, len)`` pair already IS the
    #: sequence the loop walks; a projected carrier needs the emitter to call
    #: the projection's host import first, so a projection absent here is one
    #: whose elements are honestly unguarded however scalar their base.
    #: Mirrors the emitter's own table for the same reason the base set does,
    #: and is held to it by the same differential.
    _GUARDABLE_ELEMENT_PROJECTIONS: frozenset[str | None] = frozenset({
        None, "map_keys", "map_values", "set_to_array",
    })


    def _carrier_element_facts(
        self,
        smt: SmtContext,
        positions: tuple[carriers.ElementCarrier, ...],
        term: z3.ExprRef,
        _seen: frozenset[str],
        at: tuple[str, ...] | None = None,
    ) -> tuple[list[z3.ExprRef], bool]:
        """``(facts, complete)`` over every element position of one carrier.

        A ``Map`` has two — its keys and its values — and they are separate
        goals over separate projections, so the conjunction is taken here and
        each position states itself through the ONE lowering below.  A
        position whose element type carries no refinement is skipped rather
        than projected, which is what keeps the encoding lazy: a
        ``Map<String, PosInt>`` mints `map_values` and never `map_keys`.
        """
        facts: list[z3.ExprRef] = []
        complete = True
        for carrier in positions:
            if at is not None and carrier.kind != at[0]:
                continue
            if not self._contains_refinement(
                    carrier.element_type, frozenset()):
                continue
            position_facts, position_complete = self._element_facts(
                smt, carrier, term, _seen, at[1:] if at is not None else None)
            facts.extend(position_facts)
            complete = complete and position_complete
        return facts, complete

    def _element_facts(
        self,
        smt: SmtContext,
        carrier: carriers.ElementCarrier,
        term: z3.ExprRef,
        _seen: frozenset[str],
        rest: tuple[str, ...] | None = None,
    ) -> tuple[list[z3.ExprRef], bool]:
        """``(facts, complete)`` for ONE element position whose element type
        carries a refinement (#1430).

        The element goal is the bounded quantifier

            forall i. 0 <= i < length(s)  =>  P(index(s, i))

        over the element SEQUENCE ``s`` — the carrier itself for an ``Array``,
        and ``map_keys`` / ``map_values`` / ``set_to_array`` of it otherwise
        (:py:meth:`SmtContext.carrier_elements`).  One lowering serves every
        carrier because the projection is the only thing they differ by; the
        alternative, a membership relation per container with axioms of its
        own, is the per-container shape #1430 is an instance of.

        The observers are the SAME uninterpreted ``index_`` and ``length_``
        symbols that array literals and ``arr[i]`` already use, so the goal is
        dischargeable rather than decorative.  Measured against that
        encoding: it proves from a parameter's assumed element fact and from a
        literal's per-index axioms (where ``length == N`` makes the range
        finite), refutes a literal with an offending element, and refutes when
        nothing is known — which is the behaviour a decline could never
        produce.

        The bound is load-bearing in both directions.  Without ``i <
        length(s)`` the goal quantifies over indices past the end, where
        ``index`` is unconstrained, and nothing is ever provable; without ``0
        <= i`` the same holds below it.  With it, an empty sequence satisfies
        the goal vacuously, which is correct — and as a GOAL that is no false
        proof, since validity quantifies over the models with a longer one.

        *complete* is False only when the position itself cannot be stated —
        an unmodelled predicate, a term in no carrier sort (the Int fallback
        paths reach here), or a deeper carrier the walk cannot state.
        """
        observers = smt.carrier_elements(
            term, carrier.projection, carrier.element_type)
        if observers is None:
            return [], False
        sequence, index_fn, length_fn, _element_sort = observers
        element_ty = carrier.element_type
        idx = z3.Const(self._fresh_quantifier_name("elt_idx"), z3.IntSort())
        element_term = index_fn(sequence, idx)
        in_range = z3.And(idx >= 0, idx < length_fn(sequence))

        body: list[z3.ExprRef] = []
        complete = True
        # The element's own refinement, and what lies below it: a row's path
        # asks for one of the two.
        if isinstance(element_ty, RefinedType) and not rest:
            pred = self._translate_refined_predicate(
                smt, element_ty, element_term)
            if pred is not None and not self._per_element(pred, element_term):
                # A predicate that calls a helper would share the helper's
                # one result across every element (`_per_element`).
                pred = None
            if pred is None:
                complete = False
            else:
                body.append(pred)
        # A refinement DEEPER than the element itself — `Array<Option<PosInt>>`
        # — is stated about the element term under the same binder, so one
        # quantifier covers every depth rather than one per level.
        sub_facts, sub_complete = (
            ([], True) if rest == () and isinstance(element_ty, RefinedType)
            else self._nested_refinement_facts(
                smt, element_ty, element_term, _seen, rest or None))
        own = [f for f in sub_facts if self._per_element(f, element_term)]
        body.extend(own)
        complete = complete and sub_complete and len(own) == len(sub_facts)
        if not body:
            return [], complete
        inner = z3.And(*body) if len(body) > 1 else body[0]
        return [z3.ForAll([idx], z3.Implies(in_range, inner))], complete

    def _recursive_refinement_fact(
        self,
        smt: SmtContext,
        base: AdtType,
        term: z3.ExprRef,
        _seen: frozenset[str],
    ) -> tuple[list[z3.ExprRef], bool]:
        """``(facts, complete)`` at a RECURSIVE position (#1430, stage 2).

        The walk stops at a cycle because an unrolled conjunction has no end.
        The goal is stated instead as an opaque predicate `refines_K(v)` —
        "v satisfies the nested refinements of K" — carried identically on
        both sides of the query, so the position is STATED rather than
        skipped and `complete` is no longer forced False by the cycle alone.

        Its definition is that a value meets K exactly when its own level
        meets what K states there and each recursive component meets K
        (spec §2.6.4), and it is never stated as a quantified axiom, which
        would fire again on its own conclusion: it is instantiated only at
        the terms a program names (#1930).  A pattern binder or a
        destructure's binder of K reads it, `refines_K(b) => <one level of
        K at b>` (:py:meth:`_recursive_reading`), the level a call's guard
        asks of a tail passed on, which no declared type regenerates: the
        binder's own type states the level of a value it does not know to
        hold `refines_K`.  (A quantified `forall v. refines_K(v) => <one
        level>` was tried and removed in PR #1447, concern 10, when no test
        passed a tail on.)

        Soundness is the producer closure, not the symbol.  `refines_K` is
        assumed only where a declared type licenses it, and every producer of
        such a value is obligated to discharge it: a `Chain<Int>` source
        returning `Link(0 - 9, End)` into a `Chain<PosInt>` consumer is
        REFUTED with E505, and so is a violating link nested inside a
        construction.  A value given the type at a `let`, a binder, an
        argument, a return, a field, an element or a store has a row at
        each recursive position its own type does not state the type at
        (`_Builder._refined_paths`, #1930), decided by
        `_decide_below_head` against this predicate
        (`_recursive_position_goal`): proved where the value already holds
        it or a construction earns it, refused (E505) where a level the
        construction writes is false for every value, else Tier 3,
        disclosed (E506) as no check reads there.
        Where the source carries no refinement, the walk returns no facts
        and the goal is simply not provable.

        A CONSTRUCTION earns `refines_K` from the levels it writes
        (`_recursive_earnings`): `level(c) => refines_K(c)` is stated, as a
        premise of the query that needs it, only where the level walk is
        complete, so a construction whose every level meets the type meets
        it, and one with a level the walk cannot state earns nothing.
        """
        try:
            term_sort = term.sort()
            nctors = term_sort.num_constructors()
        except (AttributeError, z3.Z3Exception):
            return [], False
        if nctors == 0:  # pragma: no cover — a datatype always has one
            return [], False
        pred = smt.refines_predicate(self._type_key(base), term_sort)
        self._refines_types[(pred.name(), str(term_sort))] = base
        return [pred(term)], True

    def _recursive_position_goal(
        self, smt: SmtContext, target: AdtType, term: z3.ExprRef,
    ) -> z3.ExprRef | None:
        """The goal of a row at a recursive position (#1930): what
        :py:meth:`_recursive_refinement_fact` states of *term* there, so a
        value that holds *target*'s `refines_K` (one of that type at that
        position) meets it by identity, a construction every level of which
        meets the type earns it (`_recursive_earnings`), and no other value
        does.  ``None`` where *term* has no datatype sort."""
        facts, _complete = self._recursive_refinement_fact(
            smt, target, term, frozenset())
        return facts[0] if facts else None

    def _recursive_level(
        self, smt: SmtContext, ty: Type | None, term: z3.ExprRef,
    ) -> tuple[z3.ExprRef, list[z3.ExprRef], bool] | None:
        """``(refines_K(term), level, complete)`` for a value *term* of a
        recursive data type *ty* (#1930): the opaque predicate a recursive
        position of *ty* is stated as, and one level of *ty* at *term*, what
        :py:meth:`_nested_refinement_facts` states there, so term for term
        what a call's guard or a narrowing's goal asks of a value of *ty*.
        ``None`` where *ty* is no data type with a refinement inside it that
        reaches itself: a value of it holds no `refines_K` to read, and none
        is asked of it."""
        base = self._strip_refinements(ty)
        if (not isinstance(base, AdtType)
                or not self._has_nested_refinement(base)):
            return None
        try:
            sort = term.sort()
        except (AttributeError, z3.Z3Exception):  # pragma: no cover
            return None
        if not isinstance(sort, z3.DatatypeSortRef):
            return None
        level, complete = self._nested_refinement_facts(smt, base, term)
        if not level:
            return None
        pred = smt.refines_predicate(self._type_key(base), sort)
        if not _mentions_decl(level, pred):
            return None
        return pred(term), level, complete

    def _recursive_reading(
        self, smt: SmtContext, ty: Type | None, term: z3.ExprRef,
    ) -> z3.ExprRef | None:
        """The definition of a recursive data type's refinements, read at
        one value the program binds (#1930, spec §2.6.4): a value meets *ty*
        only where its own level meets what *ty* states there, so
        ``refines_K(term) => <one level of *ty* at term>``.  Instantiated at
        a pattern binder's term alone, never quantified, so it states a
        level only of a value the program names, and nothing where
        `refines_K(term)` is not itself held.  ``None`` where *ty* holds no
        recursive position (:py:meth:`_recursive_level`)."""
        found = self._recursive_level(smt, ty, term)
        if found is None:
            return None
        held, level, _complete = found
        return z3.Implies(held, z3.And(*level) if len(level) > 1 else level[0])

    # The ranges a data type states, as one opaque fact (#1731, spec §6.4.2).
    #
    # ``ranges:K(t)`` says that *t* holds every range K states of it, at
    # every depth.  Its definition is that it holds exactly where one level
    # of K does, the components of *t* that are data values stated as facts
    # of the same kind.  The definition is never quantified and never
    # assumed whole: each half is stated where it can be used,
    #
    #   read    ranges:K(t) => level    where the program binds or builds t
    #                                   (`_read_ranges`);
    #   earned  level => ranges:K(t)    where a call asks it of a value the
    #                                   program builds or joins
    #                                   (`_earn_ranges`);
    #   widened ranges:S(t) => ranges:T(t)  where T has an `Int` for a `Nat`
    #                                   of S (`_note_ranges`).
    #
    # Each is true of every value at every point, whoever produced it, so it
    # is stated outright and grants nothing: the greatest predicate that
    # satisfies the definition satisfies all three, whatever else is known.
    # A range is learned only where `ranges:K` or a level is assumed, and
    # the walk that assumes them (`_invariant_at`) does so only of a value
    # whose producer the program checks (`_established_facts`).

    def _ranges_atom(
        self, smt: SmtContext, base: AdtType, term: z3.ExprRef,
        bound: tuple[z3.ExprRef, ...] = (),
    ) -> z3.ExprRef:
        """``ranges:K(term)`` for the data type *base*, in a symbol of its
        own family beside `refines_K`.  *bound* holds the index variables an
        element's *term* stands under.  Keyed on the type without its
        refinements, which state no range: `Option<Pos>` and `Option<Int>`
        state the same ones."""
        ty = self._without_refinements(base)
        self._note_ranges(smt, ty, term, bound, read=False)
        return self._ranges_symbol(smt, ty, term)

    def _ranges_symbol(
        self, smt: SmtContext, ty: Type, term: z3.ExprRef,
    ) -> z3.ExprRef:
        """The application itself, of :py:meth:`_ranges_atom`'s symbol."""
        return smt.refines_predicate(
            "ranges:"  # pragma: no mutate — equivalent: the symbol is named by a hash of this string, and a type key is a `repr` that begins with none of this prefix and its mutants, so each names a family apart from the refinements' (keyed on the bare type key); measured (both instruments PASS on each mutant)
            + self._type_key(ty), term.sort())(term)

    def _ranges_type(
        self, smt: SmtContext, ty: Type | None, term: z3.ExprRef,
    ) -> Type | None:
        """The type *term*, a value of *ty*, is stated in the ranges of, or
        None where it is no data value or its type states none."""
        base = self._strip_refinements(ty)
        if (not isinstance(base, AdtType)
                or not isinstance(term.sort(), z3.DatatypeSortRef)
                or not smt.type_is_regular(base)
                or not self._states_ranges(base)):
            return None
        return self._without_refinements(base)

    def _ranges_level(
        self, smt: SmtContext, ty: Type, term: z3.ExprRef,
    ) -> z3.ExprRef:
        """The ranges one level of *ty* states of *term*: the invariant
        walk's own, so what a premise states of a component and what its
        binder reads are one walk."""
        return z3.And(*self._invariant_at(
            smt, ty, term, ranged={}, refinements=False))

    def _read_ranges(
        self, smt: SmtContext, ty: Type | None, term: z3.ExprRef,
    ) -> None:
        """State the reading half of the definition at *term*, a value of
        *ty* the program binds or builds."""
        at = self._ranges_type(smt, ty, term)
        if at is not None:
            self._note_ranges(smt, at, term, (), read=True)

    def _note_ranges(
        self, smt: SmtContext, ty: Type, term: z3.ExprRef,
        bound: tuple[z3.ExprRef, ...], *, read: bool,
    ) -> None:
        """Record that the ranges of *ty* are *read* at *term*, or else
        written of it as a fact, and state what that lets the solver use, once
        for each type met at its sort (``SmtContext.range_types``).

        Two types of one sort differ in where one writes `Nat` and the other
        `Int`, and a value of the first can be read at the second (`let
        @Option<Int> = @Option<Nat>.0`).  So a value is read at each type,
        and a fact written of a value at one type follows from the fact at
        each narrower one.  A type met after a value is related at that value
        too, so the order they are met in does not matter."""
        sort = term.sort().get_id()
        types = smt.range_types.setdefault(sort, {})
        values = smt.range_values.setdefault(sort, {})
        key = self._type_key(ty)
        value = values.setdefault(
            term.get_id(), RangedValue(term, bound))
        new_type = key not in types
        types[key] = ty
        readings: list[tuple[RangedValue, Type]] = []
        widenings: list[tuple[RangedValue, Type, Type]] = []
        if new_type:
            for met in values.values():
                if met.read:
                    readings.append((met, ty))
                widenings.extend(
                    (met, ty, types[wide]) for wide in met.written)
        if read and not value.read:
            value.read = True
            readings.extend((value, at) for at in types.values())
        if not read and key not in value.written:
            value.written.add(key)
            widenings.extend((value, at, ty) for at in types.values())
        for met, at in readings:
            smt.assume_everywhere(z3.Implies(
                self._ranges_symbol(smt, at, met.term),
                self._ranges_level(smt, at, met.term)))
        for met, narrow, wide_ty in widenings:
            if narrow is wide_ty or not self._ranges_within(narrow, wide_ty):
                continue
            fact = z3.Implies(self._ranges_symbol(smt, narrow, met.term),
                              self._ranges_symbol(smt, wide_ty, met.term))
            smt.assume_everywhere(
                z3.ForAll(list(met.bound), fact) if met.bound else fact)

    def _earn_ranges(
        self, smt: SmtContext, ty: Type | None, term: z3.ExprRef,
    ) -> None:
        """State the earning half of the definition where a call's guard on
        the argument *term*, of the parameter type *ty*, can need it.

        The guard asks one level of the argument, so ``ranges:K`` of each
        component.  A value the solver was given whole (a parameter, a
        call's result, a binder's component of one) holds that already.  One
        the program builds, or joins from two branches, holds its own parts'
        ranges, and the component's level earns the fact.  So the walk goes
        down the constructions, the array literals and the joins the
        argument is written as, and ends at the values it names; each term
        is visited once, whatever shares it."""
        todo = [(self._strip_refinements(ty), z3.simplify(term), False)]
        while todo:
            at, value, asked = todo.pop()
            if not isinstance(at, AdtType):
                continue
            mark = (value.get_id(), self._type_key(at), asked)
            if mark in smt.range_earned:
                continue
            smt.range_earned[mark] = value
            sides = self._join_sides(value)
            if sides:
                todo.extend((at, side, asked) for side in sides)
                continue
            if at.name == "Array" and len(at.type_args) == 1:
                # The level of an array is its elements', so an element is
                # asked what the array is.
                element = self._strip_refinements(at.type_args[0])
                _array, written = smt.literal_elements.get(
                    value.get_id(), (value, ()))
                todo.extend((element, z3.simplify(e), asked)
                            for e in written)
                continue
            base = self._ranges_type(smt, at, value)
            if base is None:
                continue
            sort = value.sort()
            index = next((i for i in range(sort.num_constructors())
                          if value.decl() == sort.constructor(i)), None)
            if (index is None
                    and self._is_component_of_a_constant(value)):
                continue
            if asked:
                smt.assume_everywhere(z3.Implies(
                    self._ranges_level(smt, base, value),
                    self._ranges_symbol(smt, base, value)))
            if index is not None:
                fields = self._payload_field_types(
                    sort.constructor(index).name(), base)
                todo.extend(
                    (self._strip_refinements(field), value.arg(j), True)
                    for j, field in enumerate(fields or ()))

    @staticmethod
    def _join_sides(value: z3.ExprRef) -> list[z3.ExprRef]:
        """The two values *value* is one of, where it is a join of two
        branches or read out of one by accessors, else none.  Under the
        join's condition the solver holds *value* equal to its side, so what
        is stated of each side is stated of it."""
        read: list[z3.FuncDeclRef] = []
        node = value
        while (node.num_args() == 1
               and node.decl().kind() == z3.Z3_OP_DT_ACCESSOR):
            read.append(node.decl())
            node = node.arg(0)
        if not z3.is_app_of(node, z3.Z3_OP_ITE):
            return []
        sides = []
        for side in (node.arg(1), node.arg(2)):
            for accessor in reversed(read):
                side = accessor(side)
            sides.append(z3.simplify(side))
        return sides

    @staticmethod
    def _is_component_of_a_constant(value: z3.ExprRef) -> bool:
        """Whether *value* is read out of a constant of the context by
        accessors alone.  The level the solver holds of the constant, or
        reads at the component between, states ``ranges:K`` of it; of the
        constant itself it holds the level and not the fact."""
        node = value
        while (node.num_args() == 1
               and node.decl().kind() == z3.Z3_OP_DT_ACCESSOR):
            node = node.arg(0)
        return bool(z3.is_const(node)) and node is not value

    def _without_refinements(self, ty: Type) -> Type:
        """*ty* with every refinement written in it replaced by its base."""
        base = strip_refinements(ty)
        if isinstance(base, AdtType) and base.type_args:
            return AdtType(base.name, tuple(
                self._without_refinements(a) for a in base.type_args))
        return base

    def _ranges_within(self, narrow: Type, wide: Type) -> bool:
        """Whether a value in the ranges *narrow* states is in those *wide*
        states, for two types of one sort: the same type but for a `Nat`
        where *wide* has an `Int`."""
        if narrow == NAT and wide == INT:
            return True
        if (isinstance(narrow, AdtType) and isinstance(wide, AdtType)
                and narrow.name == wide.name
                and len(narrow.type_args) == len(wide.type_args)):
            return all(self._ranges_within(n, w) for n, w in zip(
                narrow.type_args, wide.type_args))
        return narrow == wide

    def _states_ranges(self, ty: Type) -> bool:
        """Whether *ty* states the range of an `Int` or a `Nat` at some
        position :py:meth:`_invariant_at` reaches.  Each type is visited
        once, so a recursive type ends the walk."""
        visited: set[str] = set()
        todo: list[Type | None] = [ty]
        while todo:
            base = self._strip_refinements(todo.pop())
            if base in (INT, NAT):
                return True
            if not isinstance(base, AdtType):
                continue
            key = self._type_key(base)
            if key in visited:
                continue
            visited.add(key)
            for ctor in self._adt_constructor_names(base):
                todo.extend(self._payload_field_types(ctor, base) or ())
        return False

    def _recursive_earnings(
        self, smt: SmtContext, goal: Sequence[z3.ExprRef],
    ) -> list[z3.ExprRef]:
        """The definition of a recursive data type's refinements, earned at
        each construction a goal asks it of (#1930, spec §2.6.4): a value
        built by a constructor meets the type where the level it writes
        meets what the type states there, so ``<one level of K at c> =>
        refines_K(c)`` for each constructor application *c* that a
        `refines_K` atom of *goal* (or of a level stated here) is asked of,
        bottom-up through the construction.

        Instantiated at the constructions the program writes alone: an
        atom whose value is no constructor application (a parameter, a
        call's result, a join) is left as it is, to be met by a value that
        holds it.  Where the level is incomplete (a position of K under
        that constructor the walk cannot state), nothing is concluded: that
        would give a value the type with a position unchecked.  Each step
        goes to a component of the construction, so the walk ends with it."""
        decls = self._refines_types
        out: list[z3.ExprRef] = []
        done: set[tuple[int, str]] = set()
        work = self._refines_atoms(goal, decls)
        while work:
            atom, ty = work.pop()
            value = z3.simplify(atom.arg(0))
            sort = value.sort()
            if not (isinstance(sort, z3.DatatypeSortRef) and z3.is_app(value)
                    and any(value.decl() == sort.constructor(i)
                            for i in range(sort.num_constructors()))):
                continue
            if (value.get_id(), atom.decl().name()) in done:
                continue
            done.add((value.get_id(), atom.decl().name()))
            found = self._recursive_level(smt, ty, value)
            if found is None:
                continue
            held, level, complete = found
            if not complete:
                continue
            out.append(z3.Implies(
                z3.And(*level) if len(level) > 1 else level[0], held))
            work.extend(self._refines_atoms(level, decls))
        return out

    @staticmethod
    def _refines_atoms(
        facts: Sequence[z3.ExprRef],
        decls: Mapping[tuple[str, str], AdtType],
    ) -> list[tuple[z3.ExprRef, AdtType]]:
        """The `refines_K` applications inside *facts*, each with the data
        type its symbol stands for (*decls*)."""
        found: list[tuple[z3.ExprRef, AdtType]] = []
        seen: set[int] = set()
        stack = list(facts)
        while stack:
            e = stack.pop()
            if e.get_id() in seen:
                continue
            seen.add(e.get_id())
            if z3.is_app(e) and e.num_args() == 1:
                ty = decls.get((e.decl().name(), str(e.arg(0).sort())))
                if ty is not None:
                    found.append((e, ty))
            stack.extend(e.children())
        return found

    # -----------------------------------------------------------------
    # #1814 — what a type states of a value, at every position
    # -----------------------------------------------------------------

    def _type_invariant(
        self, smt: SmtContext, ty: Type | None, term: z3.ExprRef, *,
        standing: bool = True, ranges: set[int] | None = None,
    ) -> list[z3.ExprRef]:
        """What *ty* states of a value *term* of it that the head and nested
        refinement walks do not (#1814): an `Int`'s i64 range and a `Nat`'s
        `0 .. 2^63 - 1` (spec §2.2) at the head and at every position inside
        the type, a refinement over a data type at a position inside it, an
        `Array`'s elements under the bounded index quantifier.

        One level at the value (#1731): a position that is itself a data
        value is stated as one opaque fact, its type's ranges at every depth
        (:py:meth:`_ranges_atom`), and its own level is read where the
        program names it (:py:meth:`_read_ranges`).  Stating the levels
        below here instead multiplies: the number of facts was the product
        of the constructors at each level, stated again for every argument
        of every call.  A Z3 recursive function stating every level was
        measured too: a satisfiable query over it (a refuted goal two
        elements down a list) took 93 s.

        Assumed only of a constant whose value the program checked before any
        reader sees it: a parameter, a predicate's binder, a node's stand-in
        (each caller says which check).  A fact of the head and of a nested
        refinement over a primitive base is stated where it was before (`declare_nat`,
        `_type_facts`, `_nested_refinement_facts`); this walk states the rest,
        so a fact is never missing at a position, and a duplicate is
        harmless.

        An element range standing as a fact of its own is tagged
        `AxiomKind.ELEMENT` for the premise screen (#1451); one under a
        constructor's recognizer is not, and stays foreign to it; nor is one
        a call's guard holds (*standing* False, #1928), which stands under
        an implication.

        *ranges*, when given, receives the ids of what the type states of
        a value by representation or by construction (#1928;
        :py:attr:`ParameterPremise.ranges`): an `Int`'s range, a `Nat`'s
        upper bound, a `Nat`'s `>= 0` inside the type, an element
        quantifier every fact of which is one, and a constructor field's
        fact under its recognizer where the inner fact is one.  Not a head
        `Nat`'s `>= 0`, nor a refinement over a data type inside the type."""
        ranged: dict[int, tuple[z3.ExprRef, str]] = {}
        facts = self._invariant_at(
            smt, ty, term, head=True, ranged=ranged, ranges=ranges)
        for fact in facts:
            if standing and fact.get_id() in ranged:
                smt.tag_axiom(fact, AxiomKind.ELEMENT,
                              ranged[fact.get_id()][1])
        return facts

    def _invariant_at(
        self, smt: SmtContext, ty: Type | None, term: z3.ExprRef, *,
        below: bool = False, bound: tuple[z3.ExprRef, ...] = (),
        head: bool = False,
        ranged: dict[int, tuple[z3.ExprRef, str]] | None = None,
        ranges: set[int] | None = None, refinements: bool = True,
    ) -> list[z3.ExprRef]:
        """One position of :py:meth:`_type_invariant`'s walk.  With
        *ranged* None the walk states ranges alone: no refinement over a
        data type, no array's elements.  With *refinements* False it states
        every range, an array's elements' too, and no refinement.  *ranges*
        receives the ids of the range parts (:py:meth:`_type_invariant`).
        *below* says the position is a component of a value whose level the
        walk is stating, so a data value here is stated as one fact
        (:py:meth:`_ranges_atom`); *bound* holds the index variables of the
        element quantifiers the position stands under."""
        if (ty is None
                or  # pragma: no mutate — equivalent: a checked program's types are regular (E129 refuses one that is not), and for ty None every branch below returns []; measured (full digest SAME)
                not smt.type_is_regular(
                    ty,  # pragma: no mutate — equivalent: `type_is_regular(None)` is True, as it is for every type of a checked program (E129); measured (full digest SAME)
                )):
            return []
        facts: list[z3.ExprRef] = []
        if (refinements and ranged is not None
                and isinstance(ty, RefinedType) and not head):
            # A refinement over a data type: `_nested_refinement_facts`
            # states a nested refinement over a primitive base only.
            chain = self._refined_chain(ty)
            if chain is not None and isinstance(chain[0], AdtType):
                predicate = self._translate_refined_predicate(smt, ty, term)
                if predicate is not None:
                    # Required of every query (#1928): its rows can have no
                    # check where it is constructed (E506), so it is not
                    # what the type states of a value by construction.
                    facts.append(predicate)
        base = self._strip_refinements(ty)
        try:
            sort = term.sort()
        except (AttributeError, z3.Z3Exception):  # pragma: no cover
            return facts
        if sort == z3.IntSort():
            if base == NAT:
                floor, ceiling = term >= 0, term <= _I64_MAX
                # A head `Nat`'s `>= 0` is what every query requires of an
                # argument (#1928); inside the type it is what the type
                # states of a value by construction, as a range is.
                bounds = [ceiling] if head else [floor, ceiling]
                facts.extend([floor, ceiling])
            elif base == INT:
                bounds = [term >= _I64_MIN, term <= _I64_MAX]
                facts.extend(bounds)
            else:
                bounds = []
            if ranges is not None:
                ranges.update(b.get_id() for b in bounds)
            return facts
        if not isinstance(base, AdtType):
            return facts
        if base.name == "Array" and len(base.type_args) == 1:
            if ranged is not None:
                facts.extend(self._element_invariant(
                    smt, base.type_args[0], term, bound, ranged, ranges,
                    refinements))
            return facts
        if not isinstance(sort, z3.DatatypeSortRef):
            return facts
        if below:
            # A component that is a data value: its type's ranges as one
            # opaque part, recorded as a range, so a call's guard on it is
            # met only by a caller that holds that same part or the level it
            # stands for, never by stating nothing.  Not where the type
            # states no range.  The part holds no array element's range,
            # which the walk withholds where *ranged* is None: a data type
            # with an `Array` inside it has no sort, so no term is one.
            if self._states_ranges(base):
                atom = self._ranges_atom(smt, base, term, bound)
                facts.append(atom)
                if ranges is not None:
                    ranges.add(atom.get_id())
            return facts
        # An accessor over a construction is simplified to the value it
        # names, so the premise and a call's guard are over the same term.
        ground = z3.simplify(term)
        built = z3.is_app(ground) and any(
            ground.decl() == sort.constructor(i)
            for i in range(sort.num_constructors()))
        if not built and ground.sort() == sort:  # pragma: no mutate — equivalent: `z3.simplify` returns a term equal to *term* in the theory of datatypes, so walking on over either states the same formulas to the solver; measured (both instruments PASS on each mutant; without the substitution the rows digest is the same)
            term = ground
        count = sort.num_constructors()
        for i in range(count):
            ctor = sort.constructor(i)
            if ctor.arity() == 0:
                continue
            if built and ground.decl() != ctor:
                # What the type states under another constructor holds of a
                # construction of this one vacuously.
                continue
            field_types = self._payload_field_types(ctor.name(), base)
            if field_types is None or len(field_types) != ctor.arity():
                continue
            recognizer = (sort.recognizer(i)(term)
                          if count >  # pragma: no mutate — equivalent: for a sort with one constructor the recognizer holds of every value, so `Implies(is-C(x), f)` and `f` are the same to the solver; measured (rows digest SAME)
                          1 else None)
            for j, field_ty in enumerate(field_types):
                for fact in self._invariant_at(
                        smt, field_ty,
                        ground.arg(j) if built else sort.accessor(i, j)(term),
                        below=True, bound=bound, ranged=ranged,
                        ranges=ranges, refinements=refinements):
                    held = (fact if recognizer is None
                            else z3.Implies(recognizer, fact))
                    if ranges is not None and fact.get_id() in ranges:
                        ranges.add(held.get_id())
                    facts.append(held)
        return facts

    def _element_invariant(
        self, smt: SmtContext, element_ty: Type, term: z3.ExprRef,
        bound: tuple[z3.ExprRef, ...],
        ranged: dict[int, tuple[z3.ExprRef, str]],
        ranges: set[int] | None, refinements: bool,
    ) -> list[z3.ExprRef]:
        """An `Array`'s element positions: the bounded index quantifier
        `_element_facts` states for a refined element, over what the
        element's type states.  The ranges stand in a quantifier of their
        own, recorded in *ranged* with its `index` symbol (`AxiomKind.ELEMENT`);
        the rest, a refinement over a data type or a nested array's
        elements, in a second."""
        if not self._states_anything(element_ty, frozenset()):
            return []
        observers = smt.carrier_elements(
            term, None,
            element_ty,  # pragma: no mutate — equivalent: `carrier_elements` reads the element type only for a projection, and this call takes none (the sequence's sort gives the element sort)
        )
        if observers is None:
            return []
        sequence, index_fn, length_fn, _element_sort = observers
        idx = z3.Const(
            self._fresh_quantifier_name(  # pragma: no mutate — equivalent: the quantifier binds the constant object, so its name changes no fact (measured: a `None` name passes the instruments)
                "elt_idx",  # pragma: no mutate — equivalent: as above, the stem only names the bound constant
            ),
            z3.IntSort())
        element = index_fn(sequence, idx)
        inner: set[int] = set()
        body = [fact for fact in self._invariant_at(
            smt, element_ty, element, bound=(*bound, idx), ranged=ranged,
            ranges=inner, refinements=refinements)
            if self._per_element(fact, element)]
        element_ranges = {fact.get_id() for fact in self._invariant_at(
            smt, element_ty, element, bound=(*bound, idx))}
        in_range = z3.And(idx >= 0, idx < length_fn(sequence))
        out: list[z3.ExprRef] = []
        for part, tag in (
                ([f for f in body if f.get_id() in element_ranges], True),
                ([f for f in body if f.get_id() not in element_ranges],
                 False)):
            if not part:
                continue
            axiom = z3.ForAll([idx], z3.Implies(in_range, z3.And(*part)))
            if tag:
                ranged[axiom.get_id()] = (axiom, index_fn.name())
            if ranges is not None and (
                    tag or all(f.get_id() in inner for f in part)):
                # An element quantifier every fact of which is a range part
                # (the ranges, a `Nat` element's `>= 0`), whole: no call's
                # guard required it before #1928.  One holding a refinement
                # over a data type is required of every query.
                ranges.add(axiom.get_id())
            out.append(axiom)
        return out

    @staticmethod
    def _per_element(fact: z3.ExprRef, element: z3.ExprRef) -> bool:
        """Whether *fact* is about the quantified *element* alone: every
        uninterpreted constant it mentions is one of the element term's own.
        A predicate that calls a helper, or reads a stand-in, is translated
        to a constant minted once for the call and its argument's term, so
        under the index quantifier every element would share it (a helper
        `ident(x) == x` would make every element equal).  Such a fact is not
        stated of the elements."""
        def constants(root: z3.ExprRef) -> set[int]:
            found: set[int] = set()
            stack = [root]
            visited: set[int] = set()
            while stack:
                e = stack.pop()
                if e.get_id() in visited:
                    continue
                visited.add(e.get_id())  # pragma: no mutate — equivalent: the set only spares a revisit, and a revisit finds the same constants; measured (W172): with `add(None)`, every `_per_element` answer and every obligation row over 361 programs is unchanged
                if (z3.is_const(e)
                        and e.decl().kind() == z3.Z3_OP_UNINTERPRETED):
                    found.add(e.get_id())
                stack.extend(e.children())
            return found
        return constants(fact) <= constants(element)

    def _states_anything(self, ty: Type | None, seen: frozenset[str]) -> bool:
        """Whether :py:meth:`_invariant_at` states something at some position
        of *ty*: an `Int` or `Nat` anywhere, or a refinement over a data
        type, reached through type arguments and constructor fields without
        passing a type in *seen*.

        Each type is visited once per call (#1911), as in
        :py:meth:`_contains_refinement`: a path-local copy of *seen* walked
        an argument again as the field that holds it, doubling the work at
        each level of nesting where the answer is no.  Whether a type states
        something is decided by the type alone (its head), never by the path
        to it, so the question is reachability, and one *visited* set shared
        by the walk answers it exactly.  Nothing is remembered past the call.
        """
        return self._states_reachable(ty, set(seen))

    def _states_reachable(self, ty: Type | None, visited: set[str]) -> bool:
        """One step of :py:meth:`_states_anything`'s walk, *visited*
        shared by every step of the call (#1911)."""
        base = self._strip_refinements(ty)
        if isinstance(ty, RefinedType):
            # The chain's base: a refinement over a data type is stated
            # whatever the type's own fields hold.
            if isinstance(base, AdtType):
                return True
        if base in (INT, NAT):
            return True
        if not isinstance(base, AdtType):
            return False  # pragma: no mutate — equivalent: answering True here only spends a fresh quantifier name, so the facts differ by a bound variable's name alone; measured (core digest SAME with bound names normalised)
        key = self._type_key(base)
        if key in visited:
            return False  # pragma: no mutate — equivalent: answering True here only spends a fresh quantifier name, so the facts differ by a bound variable's name alone; measured (core digest SAME with bound names normalised)
        visited.add(key)
        if any(self._states_reachable(arg, visited)
               for arg in base.type_args):
            return True
        for ctor in self._adt_constructor_names(base):
            fields = self._payload_field_types(ctor, base)
            if (fields
                    and  # pragma: no mutate — equivalent: `or` only answers True for a constructor with no fields, which spends a fresh quantifier name, so the facts differ by a bound variable's name alone; measured (core digest SAME with bound names normalised)
                    any(self._states_reachable(f, visited) for f in fields)):
                return True
        return False  # pragma: no mutate — equivalent: answering True here only spends a fresh quantifier name, so the facts differ by a bound variable's name alone; measured (core digest SAME with bound names normalised)

    def _fresh_quantifier_name(self, stem: str) -> str:
        """A binder name unique within this run.

        Two element goals in one query must not share a bound variable name:
        Z3 would still treat them as distinct binders, but a shared name makes
        a counterexample unreadable, and nested quantifiers over
        `Array<Array<T>>` would print the same symbol at both depths.
        """
        self._quantifier_seq += 1
        return f"{stem}${self._quantifier_seq}"

    def _check_nested_refinement_obligation(
        self,
        decl: ast.FnDecl,
        value_node: ast.Expr,
        formal_ty: Type | None,
        smt: SmtContext,
        slot_env: SlotEnv,
        assumptions: list[object],
        *,
        site: str,
        callee: str | None = None,
    ) -> None:
        """The nested refinements of a value at its target
        (:meth:`_nested_refinement_discharge`), then the ``Nat`` components
        no refinement states (:meth:`_discharge_boundary_components`)."""
        with self._deciding(
                smt, "refine_bind", value_node, inclusive=True):  # #1925
            self._nested_refinement_discharge(
                decl, value_node, formal_ty, smt, slot_env, assumptions,
                site=site, callee=callee)
            self._discharge_boundary_components(
                decl, value_node,
                decl.return_type if (site == "return type"
                                     and value_node is decl.body) else None)

    def _nested_refinement_discharge(
        self,
        decl: ast.FnDecl,
        value_node: ast.Expr,
        formal_ty: Type | None,
        smt: SmtContext,
        slot_env: SlotEnv,
        assumptions: list[object],
        *,
        site: str,
        callee: str | None = None,
    ) -> None:
        """Obligate a value against the refinements written INSIDE its target
        type — the argument-position twin of the construction-site rule (#1410).

        A callee is verified ONCE, and it assumes its parameter's payload
        refinements: ``consume(@Option<PosInt>)`` proves ``@Int.result > 0``
        from the payload's ``> 0``.  That is sound exactly while some producer
        discharged the payload — a construction site's ``refine_bind``, a
        refined return, R1's param-assume.  A construction in argument position
        IS obligated (the ``ConstructorCall`` field loop); a value that arrives
        any other way was asked nothing, so a payload no producer established
        satisfied the parameter silently and the callee's Tier-1 proof rested
        on nothing.  Weakening the callee per-caller is not available —
        modular verification makes that proof once — so the ARGUMENT is
        obligated instead.

        Where every row of the value is a component's, at a `let`, an
        argument or a returned leaf, none is decided here: the walk decides
        each by its own component (:py:meth:`_decided_by_component`).  What
        is left is a value whose rows the walk does not reach, a return's at
        its declared type.

        One rule, whatever the argument's shape.  A CONSTRUCTION is the single
        exclusion — its own site already carries the obligation, so a second
        record here would double-count one fact — and it holds only when
        EVERY value-producing leaf constructs
        (:py:meth:`_all_leaves_construct`), because a join with one
        constructed arm establishes nothing about the other.

        Discharge is ALWAYS a solver query.  There is no type-comparison
        shortcut: an earlier draft answered ``verified`` whenever the source
        type already carried the same refinements — R3 lifted to nested
        positions — and PR #1420's review (F4) showed that certifies a
        DECLARED type nothing obligates.  A `launder(@Option<Int> ->
        @Option<PosInt>) { @Option<Int>.0 }` and a `let @Option<PosInt> =
        mkint(x)` both publish the refined type without establishing it, and
        the shortcut turned each from a silent absence into an affirmative
        Tier-1 record counted in ``tier1_verified``.  A ``verified`` here now
        only ever comes from a discharged obligation.

        The query is the predicate over the value under the context's own
        facts, with no premise taken from the value's type (#1716): the
        facts its leaves state are in the context already (a slot's binder,
        a call's declared refined return through the gate, a pattern
        binder's guard, each branch under its path condition), withheld into
        ``_tainted_facts`` where a producer disclosed them (#1363), so a goal
        that holds only from them comes back ``disclosed`` and lands at Tier
        3 rather than Tier 1.  The premises the value's type added moved no
        status over every leaf kind measured, and taken from a join's
        recorded type they proved the very payload asked.
        """
        if (not self._has_nested_refinement(formal_ty)
                or not self._rows_taking(value_node, "refine_bind")
                or self._decided_by_component(value_node)):
            return
        if self._all_leaves_construct(value_node):
            if site == "return type" and value_node is decl.body:
                # #1695: the return type's component rows, which code
                # generation checks at the return, hold by the body's
                # constructions, each of whose fields is its own row: proved
                # where every one of those is proved, and left to the
                # return's check (`tier3`, settled by its row) where one is
                # not.  A field's record stands where it is located (a piped
                # stage's at the stage); a guarded or undecided field proves
                # nothing here, since its row is settled later, and a body
                # with no field record proves nothing.
                spans = {(sp.line, sp.column) for n in fold.walk(value_node)
                         if (sp := _site_span(n)) is not None}
                fields = [o for o in self.obligations
                          if o.fn_name == decl.name and o.kind == "refine_bind"
                          and (o.line, o.column) in spans]
                held = bool(fields) and all(
                    o.status == "verified" for o in fields)
                self._record_obligation(
                    decl.name, "refine_bind", value_node,
                    "verified" if held else "tier3", components=True)
            return
        # #1430 stage 1b: a carrier boundary that carries an element-wise
        # runtime guard makes an undecided element obligation GUARDED —
        # `tier3`, counting in `tier3_runtime` — rather than disclosed.
        # Claimed only where codegen actually emits one: the TYPE half is
        # `_element_guard_emitted`, which mirrors the emitter's base and
        # projection tables, and the SITE half is
        # `carriers.ELEMENT_GUARD_SITES`, the roster of positions the element
        # emitter is WIRED at.  That roster is deliberately not the scalar
        # predicate's positions: the scalar predicate and the
        # element walk are different lowerings with different reach, and
        # reading the scalar one for this question recorded `tier3` at a
        # closure boundary whose module carried no element loop at all — a
        # status promising a check nothing emitted, which is the #1362
        # invariant one level in.  Stage 1 assumed the element fact with no
        # guard anywhere, which let a violating element laundered through an
        # opaque producer reach a Tier-1-clean callee and refute its
        # postcondition at run time.
        val = smt.translate_expr(value_node, slot_env)
        if val is None:
            self._record_refined_bind_tier3(
                decl, value_node, site,
                reason=(
                    "the value being narrowed is outside the SMT layer's "
                    "decidable fragment, so there is no term to test the "
                    "target type's nested refinements against"
                ),
                components=True,
            )
            return
        goal_facts, complete = self._nested_refinement_facts(
            smt, formal_ty, val)
        if not goal_facts:
            self._record_refined_bind_tier3(
                decl, value_node, site,
                reason=self._nested_unstatable_reason(formal_ty),
                components=True,
            )
            return
        # #1716: no premise from the value's type.  The facts a value's
        # leaves state are in the solver context already (a slot's binder,
        # a call's declared refined return, a pattern binder's guard, each
        # branch under its path condition), and a value whose term holds a
        # stand-in (#1696) carries its type's facts and no component's
        # (R2).  Measured over every leaf kind (an index read, a pattern
        # binder, a destructure, a `State` `get`, an `apply_fn` result, a
        # `map_get` read, a `match` arm, a `let`, a slot, a call, a join),
        # the premises the value's type added moved no status; and taken
        # from a join's recorded type they proved the very payload this
        # obligation asks, where the type stated one arm's refinement.
        # #1930: a recursive position the goal asks of a construction is
        # earned from the level the construction writes there, where that
        # level is whole (`_recursive_earnings`).
        premises = [*assumptions,
                    *self._recursive_earnings(smt, goal_facts)]
        goal = z3.And(*goal_facts) if len(goal_facts) > 1 else goal_facts[0]
        result = smt.check_valid(goal, premises, own=val)
        if self._refuted_only_over_a_placeholder(
                smt, val, z3.Not(goal), result, premises):
            # As at every narrowing (#1480 review): a payload refuted only
            # over a placeholder names no value the program produces.
            self._record_refined_bind_tier3(
                decl, value_node, site,
                reason=_PLACEHOLDER_REFINEMENT_REASON,
                components=True,
            )
            return
        if result.status == "verified" and complete:
            self._record_obligation(
                decl.name, "refine_bind", value_node, "verified",
                components=True)
        elif result.status == "verified":
            self._record_refined_bind_tier3(
                decl, value_node, site,
                reason=self._nested_unstatable_reason(formal_ty),
                components=True,
            )
        elif result.status == "violated":
            self._record_obligation(
                decl.name, "refine_bind", value_node, "violated",
                error_code="E505", counterexample=result.counterexample,
                components=True,
            )
            self._report_nested_refinement(
                decl, value_node, formal_ty, site, result.counterexample,
                refuted=result.refuted)
        else:
            self._record_refined_bind_tier3(
                decl, value_node, site,
                reason=self._undecided_reason(result.status),
                components=True,
            )

    @staticmethod
    def _nested_unstatable_reason(formal_ty: Type | None) -> str:
        """Why a nested-refinement obligation could not be fully stated (#1410).

        Naming the type is what makes the disclosure actionable: the reader has
        to know WHICH position was left unproved, and the shapes that reach
        here — a recursive ADT, an ``Array`` element, an unmodelled predicate —
        are all read off the target type.
        """
        return (
            "the target type "
            f"`{pretty_type(formal_ty) if formal_ty is not None else '?'}` "
            "writes a refinement at a position this run cannot state as a "
            "predicate over the value — a recursive constructor field, an "
            "array element (which would need a quantifier over indices), or "
            "a predicate outside the decidable fragment — so the payload's "
            "invariant is neither proved here nor established by the producer"
        )

    def _report_nested_refinement(
        self,
        decl: ast.FnDecl,
        node: ast.Expr,
        formal_ty: Type | None,
        site: str,
        counterexample: Counterexample | None,
        *,
        refuted: Refuted = "input",
    ) -> None:
        """Emit the E505 for an undischarged NESTED refinement (#1410).

        Separate wording from :py:meth:`_report_refined_binding` because the
        claim is different: there the value itself narrows into a refined slot,
        here a value's PAYLOAD has to satisfy a refinement its target type
        writes on a component.  Pointing the reader at "the value" would send
        them to check the wrong thing.
        """
        ce_text = counterexample_text(
            counterexample, renamed=self._inputs_renamed(
                decl, node, counterexample))
        target = pretty_type(formal_ty) if formal_ty is not None else "the target type"  # pragma: no mutate — the fallback is unreached: the one caller returns before here when formal_ty is None (_has_nested_refinement(None) is False); the text the line writes is pinned whole by test_repro_the_emitters_no_template_rebinds_for_say_whose_names
        description = (
            f"Value passed as a {site} in '{decl.name}' "
            f"{'may' if refuted == 'input' else 'does'} not satisfy the "
            f"refinement `{target}` writes on a component of its type."
        )
        if refuted != "input":
            description += " " + _no_input_text(refuted, "value")
        # #1430: name the PRODUCER whose contract leaves the component
        # unestablished.  A counterexample over an element is a value of an
        # uninterpreted carrier sort — `Array_Int!val!0` — which describes the
        # absence of a constraint rather than a program, so on its own it
        # tells the reader nothing they can act on.  Which call to go and
        # annotate is the actionable half.
        producer = node.name if isinstance(node, ast.FnCall) else None
        if producer is not None:
            description += (
                f"\n  `{producer}` is the producer: its declared return type "
                f"and its ensures() say nothing about this component, so "
                f"nothing establishes the invariant `{target}` asks for."
            )
        if ce_text and refuted == "input":
            description += f"\n  {ce_text}"
        self._error(
            node,
            description,
            rationale=(
                "A refinement written inside a type — an ADT payload, a tuple "
                "component — is an invariant of every value of that type, and "
                "the receiving function is verified ONCE assuming it holds. "
                "The obligation to establish it therefore belongs to whoever "
                "supplies the value: a construction site discharges it at "
                "construction, and a value produced any other way discharges "
                "it here.  This one is neither established by the argument's "
                "own declared type nor provable from what is known about it."
            ),
            fix=(
                _no_input_fix(
                    refuted, "value",
                    "the value so that the component's predicate holds")
                if refuted != "input" else
                "Give the producer a contract that establishes the component "
                "invariant (an ensures() implying the predicate, or a declared "
                "return type carrying the same refinement), or narrow the "
                "value explicitly at a site where the predicate can be proved."
            ),
            spec_ref=(
                'Chapter 2, Section 2.6 "Refinement Types" and Chapter 6, '
                'Section 6.8 "Summary of Verification Tiers"'
            ),
            error_code="E505",
        )

    def _reject_or_excuse_concrete_violation(
        self,
        decl: ast.FnDecl,
        value_node: ast.Expr,
        refined_ty: Type,
        smt: SmtContext,
        assumptions: list[object],
        *,
        site: str,
        value: str,
    ) -> None:
        """Report a literal that fails its predicate — unless it cannot run.

        A binding obligation is CONDITIONAL: *if* control reaches this site,
        the value satisfies the predicate.  :py:meth:`SmtContext.check_valid`
        discharges it as ``premises => goal`` with ``smt._path_conditions``
        folded in, so premises no state satisfies discharge it vacuously —
        which is why a base the verifier DOES model accepts a violating value
        under ``if @Int.0 < 0`` beneath ``requires(@Int.0 > 0)``.

        Folding the predicate on the literal answers the UNCONDITIONAL
        question instead, and on a dead branch the two disagree.  Rejecting
        there is a false rejection of exactly the kind the concrete gate was
        scoped to avoid, arriving through the path conditions rather than
        through the base — and it would make an unmodelled base STRICTER
        about which paths exist than a modelled one, which no reading of
        §2.6.4 supports.

        So where the predicate is false, ask the solver the one question that
        remains: is this site reachable at all — ``premises => False``, valid
        exactly when the premises are unsatisfiable.  Its three answers are
        the three a modelled base would give for the same site, which is the
        point: ``verified`` means unreachable, so the obligation discharges
        vacuously; ``violated`` means the solver exhibited a state satisfying
        the premises, so the violation is real and loud, or that a known call
        shows the branch never runs, where it is refused all the same (#509,
        spec §6.4.2); and no verdict means
        the solver could not settle reachability, where a definite E505 would
        claim a refutation nothing backs, so the site discloses instead.

        The satisfied direction takes none of this: ``premises => True`` is
        valid however the premises turn out, so its answer is already final
        (see the caller).
        """
        reachable = smt.check_valid(z3.BoolVal(False), list(assumptions))
        if reachable.status == "verified":
            self._record_obligation(
                decl.name, "refine_bind", value_node, "verified")
            return
        if reachable.status != "violated":
            self._record_refined_bind_tier3(
                decl, value_node, site,
                reason=self._unsettled_reachability_reason(
                    value, reachable.status),
            )
            return
        self._record_obligation(
            decl.name, "refine_bind", value_node, "violated",
            error_code="E505",
        )
        self._report_refined_binding(
            decl, value_node, refined_ty, site, None, concrete_value=value,
            refuted=reachable.refuted)

    @staticmethod
    def _unsettled_reachability_reason(value: str, status: str) -> str:
        """Why a failing literal was disclosed rather than rejected (#1251).

        The predicate is decided — it is false of *value* — and what is not
        decided is whether the narrowing can be reached, so the disclosure
        says exactly that rather than implying the predicate was the obstacle.
        Derived, not fixed, because the solver-outcome half comes from
        :py:meth:`_undecided_reason` like every other non-verdict text — named
        for THAT QUESTION rather than for "the obligation", since the
        obligation is not what went undecided here: the query that came back
        without a verdict was the reachability one.
        """
        return (
            f"the value {value} does not satisfy the predicate, but whether "
            "this narrowing can be reached at all could not be settled: "
            + ContractVerifier._undecided_reason(status, subject="that question")
        )

    @staticmethod
    def _undecided_reason(status: str, subject: str = "the obligation") -> str:
        """Why ``check_valid`` neither proved nor refuted the obligation (#1251).

        :py:meth:`~vera.smt.SmtContext.check_valid` has FIVE outcomes, and the
        three that reach a Tier-3 demotion are not the same event.  ``unknown``
        is the solver declining to decide — a timeout, or a goal outside what
        it can settle.  ``opaque`` is the #1696 verdict (#1199's before it):
        the solver decided promptly and SAT, but the query rests on a
        stand-in for a value the verifier cannot translate
        (``SmtContext._stand_in``) and the goal holds for some value of it,
        so the model refutes nothing the program produces and must not be
        reported as a definite E505.

        Shared by both demotion families — the refinement predicate and the
        ``>= 0`` narrowing (E504) — so the wording names the OBLIGATION rather
        than either family's goal.  The narrowing family carried the same
        conflated sentence the refinement family did until this derivation
        reached it.

        *subject* is what the solver returned no decision ABOUT, and it is a
        parameter because one caller does not ask about the obligation at all:
        :py:meth:`_unsettled_reachability_reason` asks whether the site can be
        reached, and splicing "no decision on the obligation" there would name
        the wrong undecided question in a text whose entire purpose is naming
        the right one.  Every other caller takes the default.

        Collapsing the two into "the solver timed out" is the misattribution
        this issue is about, one level down: it names an event that did not
        happen and sends the reader to raise a timeout that was never hit.
        One derivation, called from every site that demotes on a non-verdict,
        so a fifth outcome cannot be silently absorbed by whichever branch
        happens to catch it.

        Every reachable status is therefore handled BY NAME and anything else
        raises, rather than falling through to the no-decision text: a catch-all
        ``else`` would re-create the very defect this function exists to remove,
        one status further out.  ``verified`` and ``violated`` never arrive —
        callers branch on them first — and ``unsupported``, which
        :py:class:`~vera.smt.SmtResult`'s annotation once listed, is produced by
        nothing: ``check_valid`` is the only constructor and it returns exactly
        the ones ``SmtResult`` lists.  A future status is a decision about what to tell
        the reader, so it fails here rather than quietly wearing wrong text.
        """
        if status == "opaque":
            return (
                "the only countermodel ran over an opaque stand-in for a "
                "value the verifier cannot translate, or over a value outside "
                "its type, which refutes nothing the program produces"
            )
        if status == "unknown":
            return f"the solver returned no decision on {subject}"
        if status == "disclosed":
            return (
                "the only proof available leans on a declared-type fact this "
                "run disclosed as neither proved nor guarded, so it is a "
                "Tier-3 truth rather than a Tier-1 proof"
            )
        if status == "ended":
            return _ENDED_REASON
        raise ValueError(
            f"no demotion reason for solver status {status!r}: "
            "every outcome that can reach a Tier-3 demotion must say what it "
            "was, so add a branch here rather than letting it inherit "
            "another outcome's text"
        )

    @staticmethod
    def _refined_bail_reason(
        refined_ty: Type, value_term: object | None,
    ) -> str:
        """Why a refined-return check bailed before reaching the solver (#1251).

        The two return-position sites fold "the body did not translate" and
        "the predicate did not translate" into one ``goal is None``, and they
        call for opposite actions — rewrite the body, or accept that the base
        is unmodelled.  Split by which one it was.
        """
        if value_term is None:
            return (
                "the returned expression is outside the SMT layer's decidable "
                "fragment, so there is no term to test the predicate against"
            )
        return ContractVerifier._refined_untranslatable_reason(refined_ty)

    @staticmethod
    def _refined_untranslatable_reason(refined_ty: Type) -> str:
        """Why :py:meth:`_translate_refined_predicate` returned None (#1251).

        Two causes reach that None and they call for different actions, so a
        single sentence covering both misinforms whichever reader gets the
        other one.  The predicate may genuinely be outside the fragment — an
        undecidable construct, or an operand the SMT layer defers on — or the
        BASE may be one the verifier does not model, in which case the
        predicate was never given a value to reason about and may be perfectly
        decidable.  ``{ @Byte | @Byte.0 < 10 }`` initialised to ``200`` is the
        second: ``200 < 10`` decides, and decides FALSE, but ``Byte`` is not
        among the five bases :py:meth:`_base_slot_name` models, so nothing was
        ever asked (#1251).

        Both causes are read off the chain's PRIMITIVE base, so a refinement
        over a refinement is diagnosed by what it bottoms out in rather than
        by the intermediate alias standing between them.
        """
        # The chain's PRIMITIVE base, because that is the one
        # `_translate_refined_predicate` gates on.  Reading one level named an
        # intermediate alias — `Pos` for a chain over `@Int` — as the base the
        # verifier does not model, which is false twice over: `Pos` is not a
        # base the gate ever consults, and the chain IS modelled, so a Tier-3
        # here has the OTHER cause and the reader was sent to the wrong one
        # (R-1431 / CodeRabbit review of PR #1453).
        parts = ContractVerifier._refined_chain(refined_ty)
        if parts is None:  # pragma: no cover — caller checked the shape
            return "the refinement's shape is not one the verifier models"
        base, _predicates = parts
        if ContractVerifier._base_slot_name(base) is None:
            return (
                f"the verifier does not model `{pretty_type(base)}` as a "
                "refinement base — only Int, Nat, Bool, Float64 and String "
                "carry an SMT sort here — so the predicate was never given a "
                "value to reason about; the predicate itself may well be "
                "decidable"
            )
        return (
            "the predicate is outside Z3's decidable fragment (an undecidable "
            "construct, or an operand the SMT layer defers on)"
        )

    def _record_refined_bind_tier3(
        self,
        decl: ast.FnDecl,
        value_node: ast.Expr,
        site: str,
        *,
        reason: str,
        components: bool = False,
    ) -> None:
        """Record a Tier-3 ``refine_bind`` outcome — the predicate was not
        discharged statically — distinguishing codegen-guarded boundary sites
        from unguarded internal ones (#746), mirroring
        :py:meth:`_record_nat_bind_tier3`.

        *reason* is WHY, as a clause the emitters splice into the E506
        rationale (#1251).  It is required rather than defaulted because there
        is no honest default: the causes are an untranslatable value, a base
        the verifier does not model, a predicate outside the fragment, an
        opaque scrutinee or destructure source, an opaque closure body, and
        the two non-verdicts — and a caller that has not decided which one it
        is has not finished thinking about the branch it is on.  Callers
        derive it from :py:meth:`_refined_untranslatable_reason`,
        :py:meth:`_refined_bail_reason` or
        :py:meth:`_undecided_reason` wherever the answer depends on
        state, and pass a literal only where the site itself is the cause.

        Whether a runtime check guards the site is its row's, in the
        obligation table (#1695): the record is ``tier3`` here, and
        :meth:`_settle_rows` keeps it ``tier3`` where the row has a check and
        discloses it (``tier3_unguarded``, with the row's reason) where it has
        none.

        Required and non-EMPTY: an empty string is a caller that has not
        decided wearing the shape of one that has, and it renders the same
        broken sentence a missing reason would.

        *components*: the query left undecided was the refinements below
        the head (:meth:`_record_obligation`)."""
        if not reason:
            raise ValueError(
                "a refinement Tier-3 demotion emits an E506 that must say "
                f"why (site {site!r} in {decl.name!r}): `reason` is empty"
            )
        # Whether a check guards the site is its row's (#1695): the record
        # is `tier3`, and `_settle_rows` discloses it where the row has none.
        self._record_obligation(
            decl.name, "refine_bind", value_node, "tier3",
            error_code="E506", components=components,
        )
        self._note_static_reason(self.obligations[-1], reason)
        self._report_refined_runtime(decl, value_node, site, reason)

    def _check_generic_refined_return(
        self, decl: ast.FnDecl, ret_type: Type,
        enclosing: tuple[ast.FnDecl, ...] = (),
    ) -> None:
        """Discharge a *concrete* refined return on a generic function (#746).

        The generic path skips full SMT (TypeVar params/contracts can't be
        represented), but a concrete refined return obligation is independent
        of the type parameters, so the declaration context every check shares
        (`_fresh_smt`), with TypeVar params as ``Int`` stand-ins stating
        nothing, suffices to translate the body and discharge the predicate.
        Verified at Tier 1; a counterexample is an E505; an
        untranslatable body or predicate falls to the runtime guard (E506,
        ``tier3``), exactly as on the non-generic path."""
        if decl.body is None:  # pragma: no cover — caller guards this
            return
        # #1208: the ONE path that renders a still-GENERIC signature, so the
        # forall narrowing is load-bearing here — `type T = Int;` shadowed by
        # `forall<T>` would otherwise merge `@T` and `@Int` parameters into one
        # stack the checker kept apart.  The ancestor chain rides along for the
        # same reason the main path (`_verify_fn` step 3) threads it: a
        # `where`-helper inherits its ancestors' type parameters, which is the
        # accumulation `slots.fn_scopes` performs.  Every ancestor that reaches
        # this site today is already monomorphized (a still-generic parent
        # returns before step 9, so only its clones recurse into `where_fns`),
        # so the chain contributes nothing yet; passing it keeps the two
        # `_fn_naming_scope` calls from disagreeing if that ever changes.
        fn_env = self._fn_naming_scope(
            self._current_alias_env, decl, enclosing)
        # #1928 review: the prologue every declaration check shares, so this
        # path holds every hook the main path's context holds (a stand-in's
        # type facts, its ranges, whether a row producing its value has a
        # check, a refuted call's clause) and cannot fall behind it.  Safe on
        # the warm shared context: the caller returns before any other
        # context of this function is built, and a parent's check finishes
        # before its `where` helpers are verified (`_verify_fn` step 9).
        # #1455, second site: the SAME lexical chain the main path binds.
        smt = self._fresh_smt(
            CalleeScope(fn_env, self._scoped_fn_lookup(decl, enclosing)))
        smt.open_entry()
        slot_env, _, assumptions = self._declare_parameters(
            smt, decl, [self._written_type(p) for p in decl.params], fn_env)
        # Assume translatable preconditions too — a `requires(...)` may imply
        # the return predicate.
        for contract in decl.contracts:
            if isinstance(contract, ast.Requires) and not self._is_trivial(
                contract
            ):
                z3_pre = smt.translate_expr(contract.expr, slot_env)
                if z3_pre is not None:
                    assumptions.append(z3_pre)
        for a in assumptions:
            smt.assume_everywhere(a)

        smt.set_point_order(evaluation_order(decl.body))
        body_expr = smt.translate_expr(decl.body, slot_env)
        goal = (
            self._translate_refined_predicate(
                smt, ret_type, body_expr,
                known=smt.last_is_known(decl.body))
            if body_expr is not None else None
        )
        if goal is None:
            self._record_refined_bind_tier3(
                decl, decl.body, "return type",

                reason=self._refined_bail_reason(ret_type, body_expr))
            return
        with self._about("refine_bind", decl.body):
            result = smt.check_valid(goal, list(assumptions), own=body_expr)
        if result.status == "verified":
            self._record_obligation(
                decl.name, "refine_bind", decl.body, "verified")
        elif result.status == "violated":
            self._record_obligation(
                decl.name, "refine_bind", decl.body, "violated",
                error_code="E505", counterexample=result.counterexample,
            )
            self._report_refined_binding(
                decl, decl.body, ret_type, "return type",
                result.counterexample, refuted=result.refuted,
            )
        else:  # pragma: no cover — no solver verdict (unknown / #1199 opaque)
            self._record_refined_bind_tier3(
                decl, decl.body, "return type",

                reason=self._undecided_reason(result.status))

    def _check_refined_binding_obligation_term(
        self,
        decl: ast.FnDecl,
        term: z3.ExprRef,
        refined_ty: Type,
        smt: SmtContext,
        assumptions: list[object],
        *,
        site: str,
        node: ast.Expr,
        source_ty: Type | None = None,
    ) -> None:
        """Discharge a refinement predicate for a *projected* value — an ADT
        sub-pattern field or a non-literal destructure component — whose Z3
        *term* we already have (#746, the refinement analogue of
        :py:meth:`_check_nat_binding_obligation_term`).

        The accessor term carries no *intrinsic* facts, but *source_ty* — the
        projected field/component's own declared type — does: a `@Nat` field is
        ``>= 0``, a refined field satisfies its predicate.  Those invariants are
        sound premises about *term* (the field already carries them, established
        at construction), so they are assumed before the target check.  Without
        them a projection from a `@Nat` field into `{ @Nat | true }` would be a
        false E505 — Z3 inventing a negative payload the field type forbids (CR
        a48cd2c).  An obligation still undischarged under those premises is a
        genuine E505.  Anything short of a verdict is an E506 Tier-3 warning
        that NAMES its cause (#1251): a base the verifier does not model or a
        predicate outside the fragment, via
        :py:meth:`_refined_untranslatable_reason`, and either non-verdict via
        :py:meth:`_undecided_reason`.  Whether these projection sites are
        codegen-guarded is the row's guard in the obligation table (#1695),
        never restated here.  *node* gives the diagnostic
        location.
        """
        with self._deciding(
                smt, "refine_bind", node, inclusive=True):  # #1925
            goal = self._translate_refined_predicate(smt, refined_ty, term)
            if goal is None:
                self._record_refined_bind_tier3(
                    decl, node, site,
                    reason=self._refined_untranslatable_reason(refined_ty))
                return
            local_assumptions = list(assumptions)
            if source_ty is not None:
                src_fact = self._term_source_fact(smt, source_ty, term)
                if src_fact is not None:
                    # #1413: the SECOND reader.  The premise is sound on the rule
                    # `_term_source_fact` states — every producer of a refined
                    # value is obligated to discharge it — and a DISCLOSED
                    # producer is the case that rule does not cover.  Through the
                    # shared gate, so it cannot drift from the other two; when it
                    # withholds, the non-verdict branch below already reports the
                    # Tier-3 E506 with `_undecided_reason("disclosed")`'s wording.
                    local_assumptions.extend(self._established_facts(
                        [src_fact], source=node, term=term, smt=smt))
            result = smt.check_valid(goal, local_assumptions, own=term)
            if self._refuted_only_over_a_placeholder(
                    smt, term, z3.Not(goal), result, local_assumptions):
                # The `@Nat` twin's gate (#1480 review): a sub-pattern bind over
                # a `match` binder whose scrutinee does not translate was E505
                # in a `requires` on a program that runs, where its guard traps
                # on a violating payload.
                self._record_refined_bind_tier3(
                    decl, node, site,
                    reason=_PLACEHOLDER_REFINEMENT_REASON)
                return
            if result.status == "verified":
                self._record_obligation(decl.name, "refine_bind", node, "verified")
            elif result.status == "violated":
                self._record_obligation(
                    decl.name, "refine_bind", node, "violated",
                    error_code="E505", counterexample=result.counterexample,
                )
                self._report_refined_binding(
                    decl, node, refined_ty, site, result.counterexample,
                    refuted=result.refuted,
                    clause=self._discharging_clause(
                        smt, goal, local_assumptions, result.counterexample))
            else:  # pragma: no cover — no solver verdict (unknown / #1199 opaque)
                self._record_refined_bind_tier3(
                    decl, node, site,
                    reason=self._undecided_reason(result.status))

    def _term_source_fact(
        self, smt: SmtContext, source_ty: Type, term: z3.ExprRef,
    ) -> object | None:
        """A Z3 fact a projected *term*'s declared *source_ty* guarantees — a
        refined source's full predicate (incl. its `>= 0` Nat conjoin), or
        `>= 0` for a bare `@Nat` field — so a projection from a refined/Nat
        source isn't rejected for lack of the invariant it carries (#746).
        ``None`` for an unconstrained base (e.g. bare `@Int`).

        Sound because every *producer* of a refined value is obligated to
        discharge it: a refined ADT/tuple component at its construction site
        (the ``ConstructorCall`` obligation — the tuple branch added by the
        PR-review fix), a refined parameter by R1 param-assume (callers
        discharge it), a refined return at the return position.  So a
        ``SlotRef`` / ``FnCall`` source provably carries its component
        refinements.  At an untrusted FFI boundary the R1 param-assume for a
        tuple-component-refined parameter (and a tuple-component-refined return)
        is additionally backed at run time by codegen's per-component boundary
        guard (``_emit_component_refinement_guards``), so even an external
        caller cannot launder a violating component past the assume.

        Refined is checked first since a refinement-over-`@Nat` subsumes
        `>= 0`.  But when that full predicate is Tier 3 (untranslatable), we
        must NOT drop to ``None``: a refinement *over* `@Nat` still guarantees
        the base `>= 0`, so we fall through to the bare-`@Nat` fact rather than
        letting a projection into a weaker `{ @Nat | true }` falsely model a
        negative payload the field forbids (CR d338946)."""
        if self._is_refined_type(source_ty):
            pred = self._translate_refined_predicate(smt, source_ty, term)
            if pred is not None:
                refined_fact: object = pred  # widen to silence z3 Any leak
                return refined_fact
            # Full predicate untranslatable — keep the base invariant if @Nat
            # (falls through to the check below); else no fact.
        if self._is_nat_type(source_ty):
            nat_fact: object = term >= 0  # z3 BoolRef; widen to silence Any leak
            return nat_fact
        return None

    def _instantiated_field_types(
        self, ctor_name: str, scrut_ty: Type | None,
    ) -> tuple[Type, ...] | None:
        """A constructor's field types instantiated against *scrut_ty*'s
        type arguments (#747) — mirrors the checker's ``_check_ctor_pattern``.

        ``None`` when the constructor or the scrutinee's ADT type is
        unknown, so callers leave the sub-pattern unchecked rather than
        guess at a narrowing.
        """
        ci = self._lookup_constructor_info(ctor_name)
        if ci is None or ci.field_types is None:
            # #1201: the builtin tuple carrier has no registry constructor
            # entry, but its "field types" ARE the scrutinee's component
            # type args — positional and total.  Without this a match over
            # a `Tuple<Nat, Nat>` parameter bound its `@Nat` components
            # with no source fact (a valid ensures over one was falsely
            # violated) and a genuine `@Nat` narrowing of an Int component
            # was silently unobligated.  #1397 reserves `Tuple` in BOTH the
            # data and the constructor namespace (E158), so no user
            # declaration registers under the name and the lookup above
            # fails only for the carrier.  Do not lean on that alone: the
            # `base_ty.name == "Tuple"` test below is what actually keeps
            # this arm to the carrier, and it must stay even if the
            # reservation is ever narrowed.
            if ctor_name == "Tuple":
                base_ty = (scrut_ty.base
                           if isinstance(scrut_ty, RefinedType) else scrut_ty)
                if (isinstance(base_ty, AdtType)
                        and base_ty.name == "Tuple" and base_ty.type_args):
                    return base_ty.type_args
            return None
        field_types = ci.field_types
        if ci.parent_type_params:
            # Generic constructor: its declared field types carry the parent's
            # TypeVars, which only the scrutinee's instantiation resolves.  If
            # that instantiation isn't readable (scrutinee not a resolved
            # AdtType with type args), return None so the caller leaves the
            # sub-pattern unchecked rather than obligate against an
            # unsubstituted TypeVar field — matching the docstring's "unknown
            # scrutinee" contract (CR #756).
            if isinstance(scrut_ty, RefinedType):
                # A refined ADT scrutinee (`{ @Option<Int> | P }`) hides the
                # `Option<Int>` base, so unwrap it before reading the type args
                # — else a generic constructor's fields are left uninstantiated
                # and the sub-pattern narrowing is missed (a false Tier-1; CR
                # PR-review).
                scrut_ty = scrut_ty.base
            if not (isinstance(scrut_ty, AdtType) and scrut_ty.type_args):
                return None
            mapping = dict(zip(ci.parent_type_params, scrut_ty.type_args))
            field_types = tuple(substitute(ft, mapping) for ft in field_types)
        return field_types

    def _subpattern_source_facts(
        self,
        scrutinee: ast.Expr,
        scrutinee_z3: object,
        pattern: ast.ConstructorPattern,
        smt: SmtContext,
    ) -> list[object]:
        """The arm-local Z3 facts each *direct* refined / ``@Nat`` sub-pattern
        binding carries from its field's DECLARED (source) type — PURE, with no
        obligation side effects (CR PR-review).

        Two consumers seed these into an arm's assumptions: the narrowing walk
        (``_obligate_subpattern_narrowings`` → ``_discharge_binding_rows``)
        so a downstream ``@Nat`` narrowing of a bound payload
        discharges, AND ``_walk_for_calls`` so a call **precondition** in the
        arm body discharges — preconditions are collected in the earlier main
        pass, not the narrowing walk, so without this a valid
        ``Some(@PosInt) -> needs_positive(@PosInt.0)`` false-E501s.

        Sound because it uses the field's SOURCE type: a non-narrowing refined
        field (``Option<PosInt>``) carries its predicate (the scrutinee's type
        establishes it), while a genuine narrowing (``Option<Int>`` bound as
        ``@PosInt``) yields no fact (source is ``Int``) and stays *obligated*,
        never assumed.  Only the projectable opaque-scrutinee path yields facts;
        a constructor-application scrutinee binds concrete arguments the body
        reasons about directly.  That last test is made of the scrutinee's TERM,
        in :py:meth:`_subpattern_source_facts_term` — the syntactic check here
        catches only the scrutinee spelled as a literal ``ConstructorCall``, and
        a ``let``-bound tuple reaches the match as a slot reference (#1332).
        Recurses into nested constructor patterns
        (``Some(Some(@PosInt))``) so a nested bind's invariant is carried too
        (CR PR-review)."""
        if scrutinee_z3 is None:
            return []
        if (isinstance(scrutinee, ast.ConstructorCall)
                and scrutinee.name == pattern.name):
            return []  # literal scrutinee — concrete args, not accessors
        facts = self._subpattern_source_facts_term(
            self._resolved_type_of(scrutinee), scrutinee_z3, pattern, smt)
        # #1363: the declared type these facts are read off may belong to a
        # callee whose OWN obligation for it was disclosed rather than
        # discharged.  That question, and what to do about it, belong to
        # :py:meth:`_established_facts` — the one gate every reader shares.
        return self._established_facts(
            facts, source=scrutinee, term=scrutinee_z3, smt=smt)

    def _destructure_readings(
        self, value: ast.Expr, value_z3: z3.ExprRef, idx: int,
        smt: SmtContext,
    ) -> list[object]:
        """The SMT layer's hook (``SmtContext._destructure_reading_hook``,
        #1930): what a destructure's binders of a recursive data type read
        of the level their type states (:py:meth:`_recursive_reading`), over
        the components of *value_z3* its constructor *idx* projects, through
        the one gate a reader asks (:py:meth:`_established_facts`), as a
        `match` arm's binders read it (:py:meth:`_subpattern_source_facts`).
        A value built here reads nothing: its components are its
        construction's arguments (#1332).  The ranges of each component are
        readable whoever built the value: a definition is no fact of a
        declared type (:py:meth:`_read_ranges`, #1731)."""
        sort = value_z3.sort()
        field_types = self._instantiated_field_types(
            sort.constructor(idx).name(), self._resolved_type_of(value))
        if (field_types is None
                or len(field_types) != sort.constructor(idx).arity()):
            return []
        components = [(field_ty, sort.accessor(idx, i)(value_z3))
                      for i, field_ty in enumerate(field_types)]
        for field_ty, component in components:
            self._read_ranges(smt, field_ty, component)
        if _is_built_here(value_z3):
            return []
        facts: list[object] = []
        for field_ty, component in components:
            reading = self._recursive_reading(smt, field_ty, component)
            if reading is not None:
                facts.append(reading)
        return self._established_facts(
            facts, source=value, term=value_z3, smt=smt)

    def _set_fn_scope(
        self, decl: ast.FnDecl, enclosing: tuple[ast.FnDecl, ...],
    ) -> None:
        """Bind the per-function lexical scope, from one ``(decl, enclosing)``.

        The visible ``where``-helper names (#1399's `_local_fn_names_in_scope`),
        the owning top-level name those helpers' disclosures are keyed under
        (#1418 review F3), and the citation list that belongs to this function
        and no other — all three derived here so they cannot disagree about
        which function is under verification, and called at the ONE place that
        knows: the entry to :py:meth:`_verify_fn`.
        """
        self._bind_fn_scope(decl, enclosing)
        self._tainted_sites = []

    def _bind_fn_scope(
        self, decl: ast.FnDecl, enclosing: tuple[ast.FnDecl, ...],
    ) -> None:
        """Bind the three names of *decl*'s lexical scope and nothing else.

        :py:meth:`_set_fn_scope` is this and a fresh citation list, at a
        function's entry.  :py:meth:`_verify_fn` binds the scope a second
        time once the function's ``where`` helpers are verified, each of
        which bound its own: what the function records after them (the rows
        below a head, the hand-down's) is the function's, and a record made
        under a helper's scope is keyed as a helper's, where a caller that
        looks the function up by its own name does not find it.
        """
        self._scope_fn_names = frozenset(
            wfn.name
            for group in (decl, *enclosing)
            for wfn in group.where_fns or ()
        )
        # `enclosing` is built by APPENDING each parent — `top -> H1 -> H2`
        # gives H2 `(top, H1)` — so the OUTERMOST is index 0.  Taking the
        # last recorded H2 under `H1$where$H2` while H1 looked it up as
        # `top$where$H2`, and the miss was in the unsound direction: H1
        # discharged a Tier-1 obligation from H2's disclosed result
        # (CodeRabbit, PR #1418).  One owner per top-level function is
        # the whole point of the key.
        self._scope_owner = enclosing[0].name if enclosing else decl.name
        # Which of the two the obligations recorded under this scope belong to.
        # `_scope_owner` alone cannot say: for a top-level function it IS the
        # function's own name, so a helper and its owner are indistinguishable
        # by it.
        self._scope_is_helper = bool(enclosing)

    def _result_disclosed_key(self, name: str, *, is_helper: bool) -> str:
        """The key a forwarding function's disclosure is recorded under (F3).

        A top-level name is its own key: it is visible program-wide, and every
        other disclosure set here is keyed that way.  A ``where`` helper's is
        qualified by the top-level owner whose scope it lives in, because its
        bare name means different functions in different owners — and keying
        it bare made one owner's tainted helper demote another owner's clean
        caller, which is a completeness loss rather than a soundness one but
        is a loss all the same.

        Two helpers of the same name under ONE top-level owner still share a
        key.  That is the diamond #991 addresses for resolution and this does
        not: the residual is a demotion, the safe direction, and narrowing it
        further means carrying the whole lexical chain as the key rather than
        its root.
        """
        return disclosed_key(name, self._scope_owner if is_helper else "")

    def _scoped_forwarder_hit(self, name: str) -> bool:
        """Whether *name*, called from the scope under verification, resolves
        to a ``where`` helper this run found to be forwarding a disclosed
        value (F3).

        Asked only for a name the lexical chain actually supplies
        (`_scope_fn_names`), so a top-level call is never answered by another
        function's helper — the mirror of the visibility test
        `_local_fn_names_in_scope` already applies to the manifest consult.

        Stamps the REASON as the other two routes do.  The demotion's wording
        turns on it, and a route that answers "yes, withheld" without one
        falls back to the "disclosed" default — so the same refuted producer
        read "could neither prove nor guard" when it was spelled as a `where`
        helper and "proved FALSE" when it was spelled as a top-level
        function.  `unestablished_reasons` already holds the helper's entry,
        keyed by the same `disclosed_key` spelling this branch tests with;
        the branch simply never read it (review of PR #1415, J2).
        """
        if name not in self._scope_fn_names:
            return False
        key = self._result_disclosed_key(name, is_helper=True)
        if key not in self._disclosed_fns:
            return False
        reason = self._unestablished.get(key)
        if reason is not None:
            self._tainted_reasons.add(reason)
        return True

    def _disclosed_call_for_value(
        self, call_node: ast.Expr,
    ) -> tuple[bool, list[DisclosureSite]]:
        """The SMT layer's hook: is this call disclosed, and on whose word?

        `_scrutinee_is_disclosed_call` records an imported disclosure's
        citation site as it consults the manifest, which is right when it is
        asked AT the place a fact is withheld — the site then belongs to this
        function's demotion.  This hook asks at every modelled call instead,
        which is earlier and more often, so a site left on the live list here
        would be cited by a demotion that had nothing to do with it: a
        function that calls an imported disclosed helper and is demoted for an
        unrelated local reason would name the import as the culprit.

        So the site is taken back off the list and returned, for the SMT layer
        to park on the term the call produced.  It is put back by
        :py:meth:`_established_facts`, and only if that value's facts are the
        ones actually withheld — which is what makes the citation true of the
        demotion that carries it, and is also how a `let`-bound imported call
        keeps its citation at all, its scrutinee being a slot reference by the
        time anything asks.
        """
        before = len(self._tainted_sites)
        hit = self._scrutinee_is_disclosed_call(call_node)
        sites = self._tainted_sites[before:]
        del self._tainted_sites[before:]
        if hit and not sites:
            # A FORWARDER answers True from `_result_disclosed_fns` rather
            # than from the manifest, so it recorded nothing above — but the
            # import it forwards is exactly what a demotion here should cite,
            # and the sites were collected when its own body was translated.
            # Without this the wrapper spelling demotes with no culprit named,
            # which is the gap #1399 closed for the direct spelling.
            name = getattr(call_node, "name", "")
            sites = list(self._result_disclosed_fns.get(name, ()))
            if not sites and name:
                sites = list(self._result_disclosed_fns.get(
                    self._result_disclosed_key(name, is_helper=True), ()))
        return hit, sites

    def _produces_unchecked(self, node: ast.Node) -> bool:
        """Whether a row that produces the value of *node* has no check
        (#1928): a narrowing row under *node* whose guard emits none, or an
        operation call under it with a handler clause holding such a row
        among `_answering_clauses`.  A row with no check is counted
        whatever its proof: its status is settled after the stand-in that
        asks is made."""
        for sub in fold.walk(node):
            parts: list[ast.Node] = [sub]
            if isinstance(sub, ast.FnCall):
                for clause in self._answering_clauses(sub):
                    parts.extend(fold.walk(clause))
            for part in parts:
                if any(r.kind in ("refine_bind", "nat_bind")
                       and not r.guard.check
                       for r in self._table.rows_at(part)):
                    return True
        return False

    def _answering_clauses(
        self, call: ast.FnCall,
    ) -> tuple[ast.HandlerClause, ...]:
        """The handler clauses of *call*'s name whose rows decide whether
        its value is checked (#1928).

        A call inside a handler's body is answered by that handler's
        clause: the lexical map, keyed by the call's own node (a call
        inside an instance clone by the clone's node, whose ids are
        fresh).  A call outside every handler performs the intrinsic
        operation and reads the cell (spec 7.5.2: a clause's transform does
        not cross a call boundary), so no clause's ``resume`` answers it;
        for it the name map's clauses of that name are read all the same,
        a conservative over-approximation (a clause's ``with`` override
        writes the cell such an operation reads, and the cell's other
        writes are #1897's rows), uniform across the entry program, every
        linked module and every instance clone.  Built once per verifier
        (`_build_answers`)."""
        if self._answers is None:
            self._answers = self._build_answers()
        lexical, named = self._answers
        found = lexical.get(obligation_table.ObligationTable._key(call))
        return found if found else named.get(call.name, ())

    def _build_answers(self) -> tuple[
            dict[object, tuple[ast.HandlerClause, ...]],
            dict[str, tuple[ast.HandlerClause, ...]]]:
        """`_answering_clauses`'s two maps over its roots, the entry
        program's declarations, every linked module's and every instance
        clone: ``lexical``, a call's key to the clauses of its name of the
        handlers whose body it stands in, and ``named``, an operation's
        name to every clause of that name."""
        key = obligation_table.ObligationTable._key
        lexical: dict[object, tuple[ast.HandlerClause, ...]] = {}
        named: dict[str, tuple[ast.HandlerClause, ...]] = {}
        linked = self._typed.linked
        roots: list[ast.Node] = [tld.decl for tld in
                                 linked.program.declarations]
        roots.extend(tld.decl for m in linked.modules
                     for tld in m.program.declarations)
        roots.extend(inst.clone for inst in self._typed.instances
                     if inst.clone is not None)
        stack: list[tuple[ast.Node, tuple[ast.HandlerClause, ...]]] = [
            (r, ()) for r in roots]
        while stack:
            cur, scope = stack.pop()
            if isinstance(cur, ast.FnCall):
                lexical[key(cur)] = tuple(
                    c for c in scope if c.op_name == cur.name)
            inner = scope  # pragma: no mutate — equivalent: `inner` is read only when `cur` is a `HandleExpr`, where the next line reassigns it; measured (W172): with None, every obligation row over 361 programs is unchanged
            if isinstance(cur, ast.HandleExpr):
                inner = scope + cur.clauses
                for c in cur.clauses:
                    named[c.op_name] = named.get(c.op_name, ()) + (c,)
            stack.extend(
                (child, inner if (isinstance(cur, ast.HandleExpr)
                                  and child is cur.body) else scope)
                for child in fold.children(cur))
        return lexical, named

    def _established_facts(
        self,
        facts: list[object],
        *,
        source: ast.Expr | None,
        term: object,
        smt: SmtContext,
    ) -> list[object]:
        """The subset of *facts* this run ESTABLISHED — all of them, or none.

        THE single gate for every reader of a value's declared-type facts
        (#1363, #1406, #1407, #1413).  There are three such readers — a
        ``match`` arm's sub-pattern bindings, the premise that lets a
        projected value re-narrow into a second refinement, and the component
        invariant a ``let``-destructure seeds — and #1363 gated one of them,
        which is how two false Tier-1s outlived it, each proving at Tier 1
        over a value the compiled program then handed back unguarded.  They
        ASK here rather than each deciding, so a fourth reader is a call to
        this function or it is a bug, and there is one place to read to learn
        what the rule is.

        Withheld, never dropped.  A fact this run did not establish goes to
        ``smt._tainted_facts``, where ``check_valid`` offers it only on the
        SECOND attempt — so a goal that needs it is still reported, as Tier 3
        rather than Tier 1, instead of failing as though nothing were known.

        *source* is the expression the value came from and *term* its Z3 term.
        Either may be absent; they answer different halves of the same
        question (see :py:meth:`_value_is_disclosed`).
        """
        if not facts:
            return facts
        owners = smt.narrowed_ids_in(term)
        if not self._value_is_disclosed(source, term, smt):
            # #1897: the value's type here may be one a narrowing in this
            # function gave it.  Then the fact is that narrowing's own goal,
            # and the narrowing's own query never reads it
            # (`SmtContext.check_valid`'s *own*).  Every other query reads
            # it where the narrowing's row is checked, since the check runs
            # before any reader of the type it gives; where the row is not
            # checked, only the narrowing's own proof establishes it, so it
            # is withheld as a disclosed producer's is.
            if not owners:
                return facts
            if not owners & smt.unestablished_narrowed_ids():
                smt.assume_narrowed(cast("list[z3.ExprRef]", facts), owners)
                return []
            smt.withhold_narrowed(
                cast("list[z3.ExprRef]", facts), owners)
            self._tainted_reasons.add("narrowed")
            return []
        if owners:
            # Disclosed and narrowed: withheld as disclosed, and kept from
            # the narrowing's own query as well.  The narrowing is one of
            # the reasons, and the only one where the value is disclosed
            # for its producer's unchecked row alone (#1928,
            # `SmtContext._inherit_disclosure`, which records none): the
            # note then names the narrowing, and a disclosed call's reason
            # beside it gets the neutral wording a mix gets.
            smt.withhold_narrowed(cast("list[z3.ExprRef]", facts), owners)
            self._tainted_sites.extend(smt.disclosed_term_sites(term))
            self._tainted_reasons.add("narrowed")
            return []
        # Attribute it.  A syntactic hit recorded its own site as it consulted
        # the manifest; a TERM hit's site was parked on the value when the
        # call produced it (`_disclosed_call_for_value`), so bring it across
        # now — the demotion that follows is the one it is true of.  Duplicates
        # are harmless: both citation texts dedupe on `site.cite()`.
        self._tainted_sites.extend(smt.disclosed_term_sites(term))
        for fact in facts:
            smt.withhold(fact)  # #1925: where the reader reads it
        return []

    def _note_narrowing(
        self, expr: ast.Expr, term: object, env: SlotEnv, smt: SmtContext,
    ) -> None:
        """The SMT layer's hook (``SmtContext._narrowing_hook``, #1897):
        record *term*, the value *expr* translated to, where a narrowing row
        of the function under verification takes it, so a fact read off the
        type that row gives the value is withheld from the row's own query.

        A narrowing row is a ``refine_bind`` row below the head: the table
        lists one exactly where the value's own type does not state the
        refinement its position's type writes there (`_refined_paths`), at a
        `let`, a field, a tuple component, a store, a `put`, an argument and
        a return, and at a binder over the value it takes apart (*steps*
        down to the component).  A head refinement takes no record here: its
        binder reads a fresh guarded value (`_guarded_binder_values`)."""
        frame = self._fn_frames[-1] if self._fn_frames else None
        if frame is None or not frame.rows:
            return
        narrowed_at = _narrowed_at(frame)
        key = obligation_table.ObligationTable._key(expr)
        parts: Sequence[ast.Expr] = ()
        if isinstance(expr, ast.ArrayLit):
            parts = expr.elements
        elif (isinstance(expr, ast.FnCall)
              and expr.name in _builtin_fn_names()):
            parts = expr.args
        leaves = (narrowing.value_leaves(expr)
                  if narrowing.flow_arms(expr) is not None else ())
        for made_of in (leaves, parts):
            # A term made from narrowed values: a join's (a block's tail, an
            # `if`, a `match`, a `handle`), whose leaves they are, where a
            # requirement handed down narrows at the leaves and the join's
            # term (a stand-in, for a `handle`) holds none of them by
            # occurrence; or a built-in's (an array literal or a store
            # holding one, a read back out of that store), whose parts hold
            # them, related to its parts by an axiom or not at all.  Its
            # type is theirs, so it is established no further than they
            # are, and its lineage is theirs: the narrowed ids it was made
            # from, which keep a fact read off it from those narrowings'
            # own queries (`SmtContext.check_valid`'s *own*).
            held = [self._holds_narrowed(p, env, smt, frame)
                    for p in made_of]
            if any(h for h, _, _ in held):
                smt.note_narrowed(
                    cast("z3.ExprRef", term),
                    all(est for h, est, _ in held if h),
                    parents=set().union(*(ids for _, _, ids in held)))
        for steps, checked in narrowed_at.get(key, ()):
            component = term
            for ctor, i in steps:
                try:
                    sort = component.sort()  # type: ignore[attr-defined]
                    idx = smt._find_ctor_index(sort, ctor)
                except z3.Z3Exception:  # pragma: no cover — not a datatype
                    idx = None
                if idx is None:
                    component = None
                    break
                component = sort.accessor(idx, i)(component)
            if component is not None:
                smt.note_narrowed(cast("z3.ExprRef", component), checked)
        ids = smt.narrowed_ids_in(term)
        if ids:
            frame.narrowed_nodes[key] = frame.narrowed_nodes.get(
                key, True) and not ids & smt.unestablished_narrowed_ids()
        # The term this node translated to under *env*, for a parent built-in
        # to read (`_holds_narrowed`); the env is kept with it, so an id a
        # collected env leaves free is never read as another's.
        frame.met[(key, id(env))] = (env, term)
        self._note_minted(expr, term, smt, env)

    def _record_narrowed_reason(self) -> None:
        """A fact about a call's result was withheld for the unchecked
        narrowings the result is made from (#1897; the SMT layer's
        ``_narrowed_withheld_hook``): the narrowing is a reason, as where
        `_established_facts` withholds a type fact for one."""
        self._tainted_reasons.add("narrowed")

    def _note_minted(
        self, expr: ast.Expr, term: object, smt: SmtContext,
        env: SlotEnv | None = None,
    ) -> None:
        """THE rule for a minted term (#1897): in a function whose table
        holds a narrowing with no check, a term the solver mints for a value
        (a stand-in, a clause binder, `apply_fn`'s result, a call's result)
        may stand for that narrowing's value carried where the lineage
        cannot follow (a thrown value, a closure's capture, a function
        value's result), so its type is established no further than that
        row's proof, which is discharged without its readers' facts.  It is
        noted as made from every unestablished narrowing noted so far.

        Two kinds of term leave that function-wide rule.  A call to a
        declared callee whose effect row is pure and none of whose
        parameters may hold a function returns a value made from its
        arguments or from its own rows, and its own table answers for
        those: its result is noted only where an argument holds an
        unestablished narrowed value, as made from the ids its arguments
        hold (`_call_lineage`).  An effect operation's result (a `get`, any
        operation call) is not noted: an unchecked narrowing whose row the
        solver proves (a handler's initial value) and one it does not are
        told apart only after the facts are assumed, so the function-wide
        rule would withdraw a `get`'s facts wherever a refined cell starts
        from a proved value.  What that leaves open, a value written to a
        `State` cell by an unchecked narrowing and read back by `get`, is
        pinned in `tests/test_reader_fact_1897.py`.

        An array literal and a built-in other than `apply_fn` are exempt:
        `_note_narrowing` reads them through their parts.  So is a reference
        (a slot, ``@T.result``) to a call's result the call rule decided:
        the rule is the producer's, and a reference keeps the note the call
        left, clean or made from its arguments' narrowings.

        Asked by `_note_narrowing`, the hook every translated term passes
        through, with the term's *env*, and, without one, by the SMT
        layer's call translation (``SmtContext._call_result_note_hook``)
        before it reads the callee's facts about the result: its
        postconditions, its refined return's predicate and the refinements
        inside its return type follow this note, held apart where the
        result is noted unestablished, as the result's type facts are."""
        frame = self._fn_frames[-1] if self._fn_frames else None
        if (frame is not None and frame.rows
                and _holds_unchecked_narrowing(frame)
                and _minted(term, smt)
                and cast("z3.ExprRef", term).get_id() not in smt._narrowed_ids
                and not isinstance(expr, ast.ArrayLit)
                and not (isinstance(expr, ast.FnCall)
                         and expr.name in _builtin_fn_names()
                         and expr.name != "apply_fn")
                and not self._performs_an_operation(expr, smt)):
            tid = cast("z3.ExprRef", term).get_id()
            if (isinstance(expr, (ast.SlotRef, ast.ResultRef))
                    and tid in frame.linked_results):
                return
            linked = self._call_lineage(expr, term, env, smt, frame)
            if linked is not None:
                frame.linked_results.add(tid)
            if linked is None:
                smt.note_narrowed(
                    cast("z3.ExprRef", term), False,
                    parents=set(smt.unestablished_narrowed_ids()))
            elif linked[0]:
                smt.note_narrowed(
                    cast("z3.ExprRef", term), False, parents=linked[1])

    def _performs_an_operation(
        self, expr: ast.Expr, smt: SmtContext,
    ) -> bool:
        """Whether *expr* performs an effect operation (`_note_minted`): a
        qualified operation call, or a bare call whose name no built-in and
        no declared function takes and an operation in scope does."""
        if isinstance(expr, ast.QualifiedCall):
            return True
        return (isinstance(expr, ast.FnCall)
                and expr.name not in _builtin_fn_names()
                and not smt._is_user_fn(expr.name)
                and self.env.lookup_effect_op(expr.name) is not None)

    def _call_lineage(
        self, expr: ast.Expr, term: object, env: SlotEnv | None,
        smt: SmtContext, frame: _FnFrame,
    ) -> tuple[bool, set[int]] | None:
        """The call rule of `_note_minted`: for a call to a declared callee
        whose effect row is pure and none of whose parameters holds a
        function, whether an argument holds an unestablished narrowed value
        and the narrowed ids the arguments hold; ``None`` for any other
        term, and for a call whose arguments' terms cannot all be read (the
        function-wide rule then holds).

        The arguments are read as `_holds_narrowed` reads a built-in's
        parts, off the terms the translation made of them: under *env*
        where the hook asks, and otherwise under the environment whose
        terms the result is named by (`SmtContext._named`'s key for a call
        is its arguments' term ids)."""
        if (not isinstance(expr, (ast.FnCall, ast.ModuleCall))
                or smt._fn_lookup is None
                or expr.name in _builtin_fn_names()):
            return None
        info = smt._fn_lookup(expr.name)
        if (info is None or not isinstance(info.effect, PureEffectRow)
                or any(self._may_hold_function(t, set())
                       for t in info.param_types)):
            return None
        args = [a for a in expr.args if not isinstance(a, ast.UnitLit)]
        if not args:
            return False, set()
        if env is None:
            env = self._call_env(expr, term, smt, frame)
            if env is None:
                return None
        unestablished = False
        ids: set[int] = set()
        for arg in args:
            met = frame.met.get(
                (obligation_table.ObligationTable._key(arg), id(env)))
            if met is None or met[0] is not env:
                return None
            held, established, found = self._holds_narrowed(
                arg, env, smt, frame)
            unestablished = unestablished or (held and not established)
            ids |= found
        return unestablished, ids

    @staticmethod
    def _call_env(
        expr: ast.FnCall | ast.ModuleCall, term: object,
        smt: SmtContext, frame: _FnFrame,
    ) -> SlotEnv | None:
        """The environment *expr*'s arguments were translated under, found
        by the term ids *term*, the call's result, is named by
        (`CallKey.args`: one id per argument the translation kept, a
        zero-size position dropped as `_translate_call_args` drops it);
        ``None`` where no environment met every kept argument at the
        id its position holds.  The whole vector, position by position: an
        environment that met one argument at its id may be another
        translation of the same node, one that shares that argument's term
        and holds another value in the rest."""
        name = cast("z3.ExprRef", term).decl().name()  # an app: `_minted`
        arg_ids: tuple[int, ...] | None = None
        for key, spelled in smt._names.get(
                f"_call_{expr.name}_{expr.span.line}_{expr.span.column}"
                if expr.span is not None else f"_call_{expr.name}",
                {}).items():
            if spelled == name and isinstance(key, CallKey):
                arg_ids = key.args
        info = smt._fn_lookup(expr.name) if smt._fn_lookup else None
        if arg_ids is None or info is None:
            return None
        zero_size = smt._zero_size_params(info)
        kept = [obligation_table.ObligationTable._key(a)
                for i, a in enumerate(expr.args)
                if not (i < len(zero_size) and zero_size[i])]
        if not kept or len(kept) != len(arg_ids):
            return None
        for (key, env_id), (env, _) in frame.met.items():
            if key != kept[0]:
                continue
            if all((met := frame.met.get((k, env_id))) is not None
                   and met[0] is env
                   and cast("z3.ExprRef", met[1]).get_id() == want
                   for k, want in zip(kept, arg_ids)):
                return env
        return None

    def _may_hold_function(self, ty: Type, seen: set[str]) -> bool:
        """Whether a value of *ty* may hold a function (`_call_lineage`): a
        function type, or a type whose arguments, base or constructors'
        fields may; a data type this namespace does not know is taken as
        one that may."""
        if isinstance(ty, FunctionType):
            return True
        if isinstance(ty, RefinedType):
            return self._may_hold_function(ty.base, seen)
        if not isinstance(ty, AdtType):
            return False
        if any(self._may_hold_function(t, seen) for t in ty.type_args):
            return True
        if ty.name in seen or ty.name in ("Tuple", "Array", "Map", "Set"):
            return False
        seen.add(ty.name)
        adt = self.env.lookup_type(ty.name)
        if adt is None:
            return True
        return any(self._may_hold_function(f, seen)
                   for c in adt.constructors.values()
                   for f in c.field_types or ())

    def _note_narrowed_binder(
        self, value: ast.Expr, steps: tuple[tuple[str, int], ...],
        stand_in: object, smt: SmtContext,
    ) -> None:
        """Record *stand_in*, what a walk binds where it cannot read the
        value, as narrowed when a narrowing row takes *value* at *steps*
        or below them (#1897): the binder's type is that narrowing's, and it
        is established where every such row is checked."""
        frame = self._fn_frames[-1] if self._fn_frames else None
        if frame is None or not frame.rows:
            return
        at = _narrowed_at(frame).get(
            obligation_table.ObligationTable._key(value))
        below = [checked for s, checked in at or ()
                 if s[:len(steps)] == steps]
        if below:
            smt.note_narrowed(
                cast("z3.ExprRef", stand_in),  # pragma: no mutate — equivalent: `typing.cast` returns its value unchanged, its type argument is read by mypy alone (the value's own mutants crash every note: measured)
                all(below))

    def _holds_narrowed(
        self, part: ast.Expr, env: SlotEnv, smt: SmtContext, frame: _FnFrame,
    ) -> tuple[bool, bool, set[int]]:
        """Whether *part*'s value holds a narrowed one (#1897), whether every
        narrowed value it holds is established, and the narrowed ids it
        holds, read off the term the translation made of it under *env*
        (`_FnFrame.met`), never by translating it again: a second
        translation mints stand-ins and asserts facts afresh, and running
        the hook on the part's own parts doubled the cost at each level of
        nested built-ins.  A part a narrowing row takes holds the value the
        row narrows, established where every row at it is checked.  A part
        the translation did not reach (a built-in it reads as a stand-in
        does not translate its arguments, nor does a `handle` its leaves)
        is read by its nodes: one a narrowing row takes or one met
        narrowed, or a slot reference whose value holds a narrowed one;
        such a part is taken as not established."""
        key = obligation_table.ObligationTable._key(part)
        narrowed_at = _narrowed_at(frame)
        rows = narrowed_at.get(key, ())
        if not smt._narrowed_terms and not rows:
            return False, True, set()
        met = frame.met.get((key, id(env)))
        if met is not None and met[0] is env:
            ids = smt.narrowed_ids_in(met[1])
            return (bool(ids) or bool(rows) or key in frame.narrowed_nodes,
                    not ids & smt.unestablished_narrowed_ids()
                    and all(checked for _, checked in rows)
                    and frame.narrowed_nodes.get(key, True),
                    ids)
        if key in frame.narrowed_nodes:
            return True, frame.narrowed_nodes[key], set()
        held = False
        ids = set()
        for node in fold.walk(part):
            node_key = obligation_table.ObligationTable._key(node)
            if node_key in narrowed_at or node_key in frame.narrowed_nodes:
                held = True
            elif isinstance(node, ast.SlotRef):
                found = smt.narrowed_ids_in(
                    smt._translate_slot_ref(node, env))
                held = held or bool(found)
                ids |= found
        return held, not held, ids

    def _disclosure_is_live(self, smt: SmtContext) -> bool:
        """Whether this run has disclosed anything at all.

        The cheap precondition for the whole mechanism.  With nothing
        disclosed every gate below answers False, so a caller that would have
        to WORK to supply :py:meth:`_established_facts` its arguments — the
        destructure reader translates its source expression — asks this first
        and skips.  That keeps the cost on programs that actually have a
        disclosure, which, measured over the corpus, is none of them."""
        return bool(self._disclosed_fns or smt._disclosed_terms)

    def _value_is_disclosed(
        self, source: ast.Expr | None, term: object, smt: SmtContext,
    ) -> bool:
        """Whether a value came from a function this run disclosed.

        The whole of the #1363 rule, in the form that does not depend on how
        the value was spelled (#1406, #1407).  Two questions, either of which
        is enough:

        * is *source* written AS a disclosed call
          (:py:meth:`_scrutinee_is_disclosed_call`) — the answer that still
          works when the value has no Z3 term at all; and
        * is *term* a disclosed call's result
          (:py:meth:`SmtContext.term_is_disclosed`) — the answer that follows
          the value through a ``let``, a destructure, a projection, a branch
          join, and through any wrapper the fixpoint has by now marked
          disclosed in its own right.

        Neither subsumes the other.  A scrutinee the SMT layer could not
        translate has no term but is still a recognisable call; a ``let``-bound
        one has a term but is a slot reference.  Asking both is what makes the
        demotion a property of the value rather than of the syntax."""
        return (
            (source is not None
             and self._scrutinee_is_disclosed_call(source))
            or smt.term_is_disclosed(term)
        )

    def _scrutinee_is_disclosed_call(self, scrutinee: ast.Expr) -> bool:
        """Whether *scrutinee* is a call to a function that was disclosed.

        THREE places a disclosure can live, and a call has to be checked
        against all of them or the taint stops at whichever spelling the
        lookup does not know (#1399):

        1. This run's own set — a local callee, and also an UNSHADOWED
           imported generic, whose clone this run verifies under its bare
           name (`_verify_shadowed_module_generics`).
        2. The ``mod$<path>$<name>`` key a SHADOWED or private imported
           generic's clone is verified under here.  ``ModuleCall.name`` stays
           bare, so a disclosure that did reach this run's stream still
           missed on the lookup (CR 3519156263) — the same key mismatch, one
           layer in.
        3. The defining module's own manifest, for an imported callee this
           run never verifies at all.  That is the #1399 case: the library's
           obligations are not in this stream and never will be, so no amount
           of reading the stream can find them.

        Route 3 is the only one that can trigger a module's verification, and
        each consumer reaches it only where a declared-type fact is actually
        in play — the narrowing walk asks for a scrutinee it has already found
        carries sub-pattern facts, and the #1410 argument obligation asks only
        for an argument whose parameter type writes a refinement on a
        component — so a program that imports without either shape pays
        nothing for the manifest.
        """
        if not isinstance(scrutinee, (ast.FnCall, ast.ModuleCall)):
            return False
        name = scrutinee.name
        if name in self._disclosed_fns:
            reason = self._unestablished.get(name)
            if reason is not None:
                self._tainted_reasons.add(reason)
            return True
        # F3: a `where` helper's forwarding is keyed under its owner, so the
        # bare-name test above cannot see it; this asks the scoped question,
        # and only for a name the lexical chain supplies.
        if self._scoped_forwarder_hit(name):
            return True
        # A bare call: consult the module's manifest only if the call
        # actually REACHES the import.  `_scoped_fn_lookup` is how every other
        # part of the verifier answers that — the declaration's own
        # `where`-helpers, then each enclosing parent's, then the top-level
        # function, then the flat registry — and it is installed on the SMT
        # context for the function under verification, so asking it here means
        # the demotion follows the same resolution the proof does.
        #
        # Reading the flat `_top_level_fn_infos` instead was over-rejecting in
        # a way that reached users: a `where` helper sharing a name with any
        # public name a direct import supplies demoted its parent's
        # postcondition, although the call reaches the helper and the helper
        # verifies clean, with no route to the answer but renaming a private
        # helper.  "The conservative side is the safe one" holds for a
        # disclosure nobody can see; it does not hold for a false E534 on a
        # correct program.
        if name in self._local_fn_names_in_scope():
            return False
        if self._decl_fn_scope is not None:
            # An imported generic's clone is under verification, and its bare
            # calls resolve in the DECLARING module's namespace (#1241), not
            # in this program's import map.  This run's map cannot answer for
            # them, and guessing from it would attribute another module's
            # import to this one.
            return False
        ident = self._decl_of_link.get(name)
        if ident is None or not ident.owner or ident.owner[0].startswith("<"):
            return False
        return self._consult_manifest(ident.owner, ident.name)

    def _consult_manifest(self, path: tuple[str, ...], name: str) -> bool:
        """Whether *path*'s module disclosed *name*, recording the site.

        The site is what the demotion's diagnostic cites (#1399, finding 4).
        Recorded HERE, at the one place an imported disclosure is consulted,
        so a caller cannot answer True and forget to say where the answer
        came from.
        """
        site = self._imported_disclosed(path).get(name)
        if site is None:
            return False
        self._tainted_sites.append(site)
        # H1: the importer discards the library's obligations, so the reason
        # has to travel with the name or the citation can only guess.
        self._tainted_reasons.add(site.reason)
        return True

    def _report_disclosed_demotion(
        self,
        node: ast.Node,
        subject: str,
        *,
        closing: str = "Contract will be checked at runtime.",
    ) -> None:
        """The ONE emitter of E534 (#1399, #1403 review F1).

        Both callers say the same thing about the same phenomenon — an
        obligation that holds only from a fact some run disclosed — and they
        differ only in what they name and which trap backs them.  Kept as one
        function rather than two `self._warning` calls sharing a code so the
        wording, the rationale and the citation cannot drift apart, and so the
        code stays a single site for `check_diagnostic_fields`.

        ONE citation, literal at the call below, for both callers: E534 names
        one concept — an obligation that fell to Tier 3 because a fact it
        needed was disclosed — and §6.8 is where that tier is accounted for.
        A per-caller citation would have to be passed in, and a non-literal
        `spec_ref` is one the gate cannot validate against the spec at all.
        """
        self._warning(
            node,
            self._disclosed_demotion_text(subject, closing=closing),
            rationale=self._disclosed_demotion_rationale(),
            spec_ref='Chapter 6, Section 6.8 "Summary of Verification Tiers"',
            error_code="E534",
            tier=3,
        )

    def _record_ended(
        self, decl: ast.FnDecl, kind: ObligationKind,
        node: ast.Expr | ast.Contract, subject: str,
        *,
        closing: str = "Contract will be checked at runtime.",
        span_node: ast.Expr | None = None,
    ) -> None:
        """Record an obligation proved only from a fact whose last point is
        past (`SmtResult`'s ``ended``, #2074), and say so: Tier 3 behind the
        obligation's own check.

        The one place such a record is made, for every kind but a refinement
        narrowing, whose E506 carries the same reason.  A row with no check
        is disclosed as any other (`_settle_rows`), and the reason noted
        here is the one its disclosure gives."""
        self._record_obligation(
            decl.name, kind, node, "tier3", error_code="E544",
            span_node=span_node)
        self._note_static_reason(self.obligations[-1], _ENDED_REASON)
        self._warning(
            span_node or node,
            f"{subject} holds only from a fact learned where the program "
            f"may have stopped early. {closing}",
            rationale=(
                f"It is not proved, because {_ENDED_REASON}.  Such a fact is "
                "read only up to the end of the code that learned it, so a "
                "proof resting on it later is a Tier-3 truth, not a Tier-1 "
                "proof."
            ),
            fix=_ENDED_FIX,
            spec_ref='Chapter 6, Section 6.4.3 "Primitive Operation Safety"',
            error_code="E544",
            tier=3,
        )

    def _record_undecided_safety(
        self,
        decl: ast.FnDecl,
        kind: ObligationKind,
        node: ast.Expr,
        result: SmtResult,
        *,
        subject: str,
        otherwise: ObligationStatus,
    ) -> None:
        """Record a §6.4.3 safety obligation that no verdict settled (#1403).

        ``disclosed`` is not the same non-verdict as ``opaque`` or a timeout.
        It means the goal WOULD have proved, from a fact the producing
        module's own run could neither prove nor guard — so the site falls to
        its codegen trap for a REASON the reader can act on, and one recorded
        with no code and no warning tells them nothing.  That was the shape of
        the regression this closes: `100 / @PosInt.0` in an arm whose producer
        was disclosed went from a refused ``E526`` to ``ok: true`` carrying a
        silent ``div_zero``/``tier3`` (review of PR #1415, F1).  It also broke
        the ``verify --json`` partition table's own contract, which says a
        ``tier3`` is surfaced as an informational warning.

        *otherwise* is the status this site recorded before — passed in rather
        than re-derived, because the sites disagree (a `div_zero` maps a
        solver ``unknown`` to ``timeout``, an `index_bounds` to ``tier3``) and
        this helper must not quietly harmonise them.
        """
        if result.status == "disclosed":
            self._record_obligation(
                decl.name, kind, node, "tier3", error_code="E534",
            )
            self._report_disclosed_demotion(
                node, subject,
                closing=_TRAP_GUARDS,
            )
            return
        if result.status == "ended":
            self._record_ended(
                decl, kind, node, subject, closing=_TRAP_GUARDS)
            return
        self._record_obligation(decl.name, kind, node, otherwise)

    def _disclosed_demotion_text(
        self, subject: str, closing: str = "Contract will be checked at "
        "runtime.",
    ) -> str:
        """The E534 description, naming the culprit when it is an import.

        *subject* names the obligation this demoted — "Postcondition in
        'f'", "Division in 'f'" — because the rule is about the ARM's
        obligations, not only its contracts (#1403 review, F1): every
        obligation discharged inside a match arm reads the arm's facts,
        so every one of them can be demoted by a disclosure and every one
        must say so.

        In one file the reader already has the culprit: the ``E504`` that
        disclosed the fact is in the same output, a few lines away.  Across an
        import it is not, and cannot be — the library's diagnostics belong to
        the library's run, which this one discards on purpose — so the
        importing message has to carry the reference itself or the reader is
        told only that something, somewhere, was not established.
        """
        if not self._tainted_sites:
            return f"{subject} holds only from {self._withheld_phrase()}. {closing}"
        cited = list(dict.fromkeys(
            site.cite() for site in self._tainted_sites
        ))
        modules = {site.module for site in self._tainted_sites}
        fact = "a fact" if len(cited) == 1 else "facts"
        # Counted per NOUN, not once for the whole sentence: two functions of
        # ONE module are two facts and one module, and pluralising both from a
        # single `len(sites) > 1` would name one module in the plural.
        owner = (
            "that module's" if len(modules) == 1 else "those modules'"
        )
        return (
            f"{subject} holds only from {fact} of {', '.join(cited)}, "
            f"which {owner} own verification {self._withheld_verb()}. "
            f"{closing}"
        )

    def _withheld_verb(self) -> str:
        """What the DEFINING run did, for a citation that names the module.

        The clause after "which that module's own verification …" has to agree
        with the reason the same way the un-cited sentence does; hardcoding
        "could neither prove nor guard" made the importer's message claim
        something untrue of a library whose obligation was refuted (#1415
        review, H1) — my own cell caught it after the reason was already
        travelling correctly.
        """
        reasons = self._tainted_reasons
        if len(reasons) == 1:
            return {
                "refuted": "proved FALSE",
                "undecided": "could not decide within the budget",
            }.get(next(iter(reasons)), "could neither prove nor guard")
        if not reasons:
            return "could neither prove nor guard"
        return "did not establish"

    def _withheld_phrase(self) -> str:
        """How to describe the facts withheld from the function in hand.

        One reason gets its own words; a mix gets the neutral statement that
        covers all three, because "proved FALSE" and "could not decide" are
        contradictory claims and a sentence asserting both would be wrong
        whichever way the reader took it.
        """
        reasons = self._tainted_reasons
        if len(reasons) == 1:
            return UNESTABLISHED_PHRASE[next(iter(reasons))]
        if not reasons:
            return UNESTABLISHED_PHRASE["disclosed"]
        return "facts this run did not establish"

    def _disclosed_demotion_rationale(self) -> str:
        """... and the rationale, which must be true of the run that emits it.

        The unqualified "the run reported it as neither proved nor guarded" is
        false across a module boundary: THIS run reported no such thing.
        """
        opening = (
            "A declared-type fact is sound to assume once the obligation "
            "establishing it is discharged. "
        )
        if not self._tainted_sites and self._tainted_reasons == {"narrowed"}:
            # #1897: the producer is a narrowing in this very function, whose
            # own obligation is the one that must establish the fact.
            return (
                opening
                + "This one is read off a type a narrowing in this function "
                "gave the value, and only that narrowing's own obligation, "
                "discharged without it, establishes it — so a proof resting "
                "on it is a Tier-3 truth, not a Tier-1 proof."
            )
        if not self._tainted_sites:
            return (
                opening
                + "This one was disclosed instead — the run reported it as "
                "neither proved nor guarded — so a proof resting on it is a "
                "Tier-3 truth, not a Tier-1 proof."
            )
        # Agrees with the description's count, per noun (see
        # `_disclosed_demotion_text`).
        n_sites = len(dict.fromkeys(
            site.cite() for site in self._tainted_sites
        ))
        n_modules = len({site.module for site in self._tainted_sites})
        subject = "This one was" if n_sites == 1 else "These were"
        it = "it" if n_sites == 1 else "them"
        defining = (
            "the defining module's" if n_modules == 1
            else "the defining modules'"
        )
        their = "that module's" if n_modules == 1 else "those modules'"
        sets = "set" if n_modules == 1 else "sets"
        resting = "it" if n_sites == 1 else "them"
        return (
            f"{opening}{subject} disclosed instead — {defining} own "
            f"verification reported {it} as neither proved nor guarded, and "
            f"this run consumes {their} disclosed {sets} rather than {'its' if n_modules == 1 else 'their'} "
            f"obligations — so a proof resting on {resting} is a Tier-3 "
            f"truth, not a Tier-1 proof."
        )

    def _local_fn_names_in_scope(self) -> frozenset[str]:
        """Function names a bare call in the body under verification reaches
        LOCALLY — before the flat imported registry (#1399).

        The same chain :meth:`_scoped_fn_lookup` walks, as a set of names: the
        declaration's own ``where`` helpers, each enclosing parent's, and this
        program's top-level functions.  A name in it is not the import's, so
        the manifest has nothing to say about the call.

        A SET of names rather than the resolved ``FunctionInfo``, because
        identity is not stable here: the disclosure fixpoint re-registers the
        program, which builds fresh info objects while ``env.functions``
        keeps the first pass's (the injection is a ``setdefault``).
        Comparing objects therefore answered True on pass one and False on
        pass two — the demotion silently switching itself off exactly when
        the fixpoint re-ran.
        """
        return self._scope_fn_names | frozenset(self._top_level_fn_infos)

    def _imported_disclosed(self, path: tuple[str, ...]) -> ModuleManifest:
        """The disclosed-function manifest of the module at *path* (#1399).

        The index is built on first use rather than in ``__init__`` so the
        cost — one verification per module actually consulted — lands only on
        the runs that ask.  It lives on the verifier, not per pass, so the
        disclosure fixpoint (`_rerun_until_disclosure_settles`) re-reads the
        same answers instead of re-verifying the imports once per pass.
        """
        if self._disclosure_index is None:
            from vera.disclosure import ModuleDisclosureIndex
            self._disclosure_index = ModuleDisclosureIndex(
                self._source_modules, self.timeout_ms,
            )
        return self._disclosure_index.disclosed_in(path)

    def _subpattern_source_facts_term(
        self,
        scrut_ty: Type | None,
        scrut_term: object,
        pattern: ast.ConstructorPattern,
        smt: SmtContext,
    ) -> list[object]:
        """Term-keyed core of :py:meth:`_subpattern_source_facts`, recursing
        into nested constructor patterns.  *scrut_ty* is the scrutinee's
        resolved type; *scrut_term* its Z3 datatype term.  No depth cap: the
        recursion descends the (finite) pattern AST — each step is a strict
        sub-pattern — so it terminates without a backstop (CR PR-review).

        Carries the anti-circularity test in its term form: a scrutinee that is
        constructed HERE — directly, on either arm of a branch, or as a
        component read out of such a construction — yields no facts (#1332,
        #1897).  The last leg is the one a nested level needs: this call's own
        recursion hands a nested pattern an ACCESSOR applied to the outer term,
        but a nested ``match`` on a binder of a ``let``-bound construction is
        a separate call whose scrutinee is already such an accessor
        (``Link_1(Link(5, Link(@Int.0 - 1, End)))``), and
        :py:func:`_is_built_here` reads through it to the construction.

        What is withheld there is a FACT of the declared type.  The ranges of
        every component the pattern names are readable whoever built the
        value: a definition says nothing of it (:py:meth:`_read_ranges`,
        #1731), and a join of a construction with a value the solver was
        given needs it on the given side."""
        if scrut_term is None:
            return []
        field_types = self._instantiated_field_types(pattern.name, scrut_ty)
        if field_types is None:
            return []
        try:
            sort = scrut_term.sort()  # type: ignore[attr-defined]
            idx = smt._find_ctor_index(sort, pattern.name)
        except Exception:  # pragma: no cover — non-datatype scrutinee  # noqa: BLE001
            return []
        if idx is None:
            return []
        # #1332: the scrutinee was BUILT here, so its components are the
        # concrete arguments of that construction — each still carrying its
        # own narrowing obligation.  A source fact read off the declared
        # type would assume exactly what those obligations must prove, and
        # the accessor axiom reduces it to the obligation's own goal:
        # `Tuple_0(Tuple(@Int.0, 5)) >= 0` IS `@Int.0 >= 0`.  The fact is
        # true at run time only because codegen guards the destructure, so
        # assuming it to prove the guard unreachable is circular.  Nothing
        # is lost: whatever establishes the construction establishes the
        # component, and the body reasons about the argument directly.
        built = _is_built_here(scrut_term)
        facts: list[object] = []
        for i, (sub_pat, field_ty) in enumerate(
                zip(pattern.sub_patterns, field_types)):
            field_term = sort.accessor(idx, i)(scrut_term)
            if not isinstance(sub_pat, (ast.ConstructorPattern,
                                        ast.BindingPattern)):
                continue
            # #1930: a component of a recursive data type that the pattern
            # binds, or takes apart further, reads the level its type
            # states of it, where it holds that type's `refines_K` (the
            # scrutinee's own type states it of a recursive position),
            # through the same gate as the rest.
            self._read_ranges(smt, field_ty, field_term)
            if not built:
                reading = self._recursive_reading(smt, field_ty, field_term)
                if reading is not None:
                    facts.append(reading)
            if isinstance(sub_pat, ast.ConstructorPattern):
                below = self._subpattern_source_facts_term(
                    field_ty, field_term, sub_pat, smt)
                if not built:
                    facts.extend(below)
            elif not built:
                fact = self._term_source_fact(smt, field_ty, field_term)
                if fact is not None:
                    facts.append(fact)
        return facts

    def _obligate_subpattern_term(
        self,
        decl: ast.FnDecl,
        diag_node: ast.Expr,
        scrut_ty: Type | None,
        scrut_term: object,
        pattern: ast.ConstructorPattern,
        smt: SmtContext,
        assumptions: list[object],
        sources: tuple[narrowing.ComponentSource, ...],
        step: tuple[str, int],
    ) -> None:
        """Term-keyed recursive obligation for a NESTED constructor sub-pattern
        (``Some(Some(@PosInt))``): obligate each refined / ``@Nat`` narrowing
        bind against its projected field accessor, recursing through further
        nested constructor patterns (CR PR-review — closes the unguarded false
        Tier-1 where the inner ``Int -> PosInt`` narrowing was never obligated).

        *diag_node* is the outer scrutinee AST, used only for the diagnostic
        location.  Opaque (accessor-term) path only — a nested field is always a
        projection.  The nested bind's RUNTIME guard stays a #758-class deferral
        (codegen binds only direct sub-patterns), so a verified program is sound
        while an unverified compile is honestly unchecked at the nested site.
        No depth cap: the recursion descends the (finite) pattern AST — each step
        is a strict sub-pattern — so it terminates without a backstop (CR).

        *sources* supply the composite *pattern* matches — component *step*
        of the enclosing pattern (#1503).  Each bind's narrowing leg reads
        the component sources (:func:`vera.narrowing.subcomponent_sources`),
        as the top-level legs do, rather than *field_ty*, the checker's
        instantiation down the pattern, which a component built here need
        not satisfy (PR #1537 review)."""
        if scrut_term is None:
            return
        field_types = self._instantiated_field_types(pattern.name, scrut_ty)
        if field_types is None:
            return
        try:
            sort = scrut_term.sort()  # type: ignore[attr-defined]
            idx = smt._find_ctor_index(sort, pattern.name)
        except Exception:  # pragma: no cover — non-datatype scrutinee  # noqa: BLE001
            return
        if idx is None:
            return

        def ctor_matches(name: str) -> bool:
            return name == pattern.name

        def leaf_is_nat(
            leaf: narrowing.ComponentSource, index: int,
        ) -> bool | None:
            return self._declared_component_is_nat(leaf, index, pattern.name)

        for i, (sub_pat, field_ty) in enumerate(
                zip(pattern.sub_patterns, field_types)):
            field_term = sort.accessor(idx, i)(scrut_term)
            field_sources = narrowing.subcomponent_sources(
                sources, step, i, ctor_matches, self._field_is_generic)
            if isinstance(sub_pat, ast.ConstructorPattern):
                self._obligate_subpattern_term(
                    decl, diag_node, field_ty, field_term, sub_pat, smt,
                    assumptions, field_sources, (pattern.name, i))
                continue
            if not isinstance(sub_pat, ast.BindingPattern):
                continue
            target = self._written_type(sub_pat.type_expr)  # pragma: no mutate — equivalent: a binder row's target is its written type, which `_binder_target` returns without it
            if (refined := self._binder_target(sub_pat, target)) is not None:  # pragma: no mutate — equivalent: as above, the row's target is the written refinement
                if not self._narrowing_binder(
                        decl, sub_pat, "refine_bind",
                        self._refined_field_narrows(refined, field_ty)):
                    continue
                self._check_refined_binding_obligation_term(
                    decl, field_term, refined, smt, assumptions,
                    site="ADT sub-pattern bind", node=diag_node,
                    source_ty=(field_ty
                               if narrowing.all_sources_opaque(field_sources)  # pragma: no mutate — equivalent: a constructed source's term carries its fields' declared refinements already (the construction's translation states them), so the field type's facts add nothing there
                               else None),
                )
            elif self._binder_rows(sub_pat, "nat_bind"):
                if not self._narrowing_binder(
                        decl, sub_pat, "nat_bind", narrowing.component_narrows(  # pragma: no mutate — equivalent: the table lists a sub-pattern `nat_bind` row by the same `component_narrows` rule, so such a binder narrows and these are not read, and a composite binder's walk row is recorded `tier3` by `_discharge_walked_rows` first
                            field_sources, i, self._narrows_into_nat,
                            leaf_is_nat)):
                    continue  # pragma: no mutate — equivalent: not reached: the table lists a sub-pattern binder's head `nat_bind` row by the same `component_narrows` rule, so `_narrowing_binder` returns True here
                self._check_nat_binding_obligation_term(
                    decl, field_term, smt, assumptions,
                    site="ADT sub-pattern bind", node=diag_node,
                )

    def _obligate_subpattern_narrowings(
        self,
        decl: ast.FnDecl,
        scrutinee: ast.Expr,
        scrutinee_z3: object,
        pattern: ast.ConstructorPattern,
        smt: SmtContext,
        slot_env: SlotEnv,
        assumptions: list[object],
    ) -> None:
        """#747: obligate each @Nat sub-pattern binding that narrows a
        non-@Nat ADT field — ``match opt { Some(@Nat.0) -> }`` on
        ``Option<Int>``.

        Obligates only.  The facts each bound field carries from its DECLARED
        type are :py:meth:`_subpattern_source_facts`, read by every consumer
        through :py:meth:`_enter_match_arm`; this used to return them as well,
        so the derivation ran here for one walk and there for the others, and
        the readers drifted (#1403).  A genuine narrowing stays *obligated*
        below and is never among those facts, because they are made of the
        field's SOURCE type.

        The field's Z3 term is an uninterpreted accessor, so only a
        *genuine* narrowing (the source field is not already @Nat) is
        obligated; an already-@Nat field would fail the proof spuriously
        (its accessor carries no ``>= 0`` fact).

        Nested ``ConstructorPattern`` sub-patterns (``Some(Some(@PosInt))`` on
        ``Option<Option<Int>>``) ARE recursed via
        :py:meth:`_obligate_subpattern_term`, so an inner narrowing is
        statically obligated (CR PR-review — previously an unguarded false
        Tier-1).  The inner bind's RUNTIME guard remains a #758-class deferral
        (codegen's ``_extract_constructor_fields`` binds only direct
        sub-patterns), so a verified program is sound (a bad nested narrowing is
        an ``E505``) while an unverified compile is unchecked at the nested site.
        """
        field_types = self._instantiated_field_types(
            pattern.name, self._resolved_type_of(scrutinee))
        if field_types is None:
            return

        # #1503: whether a bind narrows is decided by the component
        # sources, not by `field_types` alone.  The scrutinee's
        # type comes from the checker, which builds a constructor
        # application's type bottom-up, so a type-parameter field's "source
        # type" was the argument's own type, and the narrowing `Some(@Nat)`
        # makes of it went unrecorded while the guard beside it trapped.
        # The sources read the value where it flows: a type-parameter
        # field's component IS the argument; a declared field's is its
        # declared type; an opaque scrutinee's is its declaration's.
        # Codegen's sub-pattern guard asks the same.
        def ctor_matches(name: str) -> bool:
            return name == pattern.name

        field_is_generic = self._field_is_generic

        def leaf_is_nat(
            leaf: narrowing.ComponentSource, index: int,
        ) -> bool | None:
            return self._declared_component_is_nat(leaf, index, pattern.name)

        # A literal-constructor scrutinee (`match Some(@Int.0) { ... }`)
        # binds the constructor's own arguments — translatable AST nodes,
        # obligated directly.  An opaque scrutinee binds uninterpreted
        # field accessors, obligated as Z3 terms.
        lit_args: tuple[ast.Expr, ...] | None = None
        if (isinstance(scrutinee, ast.ConstructorCall)
                and scrutinee.name == pattern.name):
            lit_args = scrutinee.args
        sort = None
        idx = None
        if lit_args is None and scrutinee_z3 is not None:
            try:
                sort = scrutinee_z3.sort()  # type: ignore[attr-defined]
                idx = smt._find_ctor_index(sort, pattern.name)
            except Exception:  # pragma: no cover — non-datatype scrutinee  # noqa: BLE001
                sort = idx = None
        for i, (sub_pat, field_ty) in enumerate(
                zip(pattern.sub_patterns, field_types)):
            sources = narrowing.component_sources(
                scrutinee, i, ctor_matches, field_is_generic)
            if isinstance(sub_pat, ast.ConstructorPattern):
                # Nested constructor pattern (`Some(Some(@PosInt))` on
                # `Option<Option<Int>>`): recurse so the inner narrowing is
                # OBLIGATED — else it is an unguarded false Tier-1 (CR PR-
                # review).  Opaque path only: a nested field is always an
                # accessor term.  (A *literal* nested scrutinee — `match
                # Some(Some(-5)) {}` — leaves sort/idx unset, so it takes the
                # static fallback below too; its guarded=True holds because
                # codegen's recursive `_extract_constructor_fields` applies
                # `_emit_nat_bind_guard` to the nested `@Nat` bind.)
                if sort is not None and idx is not None:
                    self._obligate_subpattern_term(
                        decl, scrutinee, field_ty,
                        sort.accessor(idx, i)(scrutinee_z3), sub_pat, smt,
                        assumptions, sources, (pattern.name, i))
                else:
                    # PR #1202 silent-failure review: an UNPROJECTABLE
                    # scrutinee (no sort/index — under the #779 fresh-scope
                    # descent this is EVERY match in a closure or handler
                    # clause) previously fell through silently, so a nested
                    # narrowing vanished from the stream while codegen's
                    # per-bind guard still trapped it at run time (verified
                    # in both direct and closure positions — the trap
                    # exists, so the guarded Tier-3 records below are
                    # truthful).  Mirror the direct BindingPattern legs'
                    # honest fallbacks, statically: field types come from
                    # the registry instantiation, no Z3 terms needed.
                    self._record_nested_subpattern_fallbacks(
                        decl, scrutinee, sub_pat, field_ty,
                        sources, (pattern.name, i))
                continue
            if not isinstance(sub_pat, ast.BindingPattern):
                continue
            target = self._written_type(sub_pat.type_expr)
            # Refined-first (#746, R9): a refined sub-pattern (incl. a
            # refinement over @Nat) discharges its full predicate against the
            # projected field, rather than only `>= 0` via the nat path.
            if (refined := self._binder_target(sub_pat, target)) is not None:
                target = refined
                if not self._narrowing_binder(
                        decl, sub_pat, "refine_bind",
                        self._refined_field_narrows(target, field_ty) and (
                            lit_args is None or (i < len(lit_args)
                            and self._narrows_into_refined(lit_args[i], target)))):
                    continue
                if lit_args is not None:
                    if i < len(lit_args):
                        self._check_refined_binding_obligation(
                            decl, lit_args[i], target, smt, slot_env,
                            assumptions, site="ADT sub-pattern bind",
                        )
                elif sort is not None and idx is not None:
                    field_term = sort.accessor(idx, i)(scrutinee_z3)
                    # The field's type is a fact the value carries only
                    # where every source of it is opaque (PR #1537 review):
                    # a component built here holds its argument's value,
                    # which the context's component type does not establish.
                    self._check_refined_binding_obligation_term(
                        decl, field_term, target, smt, assumptions,
                        site="ADT sub-pattern bind", node=scrutinee,
                        source_ty=(field_ty
                                   if narrowing.all_sources_opaque(sources)
                                   else None),
                    )
                else:
                    # Opaque, unprojectable scrutinee: an internal narrowing with
                    # no codegen guard, so this is an unguarded E506 Tier-3
                    # (excluded from totals), not a silent pass (R7).
                    self._record_refined_bind_tier3(
                        decl, scrutinee, "ADT sub-pattern bind",
                        reason=_OPAQUE_SCRUTINEE_REASON)
                continue
            if self._binder_rows(sub_pat, "nat_bind"):
                if not self._narrowing_binder(
                        decl, sub_pat, "nat_bind",
                        narrowing.component_narrows(
                            sources, i, self._narrows_into_nat, leaf_is_nat)
                        and (lit_args is None or (i < len(lit_args)
                             and self._narrows_into_nat(lit_args[i])))):
                    continue
                if lit_args is not None:
                    if i < len(lit_args):
                        self._check_nat_binding_obligation(
                            decl, lit_args[i], smt, slot_env, assumptions,
                            site="ADT sub-pattern bind",
                        )
                elif sort is not None and idx is not None:
                    field_term = sort.accessor(idx, i)(scrutinee_z3)
                    self._check_nat_binding_obligation_term(
                        decl, field_term, smt, assumptions,
                        site="ADT sub-pattern bind", node=scrutinee,
                    )
                else:
                    # An opaque scrutinee the SMT layer cannot translate (e.g. a
                    # function call returning the ADT): the narrowing is real
                    # but unprojectable here, yet codegen still guards the @Nat
                    # sub-pattern bind at run time — so record a guarded Tier-3
                    # obligation rather than dropping it silently (the summary
                    # derives its count from it, #967).
                    self._record_nat_bind_tier3(
                        decl, scrutinee, "ADT sub-pattern bind", "tier3")

    def _record_nested_subpattern_fallbacks(
        self,
        decl: ast.FnDecl,
        scrutinee: ast.Expr,
        pattern: ast.ConstructorPattern,
        parent_field_ty: Type | None,
        sources: tuple[narrowing.ComponentSource, ...],
        step: tuple[str, int],
    ) -> None:
        """Record honest Tier-3 fallbacks for every narrowing bind inside a
        nested constructor sub-pattern whose scrutinee the SMT layer cannot
        project (PR #1202 silent-failure review).

        The Z3-term recursion (:py:meth:`_obligate_subpattern_term`) needs
        an accessor term; when the scrutinee is unprojectable this walks
        the same ``(sub_pattern, field_type)`` pairs *statically* — field
        types come from :py:meth:`_instantiated_field_types` against the
        parent field's declared instantiation — and mirrors the direct
        BindingPattern legs' fallback semantics exactly: a genuine `@Nat`
        narrowing records ``tier3`` guarded (codegen's per-bind guard traps
        it — verified by run probes in both direct and closure positions),
        and a refined narrowing records the unguarded E506 disclosure.
        Recursion descends further nested constructor patterns; termination
        follows the finite pattern AST.  The narrowing leg reads the
        component sources, as :py:meth:`_obligate_subpattern_term` does
        (#1503)."""
        field_types = self._instantiated_field_types(
            pattern.name, parent_field_ty)
        if field_types is None:
            return

        def ctor_matches(name: str) -> bool:
            return name == pattern.name

        def leaf_is_nat(
            leaf: narrowing.ComponentSource, index: int,
        ) -> bool | None:
            return self._declared_component_is_nat(leaf, index, pattern.name)

        for i, (sub_pat, field_ty) in enumerate(
                zip(pattern.sub_patterns, field_types)):
            field_sources = narrowing.subcomponent_sources(
                sources, step, i, ctor_matches, self._field_is_generic)
            if isinstance(sub_pat, ast.ConstructorPattern):
                self._record_nested_subpattern_fallbacks(
                    decl, scrutinee, sub_pat, field_ty,
                    field_sources, (pattern.name, i))
                continue
            if not isinstance(sub_pat, ast.BindingPattern):
                continue
            target = self._written_type(sub_pat.type_expr)  # pragma: no mutate — equivalent: a binder row's target is its written type, which `_binder_target` returns without it
            if (refined := self._binder_target(sub_pat, target)) is not None:  # pragma: no mutate — equivalent: as above, the row's target is the written refinement
                if not self._narrowing_binder(
                        decl, sub_pat, "refine_bind",
                        self._refined_field_narrows(refined, field_ty)):
                    continue
                self._record_refined_bind_tier3(
                    decl, scrutinee, "ADT sub-pattern bind",
                    reason=_OPAQUE_SCRUTINEE_REASON)
            elif self._binder_rows(sub_pat, "nat_bind"):
                if not self._narrowing_binder(
                        decl, sub_pat, "nat_bind", narrowing.component_narrows(  # pragma: no mutate — equivalent: as in `_obligate_subpattern_term`, and the unprojected fallback records the row `tier3` on either branch
                            field_sources, i, self._narrows_into_nat,
                            leaf_is_nat)):
                    continue  # pragma: no mutate — equivalent: not reached: the table lists a sub-pattern binder's head `nat_bind` row by the same `component_narrows` rule, so `_narrowing_binder` returns True here
                self._record_nat_bind_tier3(
                    decl, scrutinee,
                    _SUBPATTERN_BIND_SITE,  # pragma: no mutate — equivalent: `_record_nat_bind_tier3` reads no `site`
                    "tier3")

    def _obligate_destructure_narrowings(
        self,
        decl: ast.FnDecl,
        stmt: ast.LetDestruct,
        smt: SmtContext,
        slot_env: SlotEnv,
        assumptions: list[object],
    ) -> None:
        """#747: obligate each @Nat binding of a *non-literal* tuple
        destructure — ``let Tuple<@Nat, @Nat> = f()`` where ``f`` returns
        ``Tuple<Int, Int>``.

        A component genuinely narrows only when its source can be negative
        — decided by the shared component classifier (#1503): the
        constructor argument where the source builds the component, the
        declared component type where the source is opaque.  An already-@Nat
        source is left alone, since the projected accessor term carries no
        ``>= 0`` fact and the proof would fail spuriously.  For each narrowing component the source is projected
        out of the translated RHS (a Z3 tuple datatype, since #747's SMT
        tuple support) and obligated ``>= 0``.

        When the SMT layer cannot project the source into components — e.g.
        a tuple whose components are effect-op results, which it cannot
        translate — the narrowing is real but unverifiable *statically* here,
        so it is surfaced as one guarded Tier-3 obligation per @Nat component
        (``tier3_runtime``) rather than dropped silently.  The destructure is
        a codegen-guarded site (recorded ``guarded=True``): codegen guards
        every @Nat destructure component at run time (``data.py``), so a
        negative value traps regardless.  A source whose tuple type the
        checker never recorded leaves the bindings unchecked.
        """
        rhs_ty = self._resolved_type_of(stmt.value)
        if isinstance(rhs_ty, RefinedType):
            rhs_ty = rhs_ty.base  # `{ @Tuple<...> | P }` → the tuple (CR)
        if not isinstance(rhs_ty, AdtType):
            return  # source tuple type unknown — leave bindings unchecked
        # Binding i is the constructor's FIELD i, whose type is the field's
        # declared type instantiated against the source's type arguments —
        # not type argument i, which it is only for a `Tuple` (PR #1537
        # review: `MkBox(Int, T)` bound from a `Box<Nat>` read field 0 as
        # the `Nat`).
        ctor_name = self._destructure_ctor_name(stmt, rhs_ty)
        field_types = (
            self._instantiated_field_types(ctor_name, rhs_ty)
            if ctor_name is not None else None
        ) or ()
        # #1503: a component's narrowing is read from its sources, not from
        # `field_types`.  `component_sources` reads the value the way it
        # flows, down to the constructor arguments; only an opaque source (a
        # slot, a call) is answered from its declared type.  Codegen's
        # destructure guard asks the same question the same way.
        tuple_shape = stmt.constructor == "Tuple"

        def ctor_matches(name: str) -> bool:
            return (name == "Tuple") == tuple_shape

        def leaf_is_nat(
            leaf: narrowing.ComponentSource, index: int,
        ) -> bool | None:
            return self._declared_component_is_nat(leaf, index, ctor_name)

        # Refined-first (#746, R9): a refined component (incl. a refinement
        # over @Nat) discharges its predicate against the projected source;
        # the rest fall to the @Nat `>= 0` path.  The two lists stay disjoint.
        refined_narrowing: list[tuple[int, Type]] = []
        nat_narrowing: list[int] = []
        # The components whose every source is opaque: only there is the
        # checker's field type a DECLARATION's, and so a fact the value
        # carries (PR #1537 review).  A component built here holds its
        # argument's value, which the field type the context gives it does
        # not establish: seeding a `Nat` field's `>= 0` over a projected
        # component built from `0 - 5` would PROVE a `@PosInt` bind the
        # refinement guard then refuses.
        declared_source: set[int] = set()
        for i, te in enumerate(stmt.type_bindings):
            target = self._written_type(te)
            sources = narrowing.component_sources(stmt.value, i, ctor_matches)
            if narrowing.all_sources_opaque(sources):
                declared_source.add(i)
            if (i < len(field_types) and (refined := self._binder_target(  # pragma: no mutate — equivalent: the checker refuses a destructure whose bindings outnumber its constructor's fields (E314) or whose source has no single constructor (E311), so `i` is below `len(field_types)` here
                    te, target)) is not None):
                if self._narrowing_binder(
                        decl, te, "refine_bind",
                        self._refined_field_narrows(refined, field_types[i])):
                    refined_narrowing.append((i, refined))
            elif self._binder_rows(te, "nat_bind"):
                if self._narrowing_binder(
                        decl, te, "nat_bind", narrowing.component_narrows(  # pragma: no mutate — equivalent: the table lists a destructure binder's `nat_bind` row by the same `component_narrows` rule, so the binder narrows and these are not read
                            sources, i, self._narrows_into_nat, leaf_is_nat)):
                    nat_narrowing.append(i)
        if not refined_narrowing and not nat_narrowing:
            return
        rhs_z3 = smt.translate_expr(stmt.value, slot_env)
        sort = None
        idx = None
        if rhs_z3 is not None:
            try:
                sort = rhs_z3.sort()
                idx = smt._find_ctor_index(sort, stmt.constructor)
            except Exception:  # pragma: no cover — non-datatype RHS  # noqa: BLE001
                sort = idx = None
        # A binding past the constructor's arity has no accessor to project
        # (#1503: the legs above are no longer filtered against the source's
        # type arguments, whose count is the ADT's type parameters rather
        # than its fields), so such a destructure takes the unprojectable
        # path whole, rather than half-projecting.
        if (sort is not None and idx is not None
                and max(nat_narrowing + [i for i, _ in refined_narrowing])
                >= sort.constructor(idx).arity()):
            sort = idx = None
        if sort is None or idx is None:
            # The SMT layer can't project this source (e.g. a tuple whose
            # components are effect-op results — an if-expression over tuple
            # literals is projectable since #764).  Codegen still guards the
            # @Nat destructure
            # component at run time, so those are guarded Tier-3 (one per
            # component, matching the projectable path).  Refinements have no
            # codegen runtime guard yet, so a refined component is an E506
            # Tier-3 excluded from totals — never a silent pass (R7).
            for _ in nat_narrowing:
                self._record_nat_bind_tier3(
                    decl, stmt.value, "tuple destructure", "tier3")
            for _, refined_target in refined_narrowing:
                self._record_refined_bind_tier3(
                    decl, stmt.value, "tuple destructure",
                    reason=(
                        "the destructured value cannot be projected into its "
                        "components (an effect-op result, or another term the "
                        "SMT layer models opaquely), so the component the "
                        "predicate is about was never formed"
                    ))
            return
        # Every `i` here is within the constructor's arity (checked above),
        # so each accessor is safe — mirroring the sub-pattern projection.
        for i in nat_narrowing:
            comp_term = sort.accessor(idx, i)(rhs_z3)
            self._check_nat_binding_obligation_term(
                decl, comp_term, smt, assumptions,
                site="tuple destructure", node=stmt.value,
            )
        for i, target in refined_narrowing:
            comp_term = sort.accessor(idx, i)(rhs_z3)
            self._check_refined_binding_obligation_term(
                decl, comp_term, target, smt, assumptions,
                site="tuple destructure", node=stmt.value,
                source_ty=field_types[i] if i in declared_source else None,
            )

    def _declared_component_is_nat(
        self,
        leaf: narrowing.ComponentSource,
        index: int,
        ctor_name: str | None,
    ) -> bool | None:
        """The leaf oracle of the component readers (#1503): component
        *index* of an opaque composite (a slot, a call) is a `@Nat` iff its
        DECLARED type says so, *ctor_name*'s field *index* at the checker's
        type of the leaf followed down its ``path``
        (:func:`vera.narrowing.declared_component_is_nat`, the rule code
        generation's binder guards read too, #1525).  ``None`` where the
        declaration does not say: no constructor, no such field."""
        if ctor_name is None:
            return None
        return narrowing.declared_component_is_nat(
            leaf, index, ctor_name, self._resolved_type_of,
            self._instantiated_field_types, self._is_nat_type)

    def _field_is_generic(self, ctor_name: str, index: int) -> bool:
        """Whether *ctor_name*'s field *index* takes its type from the
        argument (:func:`vera.narrowing.component_sources`): the typed
        program's answer (``TypedProgram.field_is_generic``), the one code
        generation's binder guards read (#1525)."""
        return self._typed.field_is_generic(ctor_name, index)

    def _destructure_ctor_name(
        self, stmt: ast.LetDestruct, source_ty: Type | None,
    ) -> str | None:
        """The constructor whose fields *stmt* binds, in order.

        A destructure names its shape by the constructor (`let MkBox<…>`)
        or by the type (`let Wrap<…>`, `let Tuple<…>`), and the checker
        resolves neither, so the SOURCE's type decides: the named
        constructor when it is one of that type's, else the type's single
        constructor.  Only a source with no known type has its name looked
        up on its own.  A type's name can also be ANOTHER type's
        constructor — `let Box<…>` over a `Box<Nat>` beside
        `data Other { Box(Nat, Nat) }` — and read as that constructor it
        described fields the source does not have.  A type's constructors
        are read where :py:meth:`_adt_constructor_names` reads them, the
        module table included: an imported `Wrap` is in neither local
        registry, and looked up in those alone `let Wrap<@PosInt> =
        W(0 - 5)` would record no obligation while its guard still traps.
        ``None`` when nothing resolves: the bindings are then left
        unclassified, as they were when the type had no argument to read.
        """
        if stmt.constructor == "Tuple":
            return "Tuple"
        base = source_ty.base if isinstance(source_ty, RefinedType) else source_ty
        if isinstance(base, AdtType):
            names = self._adt_constructor_names(base)
            if names:
                if stmt.constructor in names:
                    return stmt.constructor
                if len(names) == 1:
                    return names[0]
                return None
        if self._lookup_constructor_info(stmt.constructor) is not None:
            return stmt.constructor
        names = self._adt_constructor_names(AdtType(stmt.constructor, ()))
        if len(names) == 1 and names[0] != "Tuple":
            return names[0]
        return None

    def _record_nat_bind_tier3(
        self,
        decl: ast.FnDecl,
        value_node: ast.Expr,
        site: str,
        status: ObligationStatus,
        *,
        reason: str | None = None,
        components: bool = False,
    ) -> None:
        """Record a Tier-3 nat_bind outcome (untranslatable value or solver
        timeout), *status* ``tier3`` or ``timeout``.  *components*: the
        record leaves the rows below the head undecided too
        (:meth:`_record_obligation`).

        Whether a runtime check guards the site is its row's, in the
        obligation table (#1695): :meth:`_settle_rows` keeps the record where
        the row has a check (``tier3_runtime``) and discloses it, E504,
        excluded from the totals, where it has none (a user effect
        operation's argument, a generic-instantiated constructor field).

        *reason*, optional, is WHY the obligation was not discharged (the
        value did not translate, or the solver returned no verdict); it is
        kept for that disclosure's rationale (#1251), beside the row's
        reason for having no check.
        """
        # Whether a check guards the site is its row's (#1695): the record
        # is `tier3` (or `timeout`), and `_settle_rows` discloses it where
        # the row has none.
        self._record_obligation(decl.name, "nat_bind", value_node, status,
                                components=components)
        if reason:
            self._note_static_reason(self.obligations[-1], reason)


    def _discharging_clause(
        self,
        smt: SmtContext,
        obligation: object,
        assumptions: list[object],
        counterexample: Counterexample | None,
        *,
        site_env: SlotEnv | None = None,
        exprs: tuple[ast.Expr, ...] = (),
    ) -> str | None:
        """A precondition, as written, that discharges *obligation*, for an
        E502 / E503 fix computed from the site (#1763), and for E526, E505
        and E501's (#1858); ``None`` where no candidate does.

        The candidates are each of *exprs*, a predicate over the site's own
        operands, where it reads at the function's entry as the term it is
        at the site (its slots are the parameters, unshadowed), and then a
        clause on one parameter the counterexample names: a ``Bool`` at
        its other value, an ``Int`` it shows negative at ``>= 0``.  A
        candidate is offered only when the solver, within the run's
        per-query budget, proves the obligation with it assumed, so the
        clause the fix writes is one that clears the diagnostic."""
        from vera.formatter import format_expr_canonical as _canonical
        entry = smt.entry_scope
        if entry is None:
            return None
        entry_env, params = entry
        candidates: list[tuple[ast.Expr, object]] = []
        for pred in exprs:
            if site_env is None or not _entry_expressible(pred):
                continue
            at_entry = smt.translate_expr(pred, entry_env)
            at_site = smt.translate_expr(pred, site_env)
            if (at_entry is None or at_site is None
                    or not z3.is_expr(at_entry) or not z3.is_expr(at_site)
                    or not at_entry.eq(at_site)):
                continue
            if not self._no_new_trap(smt, pred, entry_env, assumptions):
                continue
            candidates.append((self._as_written(pred), at_entry))
        # A numeric parameter's clause before a Bool's, whatever the order
        # of the parameters: a Bool's can discharge the obligation by making
        # the branch that narrows dead (`if @Bool.0 then { @Int.0 } ...`).
        flags: list[tuple[ast.Expr, object]] = []
        for name, var in params:
            ref = _param_slot_ref(name)
            # The model's value, never the text a diagnostic prints: a
            # change to how a value is written moves no fix (#1871).
            value = (None if counterexample is None  # pragma: no mutate — unreached as None: each caller passes a violated result's counterexample, which check_valid always sets
                     else counterexample.value(name))
            # A missing value and a non-term need no test: z3's `is_false`,
            # `is_true`, `is_int_value`, `is_bool` and `is_int` are each
            # False of `None` and of anything not a term.
            if ref is None:
                continue
            if z3.is_bool(var):
                if z3.is_false(value):
                    flags.append((ref, var))
                elif z3.is_true(value):
                    flags.append((
                        ast.UnaryExpr(ast.UnaryOp.NOT, ref),  # pragma: no mutate — equivalent as None: the node is read only by the canonical formatter, which writes every unary but a negation as `!`, and by `_mentions_a_slot`; the term is `z3.Not(var)` whatever the node's operator
                        z3.Not(var)))
            elif (z3.is_int(var)
                    and z3.is_int_value(value)  # pragma: no mutate — equivalent: a model value read with model completion is a numeral; the test keeps `as_long` from raising if one ever is not
                    and cast(z3.IntNumRef, value).as_long() < 0  # pragma: no mutate — equivalent as <= 0 or < 1: the counterexample is a model of the assumptions where the obligation fails, so at a value of 0 it satisfies `>= 0` too, and the solver never proves the obligation under that candidate
            ):
                candidates.append(
                    (ast.BinaryExpr(ast.BinOp.GE, ref, ast.IntLit(0)),
                     cast(z3.ArithRef, var) >= 0))
        candidates.extend(flags)
        for pred, term in candidates:
            # Written by the canonical formatter, which parenthesises an
            # operand as the parser groups it, so the clause written is the
            # one the solver was asked about (`a - (b - c)` stays grouped).
            text = _canonical(pred)
            if "<expr>" in text or not _mentions_a_slot(pred):
                continue
            # A clause the premises already refute discharges anything
            # (`requires(0 - 1 >= 0)`) and admits no call: not offered.
            if smt.check_valid(
                    z3.Not(cast(z3.BoolRef, term)),
                    list(assumptions)).status != "violated":
                continue
            verdict = smt.check_valid(obligation, [*assumptions, term])
            if verdict.status == "verified":
                return text
        return None

    def _no_new_trap(
        self, smt: SmtContext, pred: ast.Expr, entry_env: SlotEnv,
        assumptions: list[object],
    ) -> bool:
        """Whether every operation in *pred* that can trap, read at the
        entry, traps only where the site's path holds, so a `requires`
        holding it traps on no input the program does not already trap on
        (#1858, PR 1859 review), whatever function the clause was copied
        from (an E501 clause is the callee's precondition).  The operations
        :func:`_entry_expressible` admits that can trap are the integer
        arithmetic, which can leave the `@Int` range (`10 / (@Int.0 + 1)`
        under `if @Int.0 < <max>` evaluates `@Int.0 + 1` only below the
        largest `@Int`), and a subtraction that may be a `@Nat` one, which
        traps below zero (`@Nat.1 - @Nat.0` under `if @Nat.1 >= @Nat.0`).
        A subtraction is held to `left >= right` unless an operand is
        plainly `@Int` (:func:`_plainly_int`): the clause's types are the
        site's or the callee's, not this function's, so one whose type is
        not plain is taken to be the one that can trap.  Asked under the
        entry's premises alone, the site's path conditions set aside for
        the query."""
        terms: list[z3.ArithRef] = []
        safe: list[object] = []
        for node in _subexpressions(pred):
            if not ((isinstance(node, ast.BinaryExpr) and node.op in (
                    ast.BinOp.ADD, ast.BinOp.SUB, ast.BinOp.MUL,
                    ast.BinOp.DIV, ast.BinOp.MOD))
                    or (isinstance(node, ast.UnaryExpr)
                        and node.op == ast.UnaryOp.NEG)):
                continue
            term = smt.translate_expr(node, entry_env)
            if term is None or not z3.is_expr(term):
                return False
            if z3.is_int(term):
                terms.append(cast(z3.ArithRef, term))
            if (isinstance(node, ast.BinaryExpr)
                    and node.op == ast.BinOp.SUB
                    and not (_plainly_int(node.left)
                             or _plainly_int(node.right))):
                left = smt.translate_expr(node.left, entry_env)
                right = smt.translate_expr(node.right, entry_env)
                if (left is None or right is None or not z3.is_expr(left)
                        or not z3.is_expr(right)):
                    return False
                safe.append(cast(z3.ArithRef, left)
                            >= cast(z3.ArithRef, right))
        if not terms and not safe:
            return True
        in_range = z3.And(*(z3.And(t >= -(2 ** 63), t <= 2 ** 63 - 1)
                            for t in terms), *safe)
        path = list(smt._path_conditions)
        on_path = z3.And(*path) if path else z3.BoolVal(True)
        smt._path_conditions.clear()
        try:
            verdict = smt.check_valid(
                z3.Or(on_path, in_range), list(assumptions), in_range=True)
        finally:
            smt._path_conditions.extend(path)
        return verdict.status == "verified"

    def _membership_at(
        self, smt: SmtContext, refined_ty: Type, value: ast.Expr,
    ) -> ast.Expr | None:
        """*refined_ty*'s membership predicate with *value* in place of each
        level's binder, as :meth:`_translate_refined_predicate` binds it,
        for an E505 fix computed from the site (#1858); ``None`` where a
        level reads anything but its own binder.

        A refinement's predicate is written over its binder (`@Int.0 > 0`),
        so a clause that copies it constrains whatever `@Int.0` names at
        the entry, not the value narrowed."""
        parts = self._refined_chain(refined_ty)
        if parts is None:
            return None
        base, predicates = parts
        value = _block_value(value)
        conjuncts: list[ast.Expr] = []
        if base == NAT:
            conjuncts.append(ast.BinaryExpr(ast.BinOp.GE, value, ast.IntLit(0)))
        for predicate in predicates:
            binder = next((node for node in fold.walk(predicate)
                           if isinstance(node, ast.SlotRef)), None)
            if binder is None:
                conjuncts.append(predicate)
                continue
            at_value = substitute_parameters(
                predicate,
                (ast.NamedType(binder.type_name, binder.type_args),),
                (value,), smt._alias_env, None)
            if at_value is None:
                return None
            conjuncts.append(at_value)
        if not conjuncts:
            return None
        clause = conjuncts[0]
        for conjunct in conjuncts[1:]:
            clause = ast.BinaryExpr(ast.BinOp.AND, clause, conjunct)
        return clause

    def _refined_clause(
        self, smt: SmtContext, refined_ty: Type, value: ast.Expr | None,
        goal: object, assumptions: list[object],
        counterexample: Counterexample | None, site_env: SlotEnv | None,
    ) -> str | None:
        """E505's clause (#1858): the membership predicate at the narrowed
        *value*, where it reads at entry as at the site, or a counterexample
        parameter's, each offered only where the solver confirms it
        discharges *goal* (:meth:`_discharging_clause`)."""
        at_value = (self._membership_at(smt, refined_ty, value)
                    if value is not None else None)
        return self._discharging_clause(
            smt, goal, assumptions, counterexample, site_env=site_env,
            exprs=(at_value,) if at_value is not None else (),  # pragma: no mutate — equivalent as `or True`: a `None` candidate is skipped, as `_entry_expressible(None)` is False
        )

    def _inputs_renamed(
        self, decl: ast.FnDecl, node: ast.Node,
        counterexample: Counterexample | None,
    ) -> bool:
        """Whether a counterexample at *node* lists an input under a name
        *decl*'s body binds again (#1871): the diagnostic's line is in the
        body, and a binder there (a `let`, a `match` binder, a closure
        parameter) declares a slot of a listed input's type, so the name may
        read as another value at that line.  A contract clause is in the
        signature's scope, and never is.

        A clause stands before the body and a `where` function is a
        declaration of its own, so a site of *decl*'s at or after the body's
        start is in the body; spans nest, so it ends there too.  With nothing
        listed, nothing is renamed: ``listed`` is empty."""
        if counterexample is None:
            return False  # pragma: no mutate — equivalent as True: every caller hands the answer to counterexample_text as `renamed`, which writes nothing for no counterexample
        source, env = self._written_source(
            decl, self._fn_naming_scope(self._current_alias_env, decl),  # pragma: no mutate — equivalent as None: the scope is read only for a declaration the program does not write, a refinement predicate's, which has no `forall` variables, so it is the module's env, the default
        )
        body = None if source.body is None else source.body.span  # pragma: no mutate — equivalent: a clone's body carries its template's spans, so `decl.body` stands where `source.body` does
        site = _site_span(self._evaluation_site(node))
        if body is None or site is None or (
                (site.line, site.column)
                < (body.line, body.column)  # pragma: no mutate — equivalent as <=: the body's span starts at its opening brace, where no diagnostic stands
        ):
            return False
        listed = {name[1:].rpartition(".")[0] for name, _ in counterexample.shown}
        return any(
            p.type_expr is not None
            and self._type_expr_to_slot_name(p.type_expr, env) in listed
            for p in binders.binder_positions(source.body))

    def _report_underflow(
        self,
        decl: ast.FnDecl,
        expr: ast.BinaryExpr,
        counterexample: Counterexample | None,
        *,
        clause: str | None = None,
    ) -> None:
        """Emit an E502 diagnostic for an undischarged underflow obligation.

        *clause*, where :meth:`_discharging_clause` found one, is a
        precondition the solver confirmed discharges it (#1763)."""
        ce_text = counterexample_text(
            counterexample, renamed=self._inputs_renamed(
                decl, expr, counterexample))

        description = (
            f"@Nat subtraction in '{decl.name}' may underflow."
        )
        if ce_text:
            description += f"\n  {ce_text}"

        at = self._evaluated_at
        in_measure = at is not None and at.position in (
            "measure", "measure_call")
        self._error(
            expr,
            description,
            rationale=(
                "@Nat - @Nat carries a Tier-1 proof obligation that "
                "the left operand is at least as large as the right.  "
                "The SMT solver found inputs where this does not hold; "
                "a negative i64 would be produced and stored in a @Nat "
                "slot, violating the type's non-negativity invariant."
            ),
            fix=(
                # #1480: a measure has no branch to guard the subtraction in,
                # and its two remedies are different edits.
                f"Either state the precondition that bounds the "
                f"subtraction — `requires("
                f"{self._written_binary(ast.BinOp.LE, expr.right, expr.left)}"
                f")`; for the count-up loop "
                f"`decreases(@Nat.1 + 1 - @Nat.0)` that is "
                f"`requires(@Nat.0 <= @Nat.1 + 1)` — which the measure can "
                f"rely on because the compiled function checks every "
                f"`requires` before it evaluates it, and which each "
                f"recursive call must then establish for its own "
                f"arguments; or write the measure without a `@Nat` "
                f"subtraction, for example a parameter that counts down "
                f"to zero."
                if in_measure else
                (f"Add a precondition that rules out the bad inputs: "
                 f"`requires({clause})`.  " if clause is not None else
                 "Add a precondition that rules out the inputs the "
                 "counterexample shows.  ")
                + "Alternatively, guard the subtraction with an `if` "
                "whose condition holds its left operand at least its "
                "right — the path condition discharges the obligation "
                "in the then-branch."
            ),
            spec_ref=(
                'Chapter 4, Section 4.4 "Arithmetic Expressions" '
                'and Chapter 11, Section 11.2.1 "Nat as i64"'
            ),
            error_code="E502",
        )

    def _report_div_by_zero(
        self,
        decl: ast.FnDecl,
        expr: ast.BinaryExpr,
        counterexample: Counterexample | None,
        *,
        clause: str | None = None,
    ) -> None:
        """Emit an E526 diagnostic for an undischarged divide-by-zero obligation.

        *clause*, where :meth:`_discharging_clause` found one, is a
        precondition the solver confirmed discharges it, stated in the
        entry's terms (#1858): the divisor as written names, at the entry,
        whatever binding is nearest there, which for a `let`-bound divisor
        is a parameter.  The guard is written where it is applied, around
        the operation, so the divisor as written is the divisor there."""
        ce_text = counterexample_text(
            counterexample, renamed=self._inputs_renamed(
                decl, expr, counterexample))

        op_word = "modulo" if expr.op == ast.BinOp.MOD else "division"
        zero = ast.BinaryExpr(
            ast.BinOp.EQ, self._as_written(expr.right), ast.IntLit(0))
        description = (
            f"Integer {op_word} in '{decl.name}' may divide by zero."
        )
        if ce_text:
            description += f"\n  {ce_text}"

        self._error(
            expr,
            description,
            rationale=(
                "Integer division and modulo carry a Tier-1 proof "
                "obligation that the divisor is non-zero.  The SMT solver "
                "found inputs where the divisor can be 0; `i64.div_s` and "
                "`i64.rem_s` trap at runtime on a zero divisor."
            ),
            fix=(
                (f"Add a precondition ruling out a zero divisor: "
                 f"`requires({clause})`.  " if clause is not None else
                 "Add a precondition ruling out a zero divisor.  ")
                + f"Alternatively guard the operation with "
                f"`if {ast.format_expr(zero)} then {{ <default> }} else "
                f"{{ {self._written(expr)} }}` (the path "
                f"condition discharges the obligation in the else-branch), "
                f"or give the divisor a refinement type that excludes zero."
            ),
            spec_ref=(
                'Chapter 6, Section 6.4.3 "Primitive Operation Safety"'
            ),
            error_code="E526",
        )

    def _report_overflow(
        self,
        decl: ast.FnDecl,
        expr: ast.BinaryExpr | ast.FnCall | ast.UnaryExpr,
        counterexample: Counterexample | None,
    ) -> None:
        """Emit an E528 diagnostic for a provably-overflowing arithmetic op."""
        ce_text = counterexample_text(
            counterexample, renamed=self._inputs_renamed(
                decl, expr, counterexample))

        if isinstance(expr, ast.FnCall):
            op_word = "`abs`"
        elif isinstance(expr, ast.UnaryExpr):
            op_word = "negation"
        else:
            op_word = {
                ast.BinOp.ADD: "addition",
                ast.BinOp.SUB: "subtraction",
                ast.BinOp.MUL: "multiplication",
            }.get(expr.op, "operation")
        operands = self._written(expr)
        description = (
            f"Integer {op_word} in '{decl.name}' provably overflows."
        )
        if ce_text:
            description += f"\n  {ce_text}"

        self._error(
            expr,
            description,
            rationale=(
                "@Int / @Nat arithmetic carries a Tier-1 proof obligation that "
                "the result stays within the i64 range.  The SMT solver "
                "proved the result is always out of range; `+`/`-`/`*`, "
                "negation and `abs` trap at runtime on overflow (#798)."
            ),
            fix=(
                f"Constrain the operands so `{operands}` cannot overflow — add a "
                f"precondition bounding them, give an operand a refinement type "
                f"that bounds its range, or guard the operation with a path "
                f"condition the obligation can discharge."
            ),
            spec_ref=(
                'Chapter 6, Section 6.4.3 "Primitive Operation Safety"'
            ),
            error_code="E528",
        )

    def _report_float_to_int_domain(
        self,
        decl: ast.FnDecl,
        call: ast.Expr,
        conversion: str,
        is_nan: bool,
        is_inf: bool,
    ) -> None:
        """Emit an E529 diagnostic for a provably out-of-domain conversion —
        `float_to_int`, or the `floor` / `ceil` / `round` that end in the
        same instruction (#1480)."""
        reason = (
            "NaN" if is_nan else "infinite" if is_inf else "out of i64 range"
        )
        operand = self._written(call)
        spec = _FLOAT_CONVERSIONS[conversion]
        traps_on = (
            "NaN, +/-infinity, or a value whose truncation falls outside "
            "the i64 range"
        )
        guard = (
            f"Guard the conversion so the argument is finite and in "
            f"range — check `!float_is_nan(x)` and "
            f"`!float_is_infinite(x)` and bound its magnitude before "
            f"calling {conversion}, or handle the out-of-domain case "
            f"explicitly."
        )
        self._error(
            call,
            f"`{operand}` in '{decl.name}' provably traps: the argument is "
            f"{reason}.",
            rationale=(
                f"{conversion} ends in {spec.step}`i64.trunc_f64_s`, which "
                f"traps at runtime, as `float_conversion`, on {traps_on}.  "
                f"The argument is a constant the verifier determined always "
                f"reaches that trap (#807)."
            ),
            fix=guard,
            spec_ref=(
                'Chapter 6, Section 6.4.3 "Primitive Operation Safety"'
            ),
            error_code="E529",
        )

    def _report_assert_violation(
        self,
        decl: ast.FnDecl,
        expr: ast.AssertExpr,
        counterexample: Counterexample | None,
    ) -> None:
        """Emit E507 for a body assert the solver proved can never hold (#800)."""
        ce_text = counterexample_text(
            counterexample, renamed=self._inputs_renamed(
                decl, expr, counterexample))

        pred = self._written(expr.expr)
        description = (
            f"Assertion `assert({pred})` in '{decl.name}' is always false."
        )
        if ce_text:
            description += f"\n  {ce_text}"

        self._error(
            expr,
            description,
            rationale=(
                "A body `assert(P)` carries a Tier-1 proof obligation that `P` "
                "holds (spec §6.2.5).  The SMT solver proved `P` is false for "
                "every reachable state, so the assert always traps at "
                "runtime, as `assertion_failed`."
            ),
            fix=(
                "Correct or weaken the assertion, or establish the missing "
                "precondition / prior `assert` that makes `P` provable."
            ),
            spec_ref='Chapter 6, Section 6.2.5 "Assertions (`assert`)"',
            error_code="E507",
        )

    def _report_index_oob(
        self,
        decl: ast.FnDecl,
        expr: ast.IndexExpr,
        counterexample: Counterexample | None,
    ) -> None:
        """Emit an E527 diagnostic for a provably out-of-bounds array index.

        The fix names no `requires` (#1858).  E527 fires only where the
        premises prove the index out of bounds, so a clause added beside
        them that discharges the access contradicts them: no such clause
        passes :meth:`_discharging_clause`'s refutation test, and the one
        written from the site's operands named, for a `let`-bound index,
        a parameter.  The guard is written where it is applied, around the
        access, so its operands are the access's own."""
        ce_text = counterexample_text(
            counterexample, renamed=self._inputs_renamed(
                decl, expr, counterexample))

        # The bound as a node rendered whole (#1573).
        lower, upper = ast.index_bounds(
            self._as_written(expr.collection), self._as_written(expr.index))
        in_bounds = ast.BinaryExpr(op=ast.BinOp.AND, left=lower, right=upper)
        description = f"Array index in '{decl.name}' is out of bounds."
        if ce_text:
            description += f"\n  {ce_text}"

        self._error(
            expr,
            description,
            rationale=(
                "Array indexing `arr[i]` carries a Tier-1 proof obligation "
                "that `0 <= i < array_length(arr)`.  The solver proved the "
                "index lies outside that range (provably negative, or beyond "
                "a statically-known length); the access traps at runtime."
            ),
            fix=(
                f"Index within bounds, or constrain the index with a "
                f"precondition covering both bounds.  Alternatively guard "
                f"the access with `if {ast.format_expr(in_bounds)} then "
                f"{{ {self._written(expr)} }} else "
                f"{{ <default> }}` — the path condition discharges the "
                f"obligation in the then-branch."
            ),
            spec_ref=(
                'Chapter 6, Section 6.4.3 "Primitive Operation Safety"'
            ),
            error_code="E527",
        )

    def _report_nat_binding(
        self,
        decl: ast.FnDecl,
        node: ast.Expr,
        site: str,
        counterexample: Counterexample | None,
        *,
        clause: str | None = None,
    ) -> None:
        """Emit an E503 diagnostic for an undischarged @Nat narrowing.

        *clause*, where :meth:`_discharging_clause` found one, is a
        precondition the solver confirmed discharges it (#1763)."""
        ce_text = counterexample_text(
            counterexample, renamed=self._inputs_renamed(
                decl, node, counterexample))

        description = (
            f"@Int value narrowing into a @Nat {site} in '{decl.name}' "
            f"may be negative."
        )
        if ce_text:
            description += f"\n  {ce_text}"

        self._error(
            node,
            description,
            rationale=(
                "A @Nat slot carries a non-negativity invariant, but the "
                "type checker permits Int <: Nat narrowing and defers the "
                "`>= 0` proof to verification.  The SMT solver found "
                "inputs where the narrowed value is negative — a negative "
                "i64 would be stored in a @Nat slot, violating the type's "
                "invariant."
            ),
            fix=(
                (f"Add a precondition ruling out the bad inputs: "
                 f"`requires({clause})`.  " if clause is not None else
                 "Add a precondition ruling out the inputs the "
                 "counterexample shows.  ")
                + "Alternatively, guard the binding with an `if` whose "
                "condition holds the value non-negative — the path "
                "condition discharges the obligation in the then-branch."
            ),
            spec_ref=(
                'Chapter 2, Section 2.2.1 "`Int` and `Nat` compatibility" '
                'and Chapter 11, Section 11.2.1 "Nat as i64"'
            ),
            error_code="E503",
        )

    def _report_refined_binding(
        self,
        decl: ast.FnDecl,
        node: ast.Expr,
        refined_ty: Type,
        site: str,
        counterexample: Counterexample | None,
        *,
        concrete_value: str | None = None,
        clause: str | None = None,
        refuted: Refuted = "input",
    ) -> None:
        """Emit an E505 diagnostic for an undischarged refinement narrowing.

        *clause*, where :meth:`_discharging_clause` found one, is a
        precondition the solver confirmed discharges it, stated in the
        entry's terms (#1858).  The predicate as declared is written over
        its binder, so pasting it names whatever binding is nearest at the
        entry, not the value narrowed.

        Renders the refinement's actual predicate source (via
        :py:func:`ast.format_expr`) plus the counterexample, mirroring
        :py:meth:`_report_nat_binding` (#746).

        *refuted* is what refutes the predicate, as for
        :py:meth:`_report_call_violation` (#509).

        *concrete_value* is set when the narrowing was decided on a LITERAL
        (#1251(b)) rather than refuted by a solver search.  That is a different
        claim and gets different words: the value MAY violate the predicate
        only when the solver found some input where it does, whereas a literal
        simply does — and the standing fix, "add a precondition implying the
        predicate", cannot constrain a literal, so it would send the reader
        somewhere that does not help."""
        ce_text = counterexample_text(
            counterexample, renamed=self._inputs_renamed(
                decl, node, counterexample))

        # The WHOLE chain, because membership is the conjunction over every
        # level and that is what was refuted (R-1431 review of PR #1453).
        # Reading one level named the OUTER predicate for a refutation the
        # INNER one caused — `-5` into `{ @Pos | @Pos.0 < 10 }` reported
        # against `< 10`, which `-5` satisfies — sending the reader to fix a
        # predicate that holds.
        chain = self._refined_chain(refined_ty)
        if chain is not None:
            chain_base, chain_predicates = chain
            # The levels joined by `&&` as NODES, folded left as `a && b && c`
            # parses, and rendered whole: a level that is itself a
            # disjunction keeps the parentheses it needs, and no other
            # does (#1573).
            conjuncts: list[ast.Expr] = [
                self._as_written(predicate) for predicate in chain_predicates]
            # A refinement over @Nat carries an implicit `>= 0` base invariant
            # that IS part of the checked goal (`value >= 0 && P`).  Surface it
            # so the message — and the suggested `requires(...)` — reflect the
            # real obligation when the base invariant, not P, is what fails
            # (e.g. `{ @Nat | true }`: rendering only `true` / suggesting
            # `requires(true)` would be misleading; CR d338946).  Keyed off the
            # chain's PRIMITIVE base: the outermost base of a chain is another
            # refinement, never `NAT`, so this prefix went missing exactly
            # where the rendered predicate was already least complete.
            if chain_base == NAT:
                conjuncts.insert(0, ast.BinaryExpr(
                    op=ast.BinOp.GE,
                    left=ast.SlotRef(type_name="Nat", type_args=None, index=0),
                    right=ast.IntLit(value=0)))
            conjunction = conjuncts[0]
            for conjunct in conjuncts[1:]:
                conjunction = ast.BinaryExpr(
                    op=ast.BinOp.AND, left=conjunction, right=conjunct)
            pred_src = ast.format_expr(conjunction)
        else:
            pred_src = "the predicate"

        if concrete_value is not None:
            description = (
                f"Value narrowing into a refined {site} in '{decl.name}' "
                f"violates the refinement predicate `{pred_src}`: the value "
                f"is {concrete_value}."
                + ("" if refuted == "input"
                   else " " + _no_input_text(refuted, "value"))
            )
        elif refuted != "input":
            description = (
                f"Value narrowing into a refined {site} in '{decl.name}' "
                f"violates the refinement predicate `{pred_src}`. "
                + _no_input_text(refuted, "value")
            )
        else:
            description = (
                f"Value narrowing into a refined {site} in '{decl.name}' "
                f"may violate the refinement predicate `{pred_src}`."
            )
        if ce_text and refuted == "input":
            description += f"\n  {ce_text}"

        self._error(
            node,
            description,
            rationale=(
                "A refinement type `{ @Base | P }` carries the invariant "
                "that every inhabitant satisfies its predicate P, but the "
                "type checker permits the underlying base value to narrow "
                "into the refined slot and defers the proof to verification. "
                + (
                    "The narrowed value is a literal, so the predicate was "
                    "evaluated on it directly and is false."
                    if concrete_value is not None else
                    "The predicate is false of this value for every input. "
                    "Such a value is refused whether or not a run reaches it."
                    if refuted != "input" else
                    "The SMT solver found inputs where the narrowed value does "
                    "not satisfy the predicate."
                )
            ),
            fix=(
                _no_input_fix(
                    refuted, "value", "the value so that the predicate holds")
                if refuted != "input" else
                f"Narrow a value the predicate admits — {concrete_value} does "
                "not satisfy it — or widen the refinement so it does."
                if concrete_value is not None else
                (f"Add a precondition under which the narrowed value "
                 f"satisfies the predicate: `requires({clause})`.  "
                 if clause is not None else
                 "Add a precondition under which the narrowed value "
                 "satisfies the predicate.  ")
                + "Alternatively, guard the binding with an `if` whose "
                "condition is the predicate — the path condition "
                "discharges the obligation in the then-branch."
            ),
            spec_ref=(
                'Chapter 2, Section 2.6 "Refinement Types" and Chapter 6, '
                'Section 6.8 "Summary of Verification Tiers"'
            ),
            error_code="E505",
        )

    def _report_refined_runtime(
        self,
        decl: ast.FnDecl,
        node: ast.Expr,
        site: str,
        reason: str,
    ) -> None:
        """Emit an informational E506 warning for a refinement narrowing the
        SMT layer could not discharge but codegen runtime-guards (#746).

        *reason* is the caller's clause naming WHY it was not discharged, and
        it is spliced into the rationale verbatim (#1251).  This method does
        not decide the cause and must not describe one: it emitted a fixed
        "outside Z3's decidable fragment" for every caller, which was false
        for a decidable predicate over a base the verifier simply does not
        model.

        Codegen emits a runtime predicate guard at the function boundary (a
        refined parameter at entry, a refined return at exit; call arguments
        via the callee's entry guard), so the narrowing falls to that check —
        like any other Tier-3 contract Vera verifies at run time, not a silent
        gap."""
        self._warning(
            node,
            (
                f"Refinement predicate at a {site} in '{decl.name}' could not "
                "be verified statically; it will be checked at run time. To "
                "prove it statically, add a `requires(...)` implying the "
                "predicate or guard the binding with an `if`."
            ),
            rationale=(
                f"The refinement predicate was not discharged statically: "
                f"{reason}.  Codegen emits a runtime predicate guard "
                f"{binders.check_place(site)}, so the narrowing is checked "
                "at run time (Tier 3) rather than silently accepted."
            ),
            spec_ref=(
                'Chapter 2, Section 2.6 "Refinement Types" and Chapter 6, '
                'Section 6.8 "Summary of Verification Tiers"'
            ),
            error_code="E506",
            tier=3,
        )


    def _is_guarded_nat_subtraction(self, expr: ast.Expr) -> bool:
        """Whether *expr* is a `@Nat` subtraction the walk obligates
        `lhs >= rhs` for (#520): :func:`vera.narrowing.is_guarded_nat_subtraction`
        over this side's readings, the rule code generation's guard reads."""
        return narrowing.is_guarded_nat_subtraction(expr, self._is_nat_typed)

    def _is_nat_typed(self, expr: ast.Expr) -> bool:
        """Return True iff *expr* has static type ``@Nat``.

        Conservative: returns False for expressions whose type cannot
        be determined locally.  False is the safe default — it means
        "skip the obligation," matching the existing (pre-#520)
        behaviour, so this can never reject a program that previously
        verified.  Only programs with definitely-@Nat-typed unguarded
        subtractions become rejected.

        Recurses through arithmetic expressions, ``IfExpr``, ``Block``,
        ``MatchExpr``, and ``FnCall`` (looking up the callee's return
        type).  Returns False for ``UnaryExpr`` because unary negation
        always produces ``@Int``, never ``@Nat``.

        See #552 for the broader generalisation that fires on every
        binding site rather than just at subtraction.
        """
        # Prefer the checker's recorded semantic type (#747 side-table): it
        # resolves a generic call like `ident(@Nat.0)` to its *instantiated*
        # result (`Nat`), which the local heuristics below miss — they see the
        # callee's declared `TypeVar` return and fall to False.  Without this,
        # an already-@Nat generic-call source is misread as an @Int -> @Nat
        # narrowing, firing a spurious obligation (a false E504 at an unguarded
        # generic-instantiated field) (CR #756).
        resolved = self._resolved_type_of(expr)
        if resolved is not None:
            return self._is_nat_type(resolved)
        if isinstance(expr, ast.SlotRef):
            return expr.type_name == "Nat"
        if isinstance(expr, ast.IntLit):
            # A literal is an `Int` (spec §4.2).  Whether its value is
            # non-negative is the narrowing rule's question
            # (`vera.narrowing.is_static_nat_typed`), not its type's.
            return False
        if isinstance(expr, ast.BinaryExpr):
            if expr.op in (
                ast.BinOp.ADD, ast.BinOp.SUB, ast.BinOp.MUL,
                ast.BinOp.DIV, ast.BinOp.MOD,
            ):
                # The result of an arithmetic operator is the more general
                # operand type (Nat <: Int, spec §4.4), so it is @Nat iff
                # BOTH operands are @Nat.  An integer `%` is a `Nat` whatever
                # its operands (#1978), but this reading holds no types: a
                # `%` over `Float64` operands spells the same, so it is
                # answered by its operands here, False where they do not
                # say, and the checker's type above answers every `%` it
                # typed.
                return (self._is_nat_typed(expr.left)
                        and self._is_nat_typed(expr.right))
            return False
        if isinstance(expr, ast.IfExpr):
            if expr.else_branch is None:
                return False
            return (self._is_nat_typed(expr.then_branch)
                    and self._is_nat_typed(expr.else_branch))
        if isinstance(expr, ast.Block):
            return self._is_nat_typed(expr.expr)
        if isinstance(expr, ast.MatchExpr):
            if not expr.arms:
                return False
            return all(self._is_nat_typed(arm.body) for arm in expr.arms)
        if isinstance(expr, ast.FnCall):
            fn = self._fn_in_scope(expr.name)
            if fn is not None:
                # FunctionInfo.return_type is the type the checker
                # resolved the declared return to (#1525).
                return self._is_nat_type(fn.return_type)
            return False
        # UnaryExpr: negation always produces @Int.
        # Other AST node types: conservative False.
        return False

    def _narrows_into_nat(self, value: ast.Expr) -> bool:
        """Return True iff binding *value* into a @Nat slot is a
        narrowing that needs a ``value >= 0`` obligation (#552).

        Asked of the checker's type first.  A value the checker types
        ``@Nat`` narrows only where it holds a subtraction no `@Nat`
        subtraction check covers (:func:`vera.narrowing.has_underflow_leaf`).
        Any other value narrows unless the shared rule finds it statically
        non-negative (:func:`vera.narrowing.narrows_into_nat`), each slot read
        at the checker's type of it: a non-negative literal, `@Nat.0 + 1`,
        `if c then { @Nat.0 } else { 0 }` are `Int` to the checker (spec
        §4.2) and are no narrowing, while `@Int.0`, `-1`, `0 - 1`, `@Nat.0 -
        1` and a read of a clause binder declared `@Nat` over a thrown `@Int`
        are.  So a literal's narrowing into a `@Nat` slot is discharged by the
        rule, with no obligation, exactly as it was when the checker typed it
        `@Nat`.
        """
        if self._is_nat_typed(value):
            return self._has_underflow_leaf(value)
        return narrowing.narrows_into_nat(
            value, self._resolved_ret_type_name,
            self._is_guarded_nat_subtraction, self._is_nat_typed)

    def _resolved_ret_type_name(self, call: ast.Expr) -> str | None:
        """The checker's resolved type name of *call*'s value (an
        instantiated generic's included), or None: the call oracle of the
        shared narrowing rule on this side's semantic question."""
        resolved = self._resolved_type_of(call)
        if resolved is None:
            return None
        if self._is_nat_type(resolved):
            return "Nat"
        return getattr(resolved, "name", None)

    def _nat_return_leaf_keys(
        self, decl: ast.FnDecl, ret_type: Type,
    ) -> frozenset[object] | None:
        """The value leaves of *decl*'s ``@Nat`` return the table lists a
        row at, by node key, each discharged where the body walk reaches it
        (R111's finding 1 on PR #1835: one discharge of the whole body gave
        every leaf the body's status).  Empty where the table lists no such
        leaf row, a function it lists no rows of included (#1836: no row, no
        discharge); ``None`` where the body is discharged whole: a body with
        one such leaf, whose record is that leaf's (the whole body's translation, a destructure read
        through its producer's contract, is the more precise there).  A
        refinement over ``@Nat`` is 7b's, discharged whole."""
        rows = self._table.rows_of_function(decl)
        if decl.body is None or rows is None or self._is_refined_type(ret_type):
            return frozenset()
        key = obligation_table.ObligationTable._key
        # The table's own leaf rule (a `handle` is one leaf), so every leaf
        # row is reached.
        leaves = {key(n) for n in obligation_table.return_leaves(decl.body)}
        keys = frozenset(
            key(r.node) for r in rows
            if r.kind == "nat_bind" and r.evaluation == obligation_table.RETURN
            and key(r.node) in leaves)
        if not keys:
            return frozenset()
        return keys if len(keys) > 1 else None

    def _has_underflow_leaf(self, value: ast.Expr) -> bool:
        """True iff a statically-@Nat *value* holds a subtraction that can go
        below zero: any subtraction but the guarded `@Nat` one (#520), read
        through arithmetic operands, ``Block`` tails, ``IfExpr`` branches and
        ``MatchExpr`` arms (:func:`vera.narrowing.has_underflow_leaf`).  Z3
        then discharges the genuinely-safe cases (``5 - 1``) at Tier 1 and
        rejects the negative ones (``0 - 1``) with E503."""
        return narrowing.has_underflow_leaf(
            value, self._is_guarded_nat_subtraction)

    def _narrows_into_refined(
        self, value: ast.Expr, target_ty: Type,
    ) -> bool:
        """True iff binding *value* into the ``RefinedType`` *target_ty* needs
        a predicate obligation (#746) — the refinement analogue of
        :py:meth:`_narrows_into_nat`.

        Fires for any value not *already* known to carry the target's exact
        refinement.  The one exemption (R3) is an already-refined source whose
        **base AND predicate** match the target's: ``let @PosInt = <some
        @PosInt>`` adds no obligation, because the source's refinement was
        itself discharged where it was produced (modular verification).
        Predicate matching is by **AST equality** (``span`` is
        ``compare=False`` on the nodes, so the same alias matches itself while
        ``@Percentage`` vs ``@PosInt`` does not); base matching is by
        :py:func:`types_equal`.  BOTH are required — a predicate-only match
        would unsoundly exempt ``{ @Int | true }`` flowing into ``{ @Nat | true
        }`` (equal predicates, but the ``@Nat`` base adds an implicit ``>= 0``
        the ``@Int`` source never established), silently bypassing the ``>= 0``
        obligation at an unguarded internal site (CR a48cd2c).  A non-exempt
        case stays obligated and is discharged (or refuted) by Z3.

        A source carrying a *stronger* refinement (``@Percentage`` into a
        ``>= 0`` slot) is deliberately NOT exempted here: it stays obligated,
        and the discharge proves the implication from the source's assumed
        predicate.  That costs no soundness, and costs no false positive
        **provided the source's predicate actually reaches the solver** —
        which is a property of the assumption sites, not of this method.  It
        did not hold for a refinement CHAIN: the refined-return assumption in
        `SmtContext` gated on one level, so `needpos(mk(x))` for
        `mk(@Int -> @Small)` was obligated here, discharged against nothing,
        and refuted (R-1431 review of PR #1453).  The strengthening rule is
        unchanged; the assumption now carries every level.
        """
        target_parts = self._refined_parts(target_ty)
        if target_parts is None:
            return False
        source_ty = self._resolved_type_of(value)
        if source_ty is not None:
            source_parts = self._refined_parts(source_ty)
            if (source_parts is not None
                    and source_parts[1] == target_parts[1]
                    and types_equal(source_parts[0], target_parts[0])):
                return False
        return True

    def _refined_field_narrows(self, target: Type, field_ty: Type) -> bool:
        """True iff a *projected* field of type *field_ty* binding into a
        refined *target* slot needs a predicate obligation (#746) — the
        type-level R3 exemption for projection sites (ADT sub-pattern,
        non-literal destructure component) where there is no AST value node to
        feed :py:meth:`_narrows_into_refined`.

        Fires when *target* is refined and the field is not already the SAME
        refinement — matched on **base AND predicate** (``types_equal`` base +
        predicate-AST equality, like :py:meth:`_narrows_into_refined`), so a
        `match opt { Some(@PosInt) -> }` on an `Option<Int>` obligates while one
        on an `Option<PosInt>` does not.  Both parts are required: a
        predicate-only match would unsoundly exempt an `@Int` field flowing into
        a `{ @Nat | true }` slot (equal predicates, differing base invariant).
        """
        target_parts = self._refined_parts(target)
        if target_parts is None:
            return False
        field_parts = self._refined_parts(field_ty)
        if (field_parts is not None
                and field_parts[1] == target_parts[1]
                and types_equal(field_parts[0], target_parts[0])):
            return False
        return True

    # -----------------------------------------------------------------
    # Counterexample reporting
    # -----------------------------------------------------------------

    def _report_violation(
        self,
        fn: ast.FnDecl,
        contract: ast.Ensures,
        counterexample: Counterexample | None,
    ) -> None:
        """Report a contract violation with counterexample."""
        # Build counterexample description
        # #1208: named in the function's OWN scope, so a `forall<T>`
        # return type reads `@T.result` as written rather than picking
        # up a same-named module alias's resolution; a clone's by its
        # template's, as its parameters are (#1767).
        source, source_env = self._written_source(
            fn, self._fn_naming_scope(self._current_alias_env, fn),  # pragma: no mutate — equivalent as None, or a None env: the scope is read only for a declaration the program does not write, and a postcondition is never on one
        )
        result_name = "@{}.result".format(self._type_expr_to_slot_name(
            source.return_type, source_env))
        ce_text = counterexample_text(
            counterexample, result_name=result_name)

        description = (
            f"Postcondition does not hold in function '{fn.name}'."
        )
        if ce_text:
            description += f"\n  {ce_text}"

        self._error(
            contract,
            description,
            rationale=(
                "The SMT solver found concrete input values for which "
                "the postcondition is false. This means the function body "
                "does not satisfy its ensures() contract for all valid inputs."
            ),
            fix=(
                # #675: name all three repair classes without
                # implying any one is the "correct" answer.  The
                # verifier knows the implementation and the
                # contract disagree; it does not know which one
                # the programmer intended.  In practice fixing
                # the implementation is the most common repair
                # (especially when E500 catches a typo in the
                # body) so it comes first.
                "Resolve the mismatch between the function body "
                "and its contract: fix the implementation so it "
                "satisfies this ensures() clause, strengthen "
                "requires(...) if the counterexample is outside "
                "the intended input domain, or weaken/change "
                "ensures(...) if the postcondition overstates "
                "the intended guarantee."
            ),
            spec_ref='Chapter 6, Section 6.4.1 "Verification Condition (VC) Generation"',
            error_code="E500",
        )

    def _pre_at_call_site(
        self,
        callee_params: tuple[ast.TypeExpr, ...],
        callee_forall: tuple[str, ...] | None,
        call_node: CallNode,
        precondition: ast.Requires,
        callee_env: AliasEnv | None = None,
    ) -> ast.Expr | None:
        """The precondition in CALL-SITE terms, or None.

        Callee-parameter slot references are replaced by the actual
        argument expressions of *call_node* (De Bruijn resolution via
        :func:`vera.slots.slot_table`), which the message and the fix's
        guard render with :func:`ast.format_expr` — turning, e.g.,
        ``requires(string_length(@String.0) > 0)`` at the call
        ``f("")`` into ``string_length("") > 0``.  Returns None when
        any slot cannot be mapped (unknown type in the table, index
        out of range, arity mismatch), in which case the caller keeps
        the generic wording.

        Both sides of the lookup render through :mod:`vera.naming` (#1208),
        in the CALLEE's scope: *callee_env* (the module that DECLARED the
        callee — a bare call after ``import m(f)`` reaches an imported
        contract, so this is not always this program's env) narrowed by
        *callee_forall*, its own type parameters.  The table is keyed by
        :func:`~vera.naming.slot_name` and the reference by
        :func:`~vera.naming.slot_ref_key`, the same renderer the checker
        binds and resolves with.  Keying by the reference's bare HEAD instead
        — the pre-#1208 bug — meant a PARAMETERISED reference
        (``@Wrap<Int>.0`` against a ``Wrap<Int>`` entry) never matched, so
        the substitution was abandoned and the message fell back to its
        generic wording on exactly the signatures the concrete rendering
        helps most.  It failed closed, which is why it stayed invisible.
        """
        env = self._current_alias_env if callee_env is None else callee_env
        rebuilt = substitute_parameters(
            precondition.expr, callee_params, call_node.args, env,
            callee_forall,
        )
        return rebuilt

    def _call_violation_clause(
        self,
        smt: SmtContext,
        callee_info: Any,
        precondition: ast.Expr,
        call_node: CallNode,
        goal: object,
        env: SlotEnv,
        counterexample: Counterexample | None,
    ) -> str | None:
        """E501's clause (#1858), asked by the SMT layer where it refutes
        the call: the callee's precondition at the call's arguments, where
        it reads at the caller's entry as at the call, or a counterexample
        parameter's, each offered only where the solver confirms it
        discharges *goal* (:meth:`_discharging_clause`).  *callee_info* is
        ``None`` for a built-in's domain, whose *precondition* the SMT layer
        has already written at the arguments."""
        if callee_info is None:
            at_call: ast.Expr | None = precondition
        else:
            at_call = substitute_parameters(
                precondition, tuple(callee_info.param_type_exprs),
                call_node.args, self._callee_alias_env(callee_info),
                callee_info.forall_vars)
        return self._discharging_clause(
            smt, goal, [], counterexample, site_env=env,
            exprs=(at_call,) if at_call is not None else ())

    def _report_call_violation(
        self,
        caller: ast.FnDecl,
        callee_name: str,
        call_node: CallNode,
        precondition: ast.Requires,
        counterexample: Counterexample | None,
        *,
        clause: str | None = None,
        refuted: Refuted = "input",
        lookup: Callable[[str], Any] | None = None,
    ) -> None:
        """Report a call site where the callee's precondition may not hold.

        *refuted* is what refutes it: where no input makes the call right
        the text says so, and that the code never runs where that is known,
        and the fix is to correct the call or delete the code (#509).

        The guard is written where it is applied, around the call, so the
        precondition at the call's arguments is the right condition there.
        *clause* is the `requires` the SMT layer found in the caller's
        entry terms (#1858): the same text at the entry names whatever
        binding is nearest there, a parameter for a `let`-bound argument.
        *lookup* is the caller's lexical scope, the one the SMT layer
        resolved the call through, which holds a `where` helper the flat
        registry does not."""
        pre_text = self._clause_text(precondition)

        # Render the precondition in call-site terms (callee slots
        # replaced by the actual arguments) so the message states
        # exactly what could not be proven — and the fix can show
        # concrete code instead of generic advice.  Falls back to the
        # generic wording when the callee or a slot cannot be
        # resolved (e.g. module-qualified callees).
        at_call: ast.Expr | None = None
        callee_info = ((lookup(callee_name) if lookup is not None else None)
                       or self.env.lookup_function(callee_name))
        builtin = contract_owed(call_node)
        if builtin is not None and builtin.requires is precondition:
            # #1480: a built-in's declared clause — its parameters are the
            # declaration's, not the registry entry's (which has none).
            at_call = self._pre_at_call_site(
                builtin.params, builtin.forall_vars, call_node, precondition,
                builtin.aliases,
            )
        elif callee_info is not None and callee_info.param_type_exprs:
            from typing import cast

            at_call = self._pre_at_call_site(
                cast(
                    "tuple[ast.TypeExpr, ...]",
                    callee_info.param_type_exprs,
                ),
                callee_info.forall_vars,
                call_node,
                precondition,
                # #1208: an IMPORTED callee's parameters are spelled in its own
                # module's alias namespace, so the substitution table has to be
                # keyed there or a rendered `@Alias.n` silently misses and the
                # message falls back to its generic wording.
                self._callee_alias_env(callee_info),
            )
        site_pre = None if at_call is None else ast.format_expr(at_call)

        # Build counterexample description
        ce_text = counterexample_text(
            counterexample, renamed=self._inputs_renamed(
                caller, call_node, counterexample))

        at = self._evaluated_at
        where = (
            f"'{caller.name}'"
            if at is not None and at.position == "predicate"
            else f"function '{caller.name}'"
        )
        description = (
            f"Call to '{callee_name}' in {where} "
            + ("may violate the callee's precondition."
               if refuted == "input" else
               "violates the callee's precondition. "
               + _no_input_text(refuted, "call"))
        )
        if pre_text:
            description += f"\n  Precondition: {pre_text}"
        if site_pre:
            description += f"\n  At this call site: {site_pre}"
        if ce_text and refuted == "input":
            description += f"\n  {ce_text}"

        self._error(
            call_node,
            description,
            rationale=(
                "The SMT solver could not prove that the callee's "
                "precondition holds at this call site given the caller's "
                "assumptions. The callee may receive arguments that violate "
                "its contract."
                if refuted == "input" else
                "The callee's precondition is false here for every value the "
                "program can hold. Such a call is refused whether or not a "
                "run reaches it."
            ),
            fix=(
                _no_input_fix(
                    refuted, "call", "the call so that the precondition holds")
                if refuted != "input"
                else (
                    f"Guard the call so the precondition holds: "
                    f"`if {ast.format_expr(at_call)} then {{ "
                    f"{self._written(call_node)} }} "
                    f"else {{ <default> }}`"
                    + (f" — or strengthen '{caller.name}' with "
                       f"`requires({clause})`."
                       if clause is not None else
                       f" — or add a precondition to '{caller.name}' that "
                       f"implies it.")
                )
                if at_call is not None
                else (
                    f"Add a precondition to '{caller.name}' or guard "
                    f"the call with an if-expression that ensures the "
                    f"callee's precondition is satisfied."
                )
            ),
            spec_ref='Chapter 6, Section 6.4.2 "Call Site Verification"',
            error_code="E501",
        )

    def _report_call_demotions(
        self, decl: ast.FnDecl, smt: SmtContext,
    ) -> None:
        """Drain and report call sites whose precondition obligation could not
        be checked statically (#882).

        An untranslatable ADT argument or an untranslatable callee precondition
        makes the call-site precondition obligation impossible to discharge in
        Z3.  Rather than let it vanish (which would make `verify` overstate
        coverage), each becomes a LOUD Tier-3 obligation (E532) plus a warning;
        the runtime guard still enforces the contract.  DESIGN.md degrades
        loudly.

        Called from `_record_call_obligations` after every position that
        translates a call, and once more after the termination proof (step
        8b).  The demotion list is drained each time, so a later call reports
        only the calls a later position translated — the exact silent-loss
        a single drain after the body missed.  Each demotion records a
        ``tier3`` ``call_pre`` obligation, so the derived summary (#967)
        counts it toward both ``tier3_runtime`` and ``total`` — the
        hand-counted path here once bumped ``tier3_runtime`` alone, leaving
        ``total`` short by one on every example that hit this path.  Located at
        the call site (span_node) like E501 so repeated calls to the same
        callee stay distinct.
        """
        for d in smt.drain_call_demotions():
            if self._repeats_predicate_call(d.call_node):
                continue
            if self._call_pre_recorded(
                    decl, d.precondition, d.call_node, failures_only=True):
                continue
            if self._call_pre_rows(d.precondition, d.call_node) == []:
                # #1836: as a refuted precondition, a demoted one at a call
                # the table lists no row of this function at (a call in an
                # `assume` condition) is no obligation: no record, no E532.
                continue
            if d.ended:
                self._record_ended(
                    decl, "call_pre", d.precondition,
                    f"The precondition of '{d.callee_name}' at this call "
                    f"site in '{decl.name}'",
                    closing="The precondition will be checked at runtime.",
                    span_node=d.call_node)
                continue
            self._record_obligation(
                decl.name, "call_pre", d.precondition, "tier3",
                error_code="E532",
                span_node=d.call_node,
            )
            self._warning(
                d.call_node,
                f"Cannot statically verify the precondition of "
                f"'{d.callee_name}' at this call site in '{decl.name}'. "
                f"The call uses constructs outside the decidable fragment, "
                f"or depends on what a type states that no proof is told. "
                f"The precondition will be checked at runtime.",
                rationale="An argument or the callee's precondition contains "
                          "constructs that cannot be translated to SMT (e.g. "
                          "an ADT field of a host-handle type such as Map); "
                          "or the callee is generic and its contract is "
                          "written over type parameters, which have no Z3 "
                          "sort until the call is monomorphized; or the "
                          "callee's contract calls a name that resolves to no "
                          "function in the module that declared it, which is "
                          "every name outside that module's own imports; or "
                          "an argument is a value the verifier cannot state "
                          "(an effect operation's result, or a let, "
                          "destructure or match binder whose value does not "
                          "translate), and the precondition holds for some "
                          "value it could take; or only a value outside its "
                          "type breaks the precondition, where no proof is "
                          "told what the type states: a Byte's range of 0 to "
                          "255, or a refinement over a Byte or a function "
                          "type.",
                spec_ref='Chapter 6, Section 6.8 "Summary of Verification Tiers"',
                error_code="E532",
                tier=3,
            )

    @staticmethod
    def _clause_text(clause: ast.Requires) -> str:
        """The `requires` clause an E501 quotes, as ``vera fmt`` writes it,
        from the node (#1573, #1636): the clause and nothing beside it, on
        one line, wherever the program writes it and whichever file declares
        it (a module's, a built-in's domain, #1220, #1480)."""
        from vera.formatter import format_expr_canonical
        return f"requires({format_expr_canonical(clause.expr)})"

    # -----------------------------------------------------------------
    # Helpers
    # -----------------------------------------------------------------

    @staticmethod
    def _is_trivial(contract: ast.Contract) -> bool:
        """Check if a contract is trivially true (literal true)."""
        if isinstance(contract, ast.Requires):
            return isinstance(contract.expr, ast.BoolLit) and contract.expr.value
        if isinstance(contract, ast.Ensures):
            return isinstance(contract.expr, ast.BoolLit) and contract.expr.value
        return False  # pragma: no cover

    @staticmethod
    def _is_nat_type(ty: Type) -> bool:
        """Check if a type is Nat (non-negative integer)."""
        return ty == NAT or (isinstance(ty, RefinedType) and ty.base == NAT)

    @staticmethod
    def _is_int_type(ty: Type) -> bool:
        """Check if a type is Int (signed integer), including a refinement over
        Int.  Disjoint from :py:meth:`_is_nat_type`: ``@Nat`` is the
        non-negative half of the same i64 (``Nat <: Int``), and a ``@Nat``
        subtraction is the underflow obligation, not the overflow one
        (#520, #798)."""
        return ty == INT or (isinstance(ty, RefinedType) and ty.base == INT)

    @staticmethod
    def _is_unit_refinement(ty: Type) -> bool:
        """Whether *ty* is a refinement over the ``@Unit`` base, which codegen
        CANNOT runtime-guard: ``@Unit`` is zero-size / erased, so there is no
        value to load into the boundary predicate check (#746, CR db24433).

        A Tier-3 ``@Unit`` refinement is therefore recorded ``guarded=False``
        (an honest E506 ``tier3_unguarded`` warning) rather than claiming a
        runtime guard codegen never emits — unlike ``@Byte`` (an `i32`) or
        ``@Array`` (a pair), whose binders DO lower, so those stay guarded."""
        return isinstance(ty, RefinedType) and ty.base == UNIT


    def _table_guards_refinement(self, ty: Type) -> bool:
        """Whether a check guards a value bound at the refinement *ty*, as
        the obligation table decides it for every row into *ty* (#1695):
        the post-fact rule, a guarded binder's predicate holds for the rest
        of its scope, and an unguarded one's does not."""
        return self._table.refinement_guard(ty).check


    @staticmethod
    def _is_bool_type(ty: Type) -> bool:
        """Check if a type is Bool (including refinements of Bool)."""
        return ty == BOOL or (isinstance(ty, RefinedType) and ty.base == BOOL)

    @staticmethod
    def _is_adt_type(ty: Type) -> bool:
        """Check if a type is an algebraic data type — including a refinement
        OVER an ADT base (`{ @Box | P }`), whose base sort must still be
        declared via ``declare_adt`` rather than falling through to
        ``declare_int`` (which would make pattern-matches / projections see an
        Int term, a false Tier-3 or a Z3 sort failure; CR d338946).  Mirrors
        :py:meth:`_is_array_type`'s refinement unwrap."""
        from vera.types import AdtType
        if isinstance(ty, RefinedType):
            ty = ty.base
        return isinstance(ty, AdtType)

    @staticmethod
    def _is_array_type(ty: Type) -> bool:
        """Check if a type is an Array<T> (incl. refinements).

        Internally `Array<T>` is represented as `AdtType("Array",
        (T,))`, but it's a built-in carrier — not user-registered
        in the SMT layer's `_adt_registry`.  Detecting it here
        lets the verifier route Array<T> slots through the
        dedicated Array-sort code path (#667).
        """
        from vera.types import AdtType
        if isinstance(ty, RefinedType):
            ty = ty.base
        return isinstance(ty, AdtType) and ty.name == "Array"

    def _declare_array_var(
        self,
        smt: "SmtContext",
        name: str,
        ty: Type,
    ) -> z3.ExprRef | None:
        """Declare an Array-typed Z3 constant for parameter `name`.

        Resolves the element type to a Z3 sort and delegates to
        `smt.declare_array_var`.  Returns None if the element type
        can't be mapped (e.g. `Array<FnType<...>>`).
        """
        from vera.types import AdtType
        if isinstance(ty, RefinedType):
            ty = ty.base
        if not isinstance(ty, AdtType) or ty.name != "Array":
            return None
        if not ty.type_args:
            return None
        element_sort = smt._vera_type_to_z3_sort(ty.type_args[0])
        if element_sort is None:
            return None
        return smt.declare_array_var(name, element_sort)

    def _declare_collection_var(
        self,
        smt: "SmtContext",
        name: str,
        ty: Type,
    ) -> z3.ExprRef | None:
        """Declare a `Map`/`Set`-typed Z3 constant in its carrier sort.

        The `Array` twin (:py:meth:`_declare_array_var`), for the containers
        that reach their elements through a projection (#1430).  Returns None
        when a type argument has no Z3 sort, which leaves the caller on
        today's `declare_int` fallback rather than half-modelling the value.
        """
        from vera.types import AdtType
        base = self._strip_refinements(ty)
        if not isinstance(base, AdtType) or not base.type_args:
            return None
        sorts: list[z3.SortRef] = []
        for arg in base.type_args:
            sort = smt._vera_type_to_z3_sort(arg)
            if sort is None:
                return None
            sorts.append(sort)
        return smt.declare_collection_var(name, base.name, tuple(sorts))

    @staticmethod
    def _is_string_type(ty: Type) -> bool:
        """Check if a type is String (including refinements of String)."""
        return ty == STRING or (isinstance(ty, RefinedType) and ty.base == STRING)

    @staticmethod
    def _is_float64_type(ty: Type) -> bool:
        """Check if a type is Float64 (including refinements of Float64)."""
        return ty == FLOAT64 or (isinstance(ty, RefinedType) and ty.base == FLOAT64)

    @staticmethod
    def _is_refined_type(ty: Type) -> bool:
        """Check if a type is a user ``RefinedType`` (``{ @Base | P }``).

        Note ``@Nat`` (the built-in non-negative ``PrimitiveType``) is *not* a
        ``RefinedType`` and so returns False here, while a refinement *over*
        ``@Nat`` (``{ @Nat | P }``) does return True.  Callers gate the #746
        refinement-predicate path **refined-first**: for ``{ @Nat | P }`` —
        where :py:meth:`_is_nat_type` is *also* True — the refined branch wins
        and discharges ``>= 0 && P`` (see :py:meth:`_translate_refined_predicate`),
        so the bare-``@Nat`` ``nat_bind`` path only fires for the built-in
        primitive and the two never co-fire on one site (R9).
        """
        return isinstance(ty, RefinedType)

    @staticmethod
    def _refinement_chain_of(ty: Type | None) -> "narrowing.RefinementChain | None":
        """This side's oracle for :func:`narrowing.narrows_into_refinement`.

        The verifier reads the checker's SEMANTIC types, so the chain comes
        from :func:`naming.refined_type_chain` — the same walk the SMT
        layer's refined-return assumption and the violation message use, so
        what "membership in a chain" means is one answer here too.  A type
        carrying no refinement answers its own name with an empty predicate
        set rather than ``None``, which is what makes a plain `@Int` payload
        compare correctly against a `@Pos` binder; ``None`` is reserved for a
        type this side cannot see at all.
        """
        if ty is None:
            return None
        chain = naming.refined_type_chain(ty)
        if chain is None:
            return (pretty_type(ty), frozenset())
        base, predicates = chain
        return (pretty_type(base),
                frozenset(ast.format_expr(p) for p in predicates))

    @staticmethod
    def _refined_parts(ty: Type) -> "tuple[Type, ast.Expr] | None":
        """The (base type, predicate AST) of a user refinement type, or None.

        The built-in ``@Nat`` is a distinct ``PrimitiveType`` (its ``>= 0`` is
        baked into ``declare_nat``), NOT a ``RefinedType`` — so it is
        deliberately *not* matched here, keeping the #552/#747 ``nat_bind``
        path and the #746 ``refine_bind`` path disjoint for bare ``@Nat``.  A
        refinement *over* ``@Nat`` (``{ @Nat | P }``) is a ``RefinedType`` and
        IS matched: its base intrinsic ``>= 0`` is re-introduced by
        :py:meth:`_translate_refined_predicate` so the predicate ``P`` is never
        silently dropped.
        """
        if isinstance(ty, RefinedType):
            return (ty.base, ty.predicate)
        return None

    @staticmethod
    def _refined_chain(ty: Type) -> "tuple[Type, list[ast.Expr]] | None":
        """The PRIMITIVE base of a refinement chain and every predicate on it.

        `_refined_parts` answers one level, which is all a `{ @Int | P }` needs.
        A refinement over a refinement — `type Small = { @Pos | @Pos.0 < 10 }`
        over `type Pos = { @Int | @Int.0 > 0 }` — has its meaning spread over
        the whole chain, and reading only the outermost level took the base to
        `Pos`, which is not a modelled primitive, so
        `_translate_refined_predicate` declined and the type was unmodelled
        (#1434).  Membership in `Small` is `P AND Q`, and this is what collects
        both.

        Innermost predicate first, so the conjunction reads in the order the
        aliases were declared; the conjunction itself is commutative, so the
        order is for the reader.

        The walk itself is :py:func:`vera.naming.refined_type_chain`, because
        the SMT layer needs the same answer for the refined-return assumption
        and cannot import this module (the dependency runs the other way).
        This stays as the verifier's name for it so the call sites here read
        alongside `_refined_parts`.
        """
        return naming.refined_type_chain(ty)

    @staticmethod
    def _base_slot_name(base: Type) -> str | None:
        """The slot type-name a refinement predicate's binder uses.

        For ``{ @Int | @Int.0 > 0 }`` the predicate's ``SlotRef`` is
        ``("Int", 0)`` — the *base* primitive's name, not the alias.  So the
        binder is substituted by pushing the refined value under this name.
        Returns None for a non-primitive base, OR a primitive outside
        `MODELLED_BASES`, whose narrowing is Tier 3 (E506; spec §2.6.4,
        cause 2).
        """
        if isinstance(base, PrimitiveType) and base in MODELLED_BASES:
            return base.name
        return None

    @staticmethod
    def _predicate_binder_key(
        predicate: ast.Expr, env: AliasEnv,
    ) -> str | None:
        """The key the refinement predicate's binder must be bound under — a
        syntactic ALIAS binder (``@Age.0`` for ``type Age = Nat; { @Age |
        @Age.0 >= 18 }``) differs from the resolved ``Nat`` (CR e6f17b7), and a
        PARAMETERISED one (``@Box<Cnt>.0``) differs from its head as well
        (#1226).  Delegates to the shared ``naming.predicate_binder_key`` so
        the verifier, codegen, and SMT refined-return paths can't drift."""
        return naming.predicate_binder_key(predicate, env)

    @staticmethod
    def _translate_refined_predicate(
        smt: "SmtContext", refined_ty: Type, value_term: z3.ExprRef,
        *, known: bool = False,
    ) -> z3.ExprRef | None:
        """Translate a refinement's membership obligation for *value_term*,
        the term of a value that is *known* where its expression is a known
        form (`SmtContext.known_form`): the binder is bound to that value.

        For ``{ @Base | P }`` membership is ``(value is a valid @Base) && P``.
        The predicate is type-level — closed over the single binder
        ``@<base>.0`` with no access to function parameters — so it translates
        against a *fresh* ``SlotEnv`` holding only the refined value, pushed
        under the base type-name (see :py:meth:`_base_slot_name`).

        Every base except ``@Nat`` carries no intrinsic invariant ("is a valid
        ``@Int``" is free), so the result is just the translated predicate.
        ``{ @Nat | P }`` is the one case where the base contributes ``>= 0``;
        because a binding-site value term does not otherwise carry it, the
        result is ``value_term >= 0 && P`` so ``P`` is never silently dropped
        when the refined-first gate routes a refinement-over-``@Nat`` here
        rather than down the bare-``@Nat`` ``nat_bind`` path.

        A refinement over a data type (#1814) binds the value under the
        predicate's own binder alone, the datatype term carrying its base's
        meaning whole.

        Returns None when the base is a primitive the solver does not model
        (`Byte`, `Unit`), a data type whose value has no datatype term, or the
        predicate falls outside the decidable fragment (caller treats None as
        Tier 3, #746).
        """
        parts = ContractVerifier._refined_chain(refined_ty)
        if parts is None:
            return None
        base, predicates = parts
        base_name = ContractVerifier._base_slot_name(base)
        # #1814: a refinement over a data type is a membership of a value
        # the solver models whole (a datatype term), so its predicate is
        # decided as written, bound under the predicate's own binder, as the
        # assumption side (`SmtContext._type_facts`) already reads it.  An
        # unmodelled primitive (`Byte`, `Unit`) still declines.
        over_data = (base_name is None and isinstance(base, AdtType)
                     and isinstance(value_term.sort(), z3.DatatypeSortRef))
        if base_name is None and not over_data:
            return None
        conjuncts: list[z3.ExprRef] = []
        for predicate in predicates:
            # One env per LEVEL: each predicate binds its own name — the
            # inner `{ @Int | @Int.0 > 0 }` binds `@Int`, the outer
            # `{ @Pos | @Pos.0 < 10 }` binds `@Pos` — over the same value.
            inner_env = (
                SlotEnv() if base_name is None  # pragma: no mutate — equivalent: `and False` pushes a data type's value under the key None, and every reader looks a slot up by its written type name, a string (`SlotEnv.resolve`, `tester`), so none reads it (measured: the instruments pass)
                else SlotEnv().push(base_name, value_term, known=known))
            # The predicate may reference its binder by a syntactic alias
            # (`@Age.0` for `type Age = Nat`) that differs from the resolved
            # primitive `base_name`; bind the value under that key too so the
            # predicate resolves instead of falsely falling to Tier 3
            # (CR e6f17b7).  The key is the whole reference RENDERED —
            # against the env the predicate is about to be translated in, so
            # the push side and the lookup side are one derivation over one
            # environment.  Its head alone is not the key for a parameterised
            # binder (`@Box<Cnt>.0` resolves `Box<Nat>`), and the miss took a
            # provable refinement to Tier 3 (#1226).
            binder_key = ContractVerifier._predicate_binder_key(
                predicate, smt._alias_env)
            if binder_key is not None and binder_key != base_name:
                inner_env = inner_env.push(
                    binder_key, value_term, known=known)
            # A key of None is a predicate that holds no slot reference
            # (`naming.predicate_binder_key`): over a data type (`{ @Box |
            # false }`) it is decided as written, with no binder bound.
            translated = smt.translate_expr(predicate, inner_env)
            if translated is None or translated.sort() != z3.BoolSort():
                # One untranslatable level makes the whole membership
                # undecidable: the conjunction is only as strong as its
                # weakest conjunct, and dropping one would ASSERT a
                # membership the run cannot establish.  Tier 3, as before.
                return None
            conjuncts.append(translated)
        if base == NAT:
            # The base intrinsic, re-introduced once for the whole chain.
            conjuncts.insert(0, value_term >= 0)
        if len(conjuncts) == 1:
            return conjuncts[0]
        return z3.And(*conjuncts)

    @staticmethod
    def _concrete_refined_verdict(
        smt: "SmtContext", refined_ty: Type, value_term: z3.ExprRef,
        *, known: bool = False,
    ) -> tuple[bool, str] | None:
        """Decide the refinement predicate on a CONCRETE value (#1251(b)),
        whose expression is a known form where it is *known*.

        :py:meth:`_translate_refined_predicate` declines a base it does not
        model, because a SYMBOLIC value of that base would translate without
        its base semantics — ``Byte``'s ``0..255`` range is never asserted —
        and the boundary narrowings codegen runtime-guards would come back as
        false E505s (``ch02_byte_refinement`` is the measured case).  None of
        that applies to a LITERAL: substituting the value leaves a closed
        formula, and evaluating it is arithmetic rather than inference.
        ``{ @Byte | @Byte.0 < 10 }`` initialised to ``200`` asks ``200 < 10``,
        which decides, and decides FALSE — the program it was disclosed on ran
        to completion and returned a value the refinement forbids.

        So the gate is the VALUE, in the constant discipline
        :py:meth:`_check_float_to_int_domain_obligation` already uses: simplify,
        and proceed only for a Z3 literal.  Assumptions are deliberately not
        consulted for the PREDICATE — nothing a precondition can assert changes
        the value of a literal — and the answer is taken only from a fold that
        lands on ``True`` or ``False``.  A predicate whose operands the SMT
        layer models by something other than evaluation (a call, modelled by
        the callee's contract) does not fold, and undecided stays undecided:
        the caller keeps its runtime-guarded disclosure rather than guessing a
        verdict.  What the premises DO decide is whether the site runs at all,
        which is why a false fold is not a rejection on its own — see
        :py:meth:`_reject_or_excuse_concrete_violation`.

        The fold is Z3's, over unbounded integers, where the machine the
        predicate will run on is not.  For a literal that gap is closed by
        the checker, which admits an integer literal into a base only within
        that base's range (a ``@Byte`` literal is 0..255, and 300 is a type
        error before verification runs), so the folded comparison is the one
        the emitted guard performs.  Where a predicate could still put an
        unbounded intermediate between the literal and the comparison, that is
        the standing prover-vs-machine gap (#1222's class) and it is already
        how a MODELLED base behaves here — this gate inherits that exposure,
        it does not widen it.

        Over the WHOLE chain, because membership in `{ @B1 | Q }` over
        `{ @Byte | P }` is `P AND Q` and a literal decides both (R-1431 review
        of PR #1453).  Reading one level took the base to a `RefinedType`,
        failed the primitive gate, and handed back "undecided" for a value the
        flat spelling of the same predicate decides — so `200` narrowed into a
        `@Byte` chain disclosed at run time where flat it was a compile error.

        Returns ``(holds, rendered_value)``, or None when the value is not
        concrete or the fold settles nothing.  Restricted to a PRIMITIVE base:
        a composite literal does not reduce to a Z3 value, so this would return
        None for it anyway, and gating explicitly keeps a future sort whose
        literals DO reduce from inheriting the decision by accident.

        Reached from the expression-valued binding sites only, not from
        :py:meth:`_check_refined_binding_obligation_term`.  That is not an
        exclusion by policy: a projection site holds an accessor term — a
        field or tuple component — which is symbolic by construction, so the
        concreteness gate would decline it on every call.  Wiring it there
        would add a branch nothing can take.
        """
        parts = ContractVerifier._refined_chain(refined_ty)
        if parts is None:  # pragma: no cover — caller checked the shape
            return None
        base, predicates = parts
        if not isinstance(base, PrimitiveType):
            return None
        literal = z3.simplify(value_term)
        if not ContractVerifier._is_z3_literal(literal):
            return None
        conjuncts: list[z3.ExprRef] = []
        for predicate in predicates:
            # Bound exactly as `_translate_refined_predicate` binds it, under
            # the base type-name and (when it differs) the syntactic alias
            # binder, so the two paths cannot disagree about which key the
            # predicate reads.
            inner_env = SlotEnv().push(base.name, literal, known=known)
            binder_key = ContractVerifier._predicate_binder_key(
                predicate, smt._alias_env)
            if binder_key is not None and binder_key != base.name:
                inner_env = inner_env.push(
                    binder_key, literal, known=known)
            translated = smt.translate_expr(predicate, inner_env)
            if translated is None:
                # One level that will not translate leaves membership
                # undecided: folding the rest would answer about a WEAKER
                # predicate than the one written, and a `True` from it would
                # claim a membership nothing established.
                return None
            conjuncts.append(translated)
        # Membership is "the value is a valid @Base" AND the predicate, and
        # `_translate_refined_predicate` conjoins the one base that carries an
        # intrinsic (`@Nat`'s `>= 0`).  Carried here for the same reason: the
        # goal must be the SAME goal on both paths.  A `@Nat` base is modelled
        # and so never reaches this gate today, which is exactly why the
        # omission was invisible — and re-deriving it costs one fold on a
        # closed term.
        if base == NAT:
            conjuncts.insert(0, literal >= 0)
        folded = z3.simplify(
            conjuncts[0] if len(conjuncts) == 1 else z3.And(*conjuncts)
        )
        if z3.is_true(folded):
            return (True, str(literal))
        if z3.is_false(folded):
            return (False, str(literal))
        return None

    @staticmethod
    def _is_z3_literal(term: z3.ExprRef) -> bool:
        """True iff *term* is a Z3 VALUE rather than a symbolic expression.

        The concreteness half of :py:meth:`_concrete_refined_verdict`'s gate,
        covering every sort a refinement base's literal reaches it in — Int,
        Bool, String, and the FP sort ``@Float64`` declares as.  A symbolic
        term — a slot variable, an accessor, an uninterpreted application — is
        none of these, which is what keeps a runtime-guarded narrowing out of
        the decided path.

        There is deliberately no ``is_rational_value`` arm.  Reals reach the
        verifier only where it converts one (``fpToReal`` in the
        ``float_to_int`` domain check); no literal any base can carry
        translates to one, which
        :class:`~tests.test_verifier_refinements.TestTheConcretenessGateCoversEverySortALiteralArrivesIn`
        pins per base, so an arm for them would be unreachable.
        """
        return bool(
            z3.is_int_value(term)
            or z3.is_true(term)
            or z3.is_false(term)
            or z3.is_string_value(term)
            or z3.is_fp_value(term)
        )

    def _parameter_slots(
        self, decl: ast.FnDecl, env: AliasEnv,
    ) -> list[str]:
        """The slot reference the source binds each of *decl*'s parameters
        to (#1767), the name its solver constant takes and its
        counterexample shows: ``@T.k``, *k* the number of parameters of the
        same slot name after it (DE_BRUIJN.md), over the parameter list the
        program writes.  A clone's parameters are its template's, in the
        template's scope, so an instance's counterexample names ``@T.0``
        where the source does; a declaration the program does not write (a
        refinement's predicate check) names its own in *env*
        (:meth:`_written_source`)."""
        source, env = self._written_source(decl, env)
        names = [self._type_expr_to_slot_name(te, env) for te in source.params]
        return [f"@{name}.{names[i + 1:].count(name)}"
                for i, name in enumerate(names)]

    def _written_source(
        self, decl: ast.FnDecl, env: AliasEnv,
    ) -> tuple[ast.FnDecl, AliasEnv]:
        """The declaration the program writes for *decl*, with the scope its
        slot names render in: a clone's template, in the template's scope,
        so a clone's parameters and its result are named as the source names
        them (#1767); *decl* itself, in *env*, where the program writes no
        declaration (a refinement's predicate check).  A clone with no
        template in the typed program is a defect of the table, never a
        clone to name by its own parameters (``@Int.2``)."""
        source_id = decl.node_id
        if source_id is not None:
            template = self._typed.origin.get(source_id)
            if template is None and self._instance_subst is not None:
                raise ValueError(
                    f"the clone {decl.name!r} at {decl.span} has no template "
                    f"in the typed program: `vera.typed.build` records every "
                    f"clone's (#1525)")
            if template is not None:
                source_id = template
        found = (self._source_functions().get(source_id)
                 if source_id is not None else None)
        if found is None:
            return decl, env
        source, in_scope = found
        return source, fn_slot_scope(self._current_alias_env, in_scope)

    def _source_functions(
        self,
    ) -> dict[int, tuple[ast.FnDecl, tuple[str, ...]]]:
        """Every function the program writes, its modules' and the library
        functions it reaches (``TypedProgram.prelude``), a ``where`` helper
        included, by its identity, with the type parameters in scope over it
        (:func:`vera.slots.fn_scopes`)."""
        if self._source_fns is None:
            linked = self._typed.linked
            found: dict[int, tuple[ast.FnDecl, tuple[str, ...]]] = {}
            tlds = (*self._typed.prelude, *linked.program.declarations,
                    *(t for m in linked.modules for t in m.program.declarations))
            for tld in tlds:
                if isinstance(tld.decl, ast.FnDecl):
                    for fn, in_scope, _path in fn_scopes(tld.decl):
                        if fn.node_id is not None:
                            found[fn.node_id] = (fn, in_scope)
            self._source_fns = found
        return self._source_fns

    def _type_expr_to_slot_name(
        self, te: ast.TypeExpr, env: AliasEnv | None = None,
    ) -> str:
        """The slot-binding name of *te*, as the checker binds it (#1208).

        Delegates to :func:`vera.naming.slot_name` against *env*, defaulting to
        the module env currently in scope (``_current_alias_env``: this
        program's, built at the end of ``register_program`` from the same
        registration pass the checker runs — or an imported generic's defining
        module while its clone is verified).  Syntactic head, RESOLVED type
        arguments, fully qualified over nested composites (#914 finding 2);
        already total, and its ``"?"`` is the same unnameable rendering the
        verifier's contract used.

        A caller rendering a FUNCTION's own parameters passes that function's
        scope (``_fn_naming_scope``) so its ``forall`` variables shadow
        same-named aliases; a caller rendering an IMPORTED CALLEE's parameters
        passes the callee's module env (``_callee_alias_env``).
        """
        return naming.slot_name(te, self._current_alias_env if env is None else env)


def _path_if(
    expr: ast.IfExpr, path: _Path, smt: SmtContext,
) -> Iterator[tuple[ast.Node, _Path]]:
    """An `if`'s context transition, for every walk built on `_Path`: the
    condition runs on every path, and each branch is walked with its own
    side of the condition held on `smt._path_conditions`, so a row in the
    branch is asked under it and a fact learned in the branch is held under
    it (`SmtContext._guard_fact`)."""
    yield expr.condition, path
    then_runs, else_runs = smt.side_conditions(
        smt.translate_expr(expr.condition, path.env))
    with smt.branch(then_runs):
        yield expr.then_branch, path
    if expr.else_branch is not None:
        with smt.branch(else_runs):
            yield expr.else_branch, path


def _path_binary(
    expr: ast.BinaryExpr, path: _Path, smt: SmtContext,
) -> Iterator[tuple[ast.Node, _Path]]:
    """A binary operation's context transition, for every walk built on
    `_Path`.  #1501: the right operand of `&&`, `||` and `==>` runs only
    where the left one does not decide the result, so it is walked as the
    branch it is; any other operation evaluates both."""
    yield expr.left, path
    if expr.op not in BOOL_OPS:
        yield expr.right, path
        return
    with smt.branch(smt.right_operand_condition_in(expr, path.env)):
        yield expr.right, path


def _path_handle(
    expr: ast.HandleExpr, path: _Path, smt: SmtContext,
) -> Iterator[tuple[ast.Node, _Path]]:
    """A `handle`'s context transition, for every walk built on `_Path`:
    the state's initialiser and the handled body on the enclosing path, and
    each clause, its body and its `with` update, on `_Path.fresh()`.

    PR #1179 review F1: these value-carrying nodes were silently skipped,
    so a recursive call inside them was invisible to `_verify_decreases` —
    a measure-violating call in a handler clause or a closure body rode a
    Tier-1 proof and the runtime guard then trapped a `verify`-green
    program.  Path conditions are NOT extended here (conservative: fewer
    assumptions can only make the proof harder, never wrongly easier), and
    those already held prove none of a clause's recursive calls
    (`_Path.around`).

    A clause or a closure body binds slots of its own over the enclosing
    ones, so it is not read against the enclosing env (#1480 review,
    #1492): there a closure's `@Nat.0` was the enclosing PARAMETER, and a
    measure proved over it held for a value the call never passes.
    """
    # #779: the handler's state-init and BODY are enclosing-scope
    # code (handler state is not even visible in the body, spec
    # §7.5.1), so they walk with the enclosing env at full precision.
    # Clause bodies and state updates bind the operation's fresh
    # parameters (and the handler state slot) — the fresh-scope
    # env (`_Path.fresh()`).
    if expr.state is not None:
        yield expr.state, path
    yield expr.body, path
    # #1492: a clause body binds the operation's arguments (and the
    # handler state) as its most recent slots, so reading its calls
    # against the enclosing env named the PARAMETER where the clause
    # names the thrown value — `throw(@Nat) -> { f(@Nat.0 - 1) }`
    # under `throw(@Nat.0 + 5)` was proved a decrease and trapped.
    # It is read with no slots, and nothing around it is a premise of
    # its calls' decreases (`_Path.around`): every call there is still
    # found, and none can be proved from a binding this walk does not
    # model.
    for clause in expr.clauses:
        yield clause, _Path.fresh(len(smt._path_conditions))


def _path_closure(
    expr: ast.AnonFn, path: _Path, smt: SmtContext,
) -> Iterator[tuple[ast.Node, _Path]]:
    """A closure's context transition, for every walk built on `_Path`."""
    # #1492: the same for a closure.  Its parameters shadow outer
    # slots of their type, so `fn(@Nat -> @Nat) { f(@Nat.0 - 1) }`
    # applied to `n + 10` was read as `f(n - 1)` and proved; and a
    # closure can be applied in another activation than the one
    # that built it, where the entry measure is not the one the
    # path conditions describe.  The body is read with no slots, and
    # its calls are found and none is proved from those conditions
    # (`_Path.around`).
    yield expr.body, _Path.fresh(len(smt._path_conditions))
