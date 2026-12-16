"""The declared domains of the built-ins whose translation can trap (#1480).

A built-in whose compiled translation checks its arguments and traps outside
some range has a precondition, whether or not its signature says so.  Before
#1480 none did: `string_char_code(s, i)` bounds-checks `i` against the byte
length of `s` and traps with `unreachable`, while spec §9 gave it
`requires(true)` and the verifier recorded nothing — so `vera verify` passed a
program that trapped on every out-of-range index.  `clamp` and `float_clamp`
(`lo <= hi`) and `decimal_from_float` (a finite argument) joined it with
#1978: their translations check the domain at the call and report it through
the contract channel (`violation_message`).  `string_repeat`,
`string_pad_start`, `string_pad_end` and `array_range` joined it with #1502:
each result's size is decided by the arguments, and a size of 2^31 bytes or
more is one no heap holds, so each declares the bound and checks it in i64
before the size is narrowed to the i32 an allocation takes.

Each entry here is that precondition, written as the Vera `requires` clause
the built-in would carry if it were declared in Vera, over its parameters
exactly as a user function's is.  It is written in the built-in's record in
`vera.builtins` (#735), and this module derives its table from the records:
the parameters from the record's signature, the trap from its emitter.  The
verifier obligates it at every call
site through the same call-site precondition machinery a user callee's
`requires` goes through (E501 when it may not hold, E532 when it cannot be
checked statically), with one difference: the check runs INLINE, at the call,
so a discharged domain is recorded too — the call site is where the runtime
check is, and so where its obligation is (`vera.smt.CallDischarge`).

The domain is substituted with the call's ACTUAL arguments before it is
translated, rather than read against a callee environment: the byte length of
a string is modelled only for a literal (#802), so `string_length(@String.0)`
over a bound term has no model, while `string_length("abc")` is exactly 3.

A built-in whose trap is a native instruction the verifier already obligates
under a kind of its own is NOT here: `float_to_int` (and `floor`, `ceil`,
`round`, the same `i64.trunc_f64_s` after a rounding step) carry the
`float_to_int_domain` obligation (#807), which decides a concrete argument
exactly and leaves a symbolic one to the trap, because the solver's reasoning
across the float/integer boundary is not reliable (spec §6.4.3).
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache

from vera import ast
from vera.builtins import BUILTINS, BuiltinSpec, Prelude
from vera.types import AdtType, PrimitiveType, Type


@dataclass(frozen=True)
class BuiltinDomain:
    """One trapping built-in's declared domain."""

    name: str
    #: The parameter list, as it is written in a Vera signature.
    params: str
    #: The result type, as it is written in a Vera signature.
    result: str
    #: The domain, as the body of a Vera ``requires`` over those parameters.
    requires: str
    #: What the compiled translation does outside the domain, and where.
    trap: str


def _written(t: Type) -> str:
    """*t* as a Vera signature writes it, without its ``@``."""
    if isinstance(t, PrimitiveType):
        return t.name
    if isinstance(t, AdtType):
        if not t.type_args:
            return t.name
        return f"{t.name}<{', '.join(_written(a) for a in t.type_args)}>"
    raise TypeError(f"a domain's parameter of type {t!r} has no rendering here")


def _domain(spec: BuiltinSpec) -> BuiltinDomain:
    assert spec.domain is not None  # noqa: S101 — the caller's filter
    if isinstance(spec.lowering, Prelude):  # pragma: no cover — table typo
        raise ValueError(f"{spec.name}: a prelude body has no trapping translation")
    return BuiltinDomain(
        name=spec.name,
        params=", ".join(f"@{_written(t)}" for t in spec.signature.params),
        result=f"@{_written(spec.signature.ret)}",
        requires=spec.domain.requires,
        trap=f"{spec.domain.trap} (`{spec.lowering.emitter}`)",
    )


#: Every built-in whose compiled translation checks its arguments and traps
#: outside a domain the verifier can state: the records that carry one.
#: Enumerated from the translators (see the module docstring for the one
#: family deliberately left out), and held to them by
#: `tests/test_evaluated_position_obligations_1480.py`.
BUILTIN_DOMAINS: tuple[BuiltinDomain, ...] = tuple(
    _domain(spec) for spec in BUILTINS.values() if spec.domain is not None)

#: The names alone, for the translator's per-call test.
BUILTIN_DOMAIN_NAMES: frozenset[str] = frozenset(
    d.name for d in BUILTIN_DOMAINS)


@dataclass(frozen=True)
class DomainContract:
    """A built-in's domain, parsed: the pieces a call-site check needs."""

    domain: BuiltinDomain
    params: tuple[ast.TypeExpr, ...]
    requires: ast.Requires


def declaration_source(domain: BuiltinDomain) -> str:
    """The built-in written as a Vera declaration carrying its domain.

    Only the parameters and the `requires` are read back; the rest is there
    so the text parses as a function declaration.
    """
    return (
        f"private fn {domain.name}({domain.params} -> @Unit)\n"
        f"  requires({domain.requires})\n"
        f"  ensures(true)\n"
        f"  effects(pure)\n"
        f"{{\n  ()\n}}\n"
    )


@lru_cache(maxsize=None)
def domain_contract(name: str) -> DomainContract | None:
    """The parsed domain of built-in *name*, or None if it declares none."""
    domain = next((d for d in BUILTIN_DOMAINS if d.name == name), None)
    if domain is None:
        return None
    # Imported here, not at module level: the parser pulls in the grammar,
    # and a module the SMT layer imports should not load it until a call to
    # a trapping built-in actually needs its domain.
    from vera.parser import parse_to_ast

    program = parse_to_ast(declaration_source(domain))
    fn = program.declarations[0].decl
    if not isinstance(fn, ast.FnDecl):  # pragma: no cover — source is ours
        raise AssertionError(f"domain of {name} did not parse as a function")
    requires = next(
        c for c in fn.contracts if isinstance(c, ast.Requires))
    return DomainContract(domain, fn.params, requires)


def violation_message(call: ast.FnCall, line: str) -> str:
    """The run-time message of a failed domain check at *call* (#1978).

    A built-in's domain is its declared `requires`, so a failed check reads
    as a failed precondition does (`codegen/contracts.py`'s
    `_format_contract_message`): the built-in's signature and the clause,
    then the call and what the clause asks of its arguments there.  *line*
    is the call's `` (line N)``, or empty.
    """
    contract = domain_contract(call.name)
    if contract is None:  # pragma: no cover — the caller's filter
        raise ValueError(f"{call.name} declares no domain")
    domain = contract.domain
    from vera import naming
    from vera.slots import substitute_parameters

    head = (
        f"Precondition violation in built-in {domain.name}({domain.params} "
        f"-> {domain.result}){line}\n"
        f"  requires({domain.requires}) failed at "
        f"`{ast.format_expr(call)}`"
    )
    at_call = substitute_parameters(
        contract.requires.expr, contract.params, call.args,
        naming.EMPTY_ALIAS_ENV, None)
    if at_call is None:
        return head
    return f"{head}, which needs `{ast.format_expr(at_call)}`"
