"""The declared domains of the built-ins (#1480, #1978, #1502).

A built-in that cannot return a value for some arguments has a precondition,
whether or not its signature says so: `string_char_code(s, i)` has no byte
to read outside the string, `clamp` no interval when `lo > hi`, and
`string_repeat`, `string_pad_start`, `string_pad_end` and `array_range` no
heap for a result of 2^31 bytes or more (`vera.heap_layout`).

Each registry entry is that precondition, written as the Vera `requires` clause
the built-in would carry if it were declared in Vera, over its parameters
exactly as a user function's is.  It is written once, in the built-in's
record in `vera.builtins` (#735), and this module derives its table from the
records.  The one clause has two readers, as a user function's `requires`
does (DESIGN principle 5):

- the verifier obligates it at every call site through the same call-site
  precondition machinery a user callee's `requires` goes through (E501 when
  it may not hold, E532 when it cannot be checked statically), with the
  call's ACTUAL arguments substituted for the parameters before it is
  translated: the byte length of a string is modelled only for a literal
  (#802), so `string_length(@String.0)` over a bound term has no model, while
  `string_length("abc")` is exactly 3;
- code generation compiles the same clause at the call into the check that
  runs there (`WasmContext._lower_domain_call`): the arguments are evaluated
  once, in order, into locals, the clause is translated over those locals as
  a `requires` is over a function's parameters, and a false clause reports
  the precondition (`violation_message`) and traps, before the built-in's
  own translation reads the same locals.  The check is compiled whether or
  not the verifier proved the clause, as a user function's `requires` is,
  so the call site is where both the runtime check and its obligation are
  (`vera.smt.CallDischarge`), and a discharged domain is recorded too.

The clause's nodes are typed by the checker, once, from
`declaration_source` (`clause_types`), so code generation reads the types of
its operations as it reads a program's.

A built-in the standard library declares in Vera carries its precondition as
its declaration's own `requires` (spec §9.1.2), and its record declares no
domain.  `call_contract` is the one answer to "what does a call of this
built-in owe", for either kind, and the verifier obligates its clause at
every call.  Only where the check runs differs: a record's clause is
compiled at the call, a library function's in the function it calls.
`contract_owed` asks the same of a call node, and answers for an effect
operation too (#1502).  One the library defines (`Random.random_int`) owes
the `requires` of the function that defines it; one a host implements
(`IO.exit`) owes the domain on its registry row
(`vera.builtins.HostImport.domain`), which is compiled at the call as a
built-in's record's is.  No name has both.

A built-in whose trap is a native instruction the verifier already obligates
under a kind of its own is NOT here: `float_to_int` (and `floor`, `ceil`,
`round`, the same `i64.trunc_f64_s` after a rounding step) carry the
`float_to_int_domain` obligation (#807), which decides a concrete argument
exactly and leaves a symbolic one to the trap, because the solver's reasoning
across the float/integer boundary is not reliable (spec §6.4.3).
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass, field
from functools import lru_cache

from vera import ast
from vera.builtins import BUILTINS, HOST_IMPORTS, BuiltinSpec, Prelude
from vera.naming import EMPTY_ALIAS_ENV, AliasEnv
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
    #: The trap kind a call outside the domain reports.
    kind: str
    #: The parameters' types, as the checker holds them.
    types: tuple[Type, ...]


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
        kind=spec.domain.kind,
        types=spec.signature.params,
    )


@lru_cache(maxsize=1)
def builtin_domains() -> tuple[BuiltinDomain, ...]:
    """Every built-in with a declared domain: the records that carry one.
    Read when first asked, not when this module is imported: reading every
    record builds the library's records, which parses the library, and a
    command that compiles no program needs none of it."""
    return tuple(_domain(spec) for spec in BUILTINS.values()
                 if spec.domain is not None)


@lru_cache(maxsize=1)
def builtin_domain_names() -> frozenset[str]:
    """The names alone, for the translator's per-call test."""
    return frozenset(d.name for d in builtin_domains())


@lru_cache(maxsize=1)
def operation_domains() -> Mapping[str, BuiltinDomain]:
    """Every effect operation a host implements whose registry row declares
    a domain, by the name a call writes (``IO.exit``).  The clause is the
    row's (`vera.builtins.HostImport.domain`) and the parameters are the
    operation's own signature, which the checker reads too."""
    from vera.environment import TypeEnv

    effects = TypeEnv().effects
    out: dict[str, BuiltinDomain] = {}
    for row in HOST_IMPORTS:
        if row.domain is None:
            continue
        effect, _, op = row.serves.partition(".")
        info = effects[effect].operations[op]
        out[row.serves] = BuiltinDomain(
            name=row.serves,
            params=", ".join(f"@{_written(t)}" for t in info.param_types),
            result=f"@{_written(info.return_type)}",
            requires=row.domain.requires,
            kind=row.domain.kind,
            types=info.param_types,
        )
    return out


def call_name(call: ast.FnCall | ast.QualifiedCall) -> str:
    """The name a domain is declared under for *call*: a built-in's, or an
    operation's with its effect (``IO.exit``)."""
    if isinstance(call, ast.QualifiedCall):
        return f"{call.qualifier}.{call.name}"
    return call.name


def declares_domain(name: str) -> bool:
    """Whether *name*, a built-in's or a qualified operation's, has a domain
    in the registry."""
    return name in builtin_domain_names() or name in operation_domains()


@dataclass(frozen=True)
class CallContract:
    """The clause a call of a built-in owes: the pieces a call-site check
    needs."""

    params: tuple[ast.TypeExpr, ...]
    requires: ast.Requires
    #: The declaration's type variables, and the type aliases its text is
    #: read in: none of either for a record's clause.
    forall_vars: tuple[str, ...] | None = None
    aliases: AliasEnv = EMPTY_ALIAS_ENV


@dataclass(frozen=True)
class DomainContract(CallContract):
    """A record's domain, parsed: the clause code generation compiles at
    the call."""

    domain: BuiltinDomain = field(kw_only=True)
    #: The declaration the clause was parsed from, which the checker types
    #: (`clause_types`).
    program: ast.Program = field(kw_only=True)


def declaration_source(domain: BuiltinDomain) -> str:
    """The built-in's domain written as a Vera declaration.

    Only the parameters and the `requires` are read back; the rest is there
    so the text parses and checks as a function declaration.  The function
    is named `domain_of_<name>`, a name of its own, since a declaration may
    not take a built-in's (E151); an operation's `.` is written `_` in it.
    """
    return (
        f"private fn domain_of_{domain.name.replace('.', '_')}({domain.params} -> @Unit)\n"
        f"  requires({domain.requires})\n"
        f"  ensures(true)\n"
        f"  effects(pure)\n"
        f"{{\n  ()\n}}\n"
    )


@lru_cache(maxsize=None)
def domain_contract(name: str) -> DomainContract | None:
    """The parsed domain of *name*, a built-in or a qualified operation
    (``IO.exit``), or None if it declares none.

    Read from the registry when first asked, so the verifier and code
    generation both read the clause the record holds.
    """
    spec = BUILTINS.get(name)
    if spec is not None and spec.domain is not None:
        domain = _domain(spec)
    elif (declared := operation_domains().get(name)) is not None:
        domain = declared
    else:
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
    return DomainContract(fn.params, requires, domain=domain, program=program)


@lru_cache(maxsize=None)
def call_contract(name: str) -> CallContract | None:
    """The clause a call of built-in *name* owes: its record's domain, or
    its library declaration's own `requires`.  None for a built-in that owes
    nothing (`requires(true)` included) and for a name no built-in has.

    A library function writes its precondition as one clause, `&&` joining
    its parts: a second would be a second obligation at the call, which the
    records of a call do not tell apart from the first."""
    spec = BUILTINS.get(name)
    if spec is None:
        return None
    if not isinstance(spec.lowering, Prelude):
        return domain_contract(name)
    return _library_contract(name)


def contract_owed(call: ast.Expr) -> CallContract | None:
    """The clause *call* owes as a call of a built-in: a bare call's by the
    built-in's name (:func:`call_contract`), and a qualified call's by who
    performs the operation.  One the library defines owes the `requires` of
    the function that defines it (:func:`vera.prelude.library_operations`);
    one a host implements owes its registry row's domain
    (:func:`operation_domains`).  None for any other call."""
    if isinstance(call, ast.FnCall):
        return call_contract(call.name)
    if isinstance(call, ast.QualifiedCall):
        from vera.prelude import library_operations

        definition = library_operations().get((call.qualifier, call.name))
        if definition is not None:
            return _library_contract(definition)
        return domain_contract(call_name(call))
    return None


@lru_cache(maxsize=None)
def _library_contract(name: str) -> CallContract | None:
    """The clause of the library function *name*'s own `requires`, or None
    where it writes none but `requires(true)`."""
    from vera.prelude import library_declaration

    decl, aliases = library_declaration(name)
    clauses = [
        c for c in decl.contracts if isinstance(c, ast.Requires)
        and not (isinstance(c.expr, ast.BoolLit) and c.expr.value)]
    if len(clauses) > 1:
        raise ValueError(
            f"library function {name!r} writes its precondition in"
            " more than one `requires`")
    return CallContract(
        decl.params, clauses[0], decl.forall_vars, aliases,
    ) if clauses else None


@lru_cache(maxsize=None)
def clause_calls(name: str) -> tuple[str, ...]:
    """The functions the clause of *name* calls (a built-in, or a qualified
    operation), by name, in the order the clause writes them; none where
    *name* declares no domain.

    A clause that calls a library function (`string_is_char_boundary`,
    #509) compiles to a call of it at every call of the built-in, so a
    program that calls the built-in reaches the function as it would by
    calling it (`vera.typed`)."""
    if not declares_domain(name):
        return ()
    contract = domain_contract(name)
    if contract is None:  # pragma: no cover — the names are the records'
        return ()
    from vera.fold import walk

    return tuple(dict.fromkeys(
        node.name for node in walk(contract.requires.expr)
        if isinstance(node, ast.FnCall)))


@lru_cache(maxsize=None)
def clause_types(name: str) -> Mapping[int, Type]:
    """The checker's type of every node of built-in *name*'s clause, by
    the node's identity: what code generation reads the clause's operations
    by when it compiles the clause at a call.

    The declaration is checked as a program is; a clause that does not
    check is a defect in the record, refused here rather than compiled.
    """
    contract = domain_contract(name)
    if contract is None:  # pragma: no cover — the caller's filter
        raise ValueError(f"{name} declares no domain")
    from vera.checker import typecheck_with_artifacts

    source = declaration_source(contract.domain)
    errors, artifacts = typecheck_with_artifacts(contract.program, source)
    if errors:  # pragma: no cover — a record's clause that does not check
        raise ValueError(
            f"the domain of {name} does not check: "
            + "; ".join(e.description for e in errors))
    from vera.fold import walk

    types = artifacts.node_semantic_types
    return {node.node_id: types[node.node_id]
            for node in walk(contract.requires.expr)
            if node.node_id is not None and node.node_id in types}


def violation_message(call: ast.FnCall | ast.QualifiedCall, line: str) -> str:
    """The run-time message of a failed domain check at *call* (#1978).

    A built-in's domain is its declared `requires`, so a failed check reads
    as a failed precondition does (`codegen/contracts.py`'s
    `_format_contract_message`): the built-in's signature and the clause,
    then the call and what the clause asks of its arguments there.  *line*
    is the call's `` (line N)``, or empty.
    """
    contract = domain_contract(call_name(call))
    if contract is None:  # pragma: no cover — the caller's filter
        raise ValueError(f"{call_name(call)} declares no domain")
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
