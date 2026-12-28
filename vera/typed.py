"""The typed program: every type derived once (#1679, ROADMAP Stage 26).

The checker types every node of the entry file, of each module the program
reaches and of the prelude, and records each generic call's instantiation,
the type arguments it inferred there.  Those records are keyed by a node's
identity (:attr:`vera.ast.Node.node_id`), not its span: a span cannot tell a
clone's node from its template's or from another clone's.

From them this pass derives, once, the set of instances the program needs:
each generic call in a body that is not generic fixes an instance, and each
generic call inside an instance's template fixes another, its recorded type
arguments read under the instance's substitution, transitively.  The
verifier and code generation read this one set.

It derives, in the same walk, which of the library's functions the program
reaches (spec section 9.1.2): the program's own declarations and the
instances it needs are the roots, a call bound to a library function
reaches it, and a reached library function's body reaches what it calls.
A library function nobody reaches is not in the compiled module, and a
generic call in its body fixes no instance (:attr:`TypedProgram.library`).
"""

from __future__ import annotations

from collections.abc import Container, Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass, field, fields
from typing import TYPE_CHECKING, Any

from vera import ast
from vera.builtin_domains import call_name, clause_calls
from vera.errors import span_bounds, span_text
from vera.abilities import SHOWN_BY
from vera.naming import (
    alias_env_from_program,
    declared_adt_name,
    with_type_params,
)
from vera.prelude import HOST_CALLED, library_operations
from vera.types import (
    AdtType,
    FunctionType,
    PrimitiveType,
    RefinedType,
    Type,
    TypeVar,
    UnknownType,
    base_type,
    fresh_typevar_origin,
    strip_builtin_typevar_marker,
    structural_type_key,
    substitute,
)

if TYPE_CHECKING:
    from vera.abilities import Keyed
    from vera.binding import Binding, Linked
    from vera.checker.core import CheckArtifacts
    from vera.environment import TypeEnv
    from vera.errors import Diagnostic
    from vera.resolver import ResolvedModule


@dataclass(frozen=True)
class Instantiation:
    """A generic call's instantiation, as the checker inferred it.

    *callee* is the link name of the generic declaration the call binds to
    (:attr:`vera.binding.DeclId.link_name`), *forall_vars* the callee's type
    variables in its declared order, and *mapping* the type each variable
    the call fixed is instantiated at.  A type in *mapping* can name a type
    variable of the function the call is written in, which an instantiation
    of that function binds."""

    callee: str
    forall_vars: tuple[str, ...]
    mapping: Mapping[str, Type]


#: The type a variable no argument fixes is instantiated at: a type with a
#: runtime representation, whose clone's code is the same whatever it is
#: named, since nothing in the generic reads a value of it.
PHANTOM_TYPE: Type = PrimitiveType("Bool")


def type_arg_name(ty: Type) -> str:
    """The canonical name of the type argument *ty*, as a clone's name and
    its substitution spell it: a refinement by its base, an alias already
    resolved (the checker's types hold none), a variable left unbound by
    the phantom type (:data:`PHANTOM_TYPE`)."""
    if isinstance(ty, RefinedType):
        return type_arg_name(ty.base)
    if isinstance(ty, PrimitiveType):
        return ty.name
    if isinstance(ty, AdtType):
        if not ty.type_args:
            return ty.name
        return f"{ty.name}<{', '.join(type_arg_name(a) for a in ty.type_args)}>"
    if isinstance(ty, FunctionType):
        params = ", ".join(type_arg_name(p) for p in ty.params)
        return f"fn({params} -> {type_arg_name(ty.return_type)})"
    return type_arg_name(PHANTOM_TYPE)


def argument_key(ty: Type, whole: bool) -> str:
    """What tells an instance at the type argument *ty* from another, for a
    variable that reaches a cell (:attr:`Template.cell_vars`) where *whole*:
    the one answer :func:`derive_instances` finds an instance by and E139
    finds a larger one by (:meth:`_Flow.grows`).

    The whole type's key is the one :func:`vera.naming.family_name` names a
    cell by; any other is the type as a clone's text spells it."""
    return structural_type_key(ty) if whole else type_arg_name(ground(ty))


# =====================================================================
# The templates: every generic declaration, and the calls in its scope
# =====================================================================


@dataclass
class Template:
    """A generic declaration of the linked program, under its link name.

    *ancestor* is the link name of the nearest generic declaration it is a
    ``where`` helper of: an instance of it exists only under an instance of
    that one, whose substitution its body reads too.  ``None`` for a
    top-level generic and for a generic helper of functions that are not
    generic, each of which is instantiated on its own.  *calls* are the
    recorded generic calls in its scope: its body, its contracts and its
    signature, and those of the ``where`` helpers in it that are not
    generic; a generic helper's calls are the helper's own."""

    decl: ast.FnDecl
    origin: tuple[str, ...] | None
    ancestor: str | None
    calls: list[ast.Node] = field(default_factory=list)
    #: The library functions that are not generic a call in its scope is
    #: bound to, by name (:func:`derive_instances`).
    library: list[str] = field(default_factory=list)
    #: The type declarations a type in its scope names (:class:`_Scope`).
    types: list[str] = field(default_factory=list)
    #: Its type variables that reach a cell: a ``State`` or ``Exn`` in it, a
    #: ``where`` helper's included, is of the variable, or a call in its
    #: scope instantiates a variable that reaches one at a type that holds
    #: it (:func:`_reach_cells`).  Its instances are then as many as the
    #: cells they reach, so they are told apart by the whole type argument
    #: (:func:`argument_key`).
    cell_vars: set[str] = field(default_factory=set)


@dataclass
class _Scope:
    """What one declaration references: its recorded generic calls, the
    library functions that are not generic its calls are bound to, and the
    type declarations (an alias, a data type, an effect) a type written in
    it names, whose own types and predicates are lowered wherever the type
    is (a refinement's guard, a constructor's field, an operation's
    parameter)."""

    calls: list[ast.Node] = field(default_factory=list)
    library: list[str] = field(default_factory=list)
    types: list[str] = field(default_factory=list)


def _calls_in(node: object, into: _Scope | Template,
              recorded: Mapping[int, Instantiation],
              library: Container[str],
              types: Container[str] = ()) -> None:
    """Append each recorded generic call under *node* to *into*, each
    library function a call under it is bound to, and each type
    declaration a type under it names, a declaration's ``where`` helpers
    left out (each is a scope of its own or a part of its parent's, which
    :func:`_index` walks).  *node* is linked, so a call names the link name
    of the declaration the resolver pass bound it to, which is unique
    across the program (:class:`vera.binding.DeclId`): a call of a name in
    *library*, the link names of the library's functions that are not
    generic, is bound to that function, and a type or effect named by a
    name in *types* is that declaration."""
    # An `assume` is taken on trust and never evaluated (spec section
    # 6.2.6), so a library function or a type named only inside one is not
    # lowered; a generic call in one still fixes its instance, which the
    # verifier reads.
    stack: list[tuple[object, bool]] = [(node, True)]
    while stack:
        item, lowered = stack.pop()
        if isinstance(item, ast.Node):
            if isinstance(item, ast.AssumeExpr):
                lowered = False
            if isinstance(item, (ast.FnCall, ast.ModuleCall)):
                if item.node_id in recorded:
                    into.calls.append(item)
                elif lowered and item.name in library:
                    into.library.append(item.name)
                if lowered and isinstance(item, ast.FnCall):
                    # A built-in's declared domain is compiled at its call
                    # (`vera.builtin_domains`), so a library function the
                    # clause calls is reached where the built-in is.
                    into.library.extend(
                        callee for callee in clause_calls(item.name)
                        if callee in library)
                    if item.name == "show":
                        # `show` calls the function that writes a type of
                        # the library's, wherever the value shown holds one.
                        into.library.extend(
                            fn for fn in SHOWN_BY.values() if fn in library)
            elif lowered and isinstance(item, ast.QualifiedCall):
                # An operation the library defines is a call of the function
                # that defines it (spec 9.1.2): `IO.read_file` reaches
                # `io_read_file`.
                definition = library_operations().get(
                    (item.qualifier, item.name))
                if definition is not None and definition in library:
                    into.library.append(definition)
                # As a built-in's domain's, above.
                into.library.extend(
                    callee for callee in clause_calls(call_name(item))
                    if callee in library)
            elif (lowered and isinstance(item, ast.NamedType)
                    and item.name in types):
                into.types.append(item.name)
            for f in fields(item):
                if f.name in ("span", "where_fns") or f.metadata.get("identity"):
                    continue
                stack.append((getattr(item, f.name), lowered))
        elif isinstance(item, tuple):
            stack.extend((part, lowered) for part in reversed(item))


def _cell_vars(decl: ast.FnDecl) -> set[str]:
    """The type variables of *decl* it names a cell of
    (:attr:`Template.cell_vars`)."""
    variables = frozenset(decl.forall_vars or ())
    return {part.name for node in _walk(decl) for te in _cell_args(node)
            for part in _walk(te)
            if isinstance(part, ast.NamedType) and part.name in variables}


def _cell_args(node: ast.Node) -> tuple[ast.TypeExpr, ...]:
    """The type argument of *node* where it is a ``State<T>`` or an
    ``Exn<T>``, wherever one is written: an effect row, a handler, a
    contract's ``old`` or ``new``."""
    if isinstance(node, ast.EffectRef) and node.name in ("State", "Exn"):
        return node.type_args or ()
    return ()


def _index(decl: ast.FnDecl, origin: tuple[str, ...] | None,
           ancestor: str | None, scope: _Scope | Template,
           templates: dict[str, Template],
           recorded: Mapping[int, Instantiation],
           library: Container[str], types: Container[str] = ()) -> None:
    """Index *decl* and its ``where`` helpers: a generic one as a template
    whose scope its calls join, any other into the enclosing *scope*."""
    own: _Scope | Template = scope
    inner: str | None = ancestor
    if decl.forall_vars:
        template = Template(decl, origin, ancestor,
                            cell_vars=_cell_vars(decl))
        templates[decl.name] = template
        own, inner = template, decl.name
    _calls_in(replace_where(decl), own, recorded, library, types)
    for helper in decl.where_fns or ():
        _index(helper, origin, inner, own, templates, recorded, library,
               types)


#: The declarations a type can name, whose text is lowered where the type
#: is: an alias's type (a refinement's predicate), a data type's
#: constructor fields.  A data type's ``invariant`` is not lowered, and is
#: not walked; nor is a user effect's operation, whose handler is refused
#: (E340).
_TypeDecl = ast.TypeAliasDecl | ast.DataDecl


def _type_parts(decl: _TypeDecl) -> object:
    """The parts of *decl* code generation can lower where its name is
    written."""
    if isinstance(decl, ast.TypeAliasDecl):
        return decl.type_expr
    return decl.constructors


def replace_where(decl: ast.FnDecl) -> ast.FnDecl:
    """*decl* without its ``where`` helpers, for a walk of its own scope."""
    from dataclasses import replace
    return replace(decl, where_fns=None) if decl.where_fns else decl


def _programs(
    linked_program: ast.Program,
    modules: Sequence[tuple[tuple[str, ...], ast.Program]],
) -> Iterator[tuple[tuple[str, ...] | None, ast.FnDecl]]:
    """Every top-level function of the linked program and its modules, with
    the path of the module that declares it (``None`` for the entry
    file)."""
    for tld in linked_program.declarations:
        if isinstance(tld.decl, ast.FnDecl):
            yield None, tld.decl
    for path, program in modules:
        for tld in program.declarations:
            if isinstance(tld.decl, ast.FnDecl):
                yield path, tld.decl


# =====================================================================
# The instances
# =====================================================================


@dataclass(eq=False)
class Instance:
    """One instantiation of a generic declaration the program needs.

    *key* is the declaration's link name and *args* the names its type
    arguments are told apart by, in its declared order: *spelled*, and for a
    variable that reaches a cell (:attr:`Template.cell_vars`) the key the
    cell has (:func:`argument_key`).
    *spelled* is each argument as the clone's text spells it
    (:func:`type_arg_name`).  A ``where`` helper of a generic declaration
    is instantiated under an instance of that one, its *parent*.  *sigma* is the substitution its body is read under: its own
    variables and its ancestors', by the names the checker's types give
    them.  *whole* is that substitution with each refinement kept
    (:func:`whole_type`), which a cell is named by
    (:attr:`TypedProgram.cells`)."""

    key: str
    args: tuple[str, ...]
    parent: Instance | None
    origin: tuple[str, ...] | None
    spelled: tuple[str, ...]
    whole: dict[str, Type]
    sigma: dict[str, Type]
    #: The instance each recorded call in the instance's scope calls, by
    #: the call's identity in the template.
    calls: dict[int, Instance] = field(default_factory=dict)
    #: The clone: the template under *sigma*, named :attr:`name`, every node
    #: its own (:func:`build`).
    clone: ast.FnDecl | None = None

    @property
    def ident(self) -> tuple[object, ...]:
        """The instance's identity: its key, its arguments, its parent's."""
        return (self.key, self.args,
                self.parent.ident if self.parent is not None else None)

    def compiled_nodes(self) -> Iterator[ast.Node]:
        """Every node of the clone this instance compiles: the clone's own
        and its ``where`` helpers', a generic helper's left out, since the
        helper's instances compile it."""
        assert self.clone is not None  # noqa: S101
        stack: list[object] = [self.clone]
        while stack:
            item = stack.pop()
            if isinstance(item, ast.Node):
                yield item
                for f in fields(item):
                    if f.name == "span" or f.metadata.get("identity"):
                        continue
                    value = getattr(item, f.name)
                    if f.name == "where_fns" and value:
                        value = tuple(h for h in value if not h.forall_vars)
                    stack.append(value)
            elif isinstance(item, tuple):
                stack.extend(item)

    @property
    def name(self) -> str:
        """The clone's name: the declaration's link name and its arguments,
        for a helper of a generic under its parent clone's name, as code
        generation names the helper it hoists out of that clone."""
        from vera.monomorphize import Monomorphizer
        base = self.key
        if self.parent is not None:
            # The helper's link name is its generic ancestor's key and the
            # chain of helpers down to it (`f$where$g$where$h`), and code
            # generation hoists it under the parent clone along that chain.
            assert self.key.startswith(self.parent.key + "$where$")  # noqa: S101
            base = self.parent.name + self.key[len(self.parent.key):]
        return Monomorphizer._mangle_fn_name(base, self.args)


class UnknownInstantiation(Exception):
    """A recorded instantiation holds an unknown type.  The check makes an
    unknown in an argument's type a hole, never a binding, so one here is a
    compiler defect, and no instance is built at it (PR #1791 review)."""


def ground(ty: Type) -> Type:
    """*ty* as an instance is built at it: a refinement by its base, and a
    type variable left unbound -- a hole no argument fixed -- by
    :data:`PHANTOM_TYPE`.  An unknown is refused
    (:class:`UnknownInstantiation`): it is a type the check could not
    infer, which no instance can be built at."""
    if isinstance(ty, RefinedType):
        return ground(ty.base)
    if isinstance(ty, AdtType):
        return AdtType(ty.name, tuple(ground(a) for a in ty.type_args))
    if isinstance(ty, FunctionType):
        return FunctionType(tuple(ground(p) for p in ty.params),
                            ground(ty.return_type), ty.effect)
    if isinstance(ty, PrimitiveType):
        return ty
    if isinstance(ty, UnknownType):
        raise UnknownInstantiation(
            "a recorded instantiation holds an unknown type")
    return PHANTOM_TYPE


def whole_type(ty: Type, whole: Mapping[str, Type]) -> Type:
    """*ty* under the substitution *whole*, its refinements kept and its
    holes filled as :func:`ground` fills them: the type the checker holds a
    cell at, where :func:`ground` gives the one a value is held at."""
    def fill(ty: Type) -> Type:
        if isinstance(ty, RefinedType):
            return RefinedType(fill(ty.base), ty.predicate)
        if isinstance(ty, AdtType):
            return AdtType(ty.name, tuple(fill(a) for a in ty.type_args))
        if isinstance(ty, FunctionType):
            return FunctionType(tuple(fill(p) for p in ty.params),
                                fill(ty.return_type), ty.effect)
        return ground(ty)
    return fill(substitute(ty, dict(whole)))


def _recorded_names(template: Template,
                    record: Instantiation) -> dict[str, str]:
    """Each of *template*'s variables by the name *record* gives it.

    A record names the variables as the callee's signature does, which for
    a prelude function is the built-in registry's (``T#b``): unmarked, they
    are the declaration's names, and where they are not they are taken by
    position, the order both declare them in."""
    decl_vars = template.decl.forall_vars or ()
    unmarked = [strip_builtin_typevar_marker(v) for v in record.forall_vars]
    if set(unmarked) == set(decl_vars):
        return dict(zip(unmarked, record.forall_vars))
    return dict(zip(decl_vars, record.forall_vars))


def _own_args(template: Template, record: Instantiation,
              whole: Mapping[str, Type]) -> list[Type]:
    """The whole type arguments *record* fixes for *template*'s variables,
    read under *whole*, in the declaration's order.  A variable no argument
    fixes is instantiated at :data:`PHANTOM_TYPE`."""
    recorded_as = _recorded_names(template, record)
    types: list[Type] = []
    for var in template.decl.forall_vars or ():
        ty = record.mapping.get(recorded_as.get(var, ""))
        types.append(PHANTOM_TYPE if ty is None
                     else whole_type(ty, whole))
    return types


# =====================================================================
# Instances that grow without bound (E139)
# =====================================================================
#
# Each recorded call in a template's scope instantiates its callee's
# variables at types over the caller's.  A variable flows from the caller's
# variable each type holds to the callee's, and the flow GROWS where the
# instance at the type is not the instance at the variable itself
# (`argument_key`): at `Option<T>` for `T`, and, for a variable that reaches
# a cell, at a refinement of `T`.  A cycle of
# flows through a growing one needs, for every instance, an instance at a
# larger type, so the instances never end; a program holding one is
# refused at check, at each growing call of the cycle, before any instance
# is derived.  The rule is the one ECMA-335 states for generic expansion
# (II.9.2), and the one spec section 2.4 states for a data declaration's
# recursion (E129).


@dataclass(frozen=True)
class _Flow:
    """The call *call*, in the scope of the template *caller*, instantiates
    the variable ``target[1]`` of the template ``target[0]`` at the type
    *at*, which holds the variable ``source[1]`` the template ``source[0]``
    declares."""

    source: tuple[str, str]
    target: tuple[str, str]
    at: Type
    call: ast.Node
    caller: str
    record: Instantiation

    def grows(self, whole: bool) -> bool:
        """Whether the instance at the type is another than the one at the
        variable, each by :func:`argument_key` with *whole*."""
        return (argument_key(self.at, whole)
                != argument_key(TypeVar(self.source[1]), whole))


def _variables_in(ty: Type) -> Iterator[str]:
    if isinstance(ty, TypeVar):
        yield ty.name
    elif isinstance(ty, RefinedType):
        yield from _variables_in(ty.base)
    elif isinstance(ty, AdtType):
        for arg in ty.type_args:
            yield from _variables_in(arg)
    elif isinstance(ty, FunctionType):
        for param in ty.params:
            yield from _variables_in(param)
        yield from _variables_in(ty.return_type)


def _declarers(templates: Mapping[str, Template],
               key: str) -> dict[str, str]:
    """Each type variable in scope in the template *key*, by the key of the
    template that declares it: its own, then its ancestors'."""
    found: dict[str, str] = {}
    template = templates.get(key)
    while template is not None:
        for var in template.decl.forall_vars or ():
            found.setdefault(var, template.decl.name)
        template = (templates.get(template.ancestor)
                    if template.ancestor is not None else None)
    return found


def _flows(templates: Mapping[str, Template],
           recorded: Mapping[int, Instantiation]) -> list[_Flow]:
    flows: list[_Flow] = []
    for key, template in templates.items():
        declarers = _declarers(templates, key)
        for call in template.calls:
            record = recorded[call.node_id]  # type: ignore[index]
            callee = templates.get(record.callee)
            if callee is None:
                continue
            names = _recorded_names(callee, record)
            for var in callee.decl.forall_vars or ():
                ty = record.mapping.get(names.get(var, ""))
                if ty is None:
                    continue
                for used in dict.fromkeys(_variables_in(ty)):
                    owner = declarers.get(used)
                    if owner is None:
                        continue  # a hole: a variable no argument fixed
                    flows.append(_Flow((owner, used), (record.callee, var),
                                       ty, call, key, record))
    return flows


def _components(flows: Sequence[_Flow]) -> dict[tuple[str, str], int]:
    """The strongly connected component of each variable the flows join
    (Tarjan's algorithm, iteratively)."""
    successors: dict[tuple[str, str], list[tuple[str, str]]] = {}
    for flow in flows:
        successors.setdefault(flow.source, []).append(flow.target)
        successors.setdefault(flow.target, [])
    index: dict[tuple[str, str], int] = {}
    low: dict[tuple[str, str], int] = {}
    component: dict[tuple[str, str], int] = {}
    stack: list[tuple[str, str]] = []
    on_stack: set[tuple[str, str]] = set()
    for root in successors:
        if root in index:
            continue
        index[root] = low[root] = len(index)
        stack.append(root)
        on_stack.add(root)
        work = [(root, iter(successors[root]))]
        while work:
            node, pending = work[-1]
            for nxt in pending:
                if nxt not in index:
                    index[nxt] = low[nxt] = len(index)
                    stack.append(nxt)
                    on_stack.add(nxt)
                    work.append((nxt, iter(successors[nxt])))
                    break
                if nxt in on_stack:
                    low[node] = min(low[node], index[nxt])
            else:
                work.pop()
                if work:
                    parent = work[-1][0]
                    low[parent] = min(low[parent], low[node])
                if low[node] == index[node]:
                    number = len(set(component.values()))
                    while True:
                        member = stack.pop()
                        on_stack.discard(member)
                        component[member] = number
                        if member == node:
                            break
    return component


@dataclass(frozen=True)
class Growth:
    """A recorded call whose instances grow without bound: *flow* is its
    first growing flow, *cycle* the flows that lead from that flow's callee
    variable back to its caller's, the calls that close the cycle, and
    *grown* each of the call's growing flows inside a cycle."""

    flow: _Flow
    cycle: tuple[_Flow, ...]
    grown: tuple[_Flow, ...]


def _reach_cells(templates: Mapping[str, Template],
                 flows: Sequence[_Flow]) -> None:
    """Add to each template's :attr:`Template.cell_vars` its variables that
    flow to one that reaches a cell, to a fixpoint.

    An instance calls its callees at its own type arguments, so one that
    served two types would call the first's cell for both."""
    into: dict[tuple[str, str], list[tuple[str, str]]] = {}
    for flow in flows:
        into.setdefault(flow.target, []).append(flow.source)
    pending = [(key, var) for key, template in templates.items()
               for var in template.cell_vars]
    while pending:
        for key, var in into.get(pending.pop(), ()):
            if var not in templates[key].cell_vars:
                templates[key].cell_vars.add(var)
                pending.append((key, var))


def growing_calls(templates: Mapping[str, Template],
                  flows: Sequence[_Flow]) -> list[Growth]:
    """Each recorded call in a template's scope that grows a cycle of
    instantiations, once, in the order the templates and their calls are
    reached.  The variables of a cycle all reach a cell or none does
    (:func:`_reach_cells`), so one key names every instance of it."""
    component = _components(flows)
    by_source: dict[tuple[str, str], list[_Flow]] = {}
    for flow in flows:
        by_source.setdefault(flow.source, []).append(flow)
    at_call: dict[int, list[_Flow]] = {}
    for flow in flows:
        key, var = flow.target
        if (component[flow.source] == component[flow.target]
                and flow.grows(var in templates[key].cell_vars)):
            at_call.setdefault(id(flow.call), []).append(flow)
    return [Growth(grown[0], _path_back(grown[0], by_source, component),
                   tuple(grown)) for grown in at_call.values()]


def _path_back(flow: _Flow,
               by_source: Mapping[tuple[str, str], list[_Flow]],
               component: Mapping[tuple[str, str], int]) -> tuple[_Flow, ...]:
    """The shortest run of flows from *flow*'s target back to its source,
    inside their component."""
    goal, number = flow.source, component[flow.source]
    paths: dict[tuple[str, str], tuple[_Flow, ...]] = {flow.target: ()}
    queue = [flow.target]
    while queue and goal not in paths:
        node = queue.pop(0)
        for nxt in by_source.get(node, ()):
            if component[nxt.target] == number and nxt.target not in paths:
                paths[nxt.target] = (*paths[node], nxt)
                queue.append(nxt.target)
    return paths.get(goal, ())


@dataclass(frozen=True)
class Handler:
    """The program's public ``handle``, and whether a host can serve it: the
    one place that decides it (spec section 9.5.6).

    :func:`find_handler` makes it once, from the linked program.  The
    library functions the module holds and exports for a host follow it
    (:func:`derive_checked`), and so does what serves the module:
    ``CompileResult.handler`` carries it to ``validate_handler``
    (``vera/runtime/server.py``), which ``vera serve`` and the wasi:http
    component ask.

    The positions are read as Vera types, since the lowered ABI cannot tell
    a ``Request`` from any other ``i32`` (#1442).  Each is the name of the
    data type written there, or ``None`` for a type that is not one.  The
    name is enough: a program cannot declare a ``Request`` or a ``Response``
    of its own (E158).  Type parameters are no fault, as section 9.5.6 asks
    nothing of them."""

    params: tuple[str | None, ...]
    returns: str | None

    @property
    def faults(self) -> tuple[str, ...]:
        """Why no host can serve it, a clause for each position that is
        wrong: empty for a handler."""
        found: list[str] = []
        if len(self.params) != 1:
            found.append(f"it takes {len(self.params)} parameter(s), "
                         "not exactly one @Request")
        elif self.params[0] != "Request":
            found.append(_not_the_type(
                "its parameter is", self.params[0], "Request"))
        if self.returns != "Response":
            found.append(_not_the_type("it returns", self.returns, "Response"))
        return tuple(found)


def _not_the_type(position: str, actual: str | None, want: str) -> str:
    if actual is None:
        return f"{position} not a data type, so it cannot be @{want}"
    return f"{position} @{actual}, not the prelude @{want}"


def find_handler(program: ast.Program) -> Handler | None:
    """The :class:`Handler` of the linked *program*, or ``None`` where it
    declares no public ``handle``."""
    for tld in program.declarations:
        decl = tld.decl
        if (isinstance(decl, ast.FnDecl) and decl.name == "handle"
                and tld.visibility == "public"):
            env = with_type_params(
                alias_env_from_program(program), decl.forall_vars or ())
            return Handler(
                tuple(declared_adt_name(param, env) for param in decl.params),
                declared_adt_name(decl.return_type, env))
    return None


def derive_instances(
    linked_program: ast.Program,
    modules: Sequence[tuple[tuple[str, ...], ast.Program]],
    prelude: Sequence[ast.TopLevelDecl],
    recorded: Mapping[int, Instantiation],
    handler: Handler | None,
) -> tuple[dict[str, Template], list[Instance], dict[int, Instance],
           list[Growth], frozenset[str]]:
    """The templates of the linked program, the instances it needs, in the
    order they are reached, the instance each recorded call in a body that
    is not generic calls, the calls whose instances grow without bound
    (E139), in a program with one of which no instance is derived, and the
    library functions the program reaches.

    Each recorded call in a body that is not generic fixes an instance at
    its recorded arguments; each recorded call in an instance's scope fixes
    one at its recorded arguments read under the instance's substitution,
    under the instance of the callee's generic ancestor the chain holds.

    Which library functions the module holds is a question about what code
    generation lowers, and it lowers every declaration of the program and
    its modules, each where its own text says: a body, its contracts, its
    signature's guards, a template at its erased types (a public one is
    exported), and, wherever a type is written, the declaration the type
    names (an alias's refinement predicate, a data type's constructor
    fields, an effect's operations), transitively.  So the walk follows
    references, not code generation's positions: the roots are the
    program's own declarations and its modules', templates included, each
    walked whole; a call *bound* to a library function that is not generic
    reaches it, a type name reaches its declaration, and a reached
    declaration's text reaches what it names in turn.  A handler's host
    calls two of the library's functions (``HOST_CALLED``), so a program
    whose *handler* a host can serve reaches them.  A generic library
    function is reached through its instances.  A library body nobody
    reaches seeds no instance.  The library functions reached are its
    functions that are not generic and the generic ones with an instance
    (spec section 9.1.2)."""
    library_fns = [tld.decl for tld in prelude
                   if isinstance(tld.decl, ast.FnDecl)]
    library = frozenset(decl.name for decl in library_fns
                        if not decl.forall_vars)
    type_decls: dict[str, _TypeDecl] = {}
    for tld in (*prelude, *linked_program.declarations,
                *(t for _path, program in modules
                  for t in program.declarations)):
        if isinstance(tld.decl, (ast.TypeAliasDecl, ast.DataDecl)):
            type_decls.setdefault(tld.decl.name, tld.decl)
    templates: dict[str, Template] = {}
    # The library's scopes first, in the order the prelude declares them,
    # then the program's: the order the instances are reached in.
    library_scopes: dict[str, _Scope] = {}
    for decl in library_fns:
        library_scopes[decl.name] = _Scope()
        _index(decl, None, None, library_scopes[decl.name], templates,
               recorded, library, type_decls)
    library_templates = set(templates)
    program_scope = _Scope()
    for origin, decl in _programs(linked_program, modules):
        _index(decl, origin, None, program_scope, templates, recorded,
               library, type_decls)
    # A template of the program's is lowered at its erased types whether or
    # not an instance needs it, so what it names is reached; its generic
    # calls fix no instance, their types being its own variables.
    for key, template in templates.items():
        if key not in library_templates:
            program_scope.library.extend(template.library)
            program_scope.types.extend(template.types)
    if handler is not None and not handler.faults:
        program_scope.library.extend(HOST_CALLED)
    type_scopes: dict[str, _Scope] = {}
    for name, tdecl in type_decls.items():
        type_scopes[name] = _Scope()
        _calls_in(_type_parts(tdecl), type_scopes[name], recorded, library,
                  type_decls)

    flows = _flows(templates, recorded)
    _reach_cells(templates, flows)
    growing = growing_calls(templates, flows)
    if growing:
        # E139: the instances never end, so none is derived; the check
        # reports each growing call (`judge`).
        return templates, [], {}, growing, frozenset()

    def derive(held: set[str]) -> tuple[list[Instance], dict[int, Instance]]:
        """The instances the roots reach, the library functions *held*
        among them."""
        instances: list[Instance] = []
        by_ident: dict[tuple[object, ...], Instance] = {}
        seed_targets: dict[int, Instance] = {}

        def reach(call: ast.Node, within: Instance | None) -> Instance | None:
            record = recorded[call.node_id]  # type: ignore[index]
            template = templates.get(record.callee)
            if template is None:
                return None
            types = _own_args(template, record,
                              within.whole if within is not None else {})
            own = dict(zip(template.decl.forall_vars or (), types))
            parent: Instance | None = None
            if template.ancestor is not None:
                parent = within
                while parent is not None and parent.key != template.ancestor:
                    parent = parent.parent
                if parent is None:
                    return None
            spelled = tuple(type_arg_name(ground(t)) for t in types)
            args = tuple(argument_key(t, var in template.cell_vars)
                         for var, t in own.items())
            ident = (record.callee, args,
                     parent.ident if parent is not None else None)
            found = by_ident.get(ident)
            if found is None:
                whole = {**(parent.whole if parent is not None else {}),
                         **own}
                found = Instance(record.callee, args, parent, template.origin,
                                 spelled, whole,
                                 {v: ground(t) for v, t in whole.items()})
                by_ident[ident] = found
                instances.append(found)
            return found

        seeds = [call for name, scope in library_scopes.items()
                 if name in held for call in scope.calls]
        for call in (*seeds, *program_scope.calls):
            target = reach(call, None)
            if target is not None:
                seed_targets[call.node_id] = target  # type: ignore[index]
        done = 0
        while done < len(instances):
            inst = instances[done]
            done += 1
            for call in templates[inst.key].calls:
                target = reach(call, inst)
                if target is not None:
                    inst.calls[call.node_id] = target  # type: ignore[index]
        return instances, seed_targets

    # The library functions reached, to a fixpoint: a held function's body
    # and an instance's template can each call another, and an instance a
    # held body seeds can reach more.  The set only grows, bounded by the
    # library, so the loop ends.
    held: set[str] = set()
    while True:
        instances, seed_targets = derive(held)
        scopes: list[_Scope | Template] = [
            program_scope, *(templates[inst.key] for inst in instances)]
        found: set[str] = set()
        named: set[str] = set()
        while scopes:
            scope = scopes.pop()
            for callee in scope.library:
                if callee not in found:
                    found.add(callee)
                    scopes.append(library_scopes[callee])
            for type_name in scope.types:
                if type_name not in named:
                    named.add(type_name)
                    scopes.append(type_scopes[type_name])
        if found <= held:
            break
        held |= found
    reached = frozenset(
        decl.name for decl in library_fns
        if decl.name in held
        or any(inst.key == decl.name for inst in instances))
    return templates, instances, seed_targets, growing, reached


# =====================================================================
# The one link
# =====================================================================


def link_checked(program: ast.Program, modules: Sequence[ResolvedModule],
                 binding: Binding | None,
                 prelude: Sequence[ast.TopLevelDecl],
                 prelude_source: str) -> Linked:
    """The linked program (:class:`vera.binding.Linked`) of a checked
    *program*, from the binding its check bound and the prelude
    declarations that binding covers, so the nodes the checker typed are the
    nodes the verifier and code generation read."""
    from dataclasses import replace

    from vera.binding import PRELUDE, DeclId, Linked, _link_fn, link

    assert binding is not None  # every check binds  # noqa: S101
    linked_program, linked_modules = link(program, modules, binding)
    return Linked(
        program=linked_program,
        modules=linked_modules,
        prelude=tuple(
            replace(tld, decl=_link_fn(tld.decl, DeclId(PRELUDE, tld.decl.name),
                                       binding.calls))
            if isinstance(tld.decl, ast.FnDecl) else tld
            for tld in prelude
        ),
        prelude_source=prelude_source,
        binding=binding,
    )


@dataclass
class Derivation:
    """A checked program linked once, with the generic declarations it
    holds and the instances it needs (:func:`derive_instances`): derived by
    its check (:func:`derive_checked`), which judges each instance there,
    and read by :func:`build`, which builds their clones."""

    linked: Linked
    templates: dict[str, Template]
    instances: list[Instance]
    #: The instance each recorded call in a body that is not generic calls.
    seed_targets: dict[int, Instance]
    #: The typed program :func:`build` built from this derivation.
    typed: TypedProgram | None = None
    #: The calls whose instances grow without bound (E139); when there is
    #: one, no instance is derived.
    growing: list[Growth] = field(default_factory=list)
    #: The library functions the program reaches (:func:`derive_instances`).
    library: frozenset[str] = frozenset()
    #: The program's ``handle`` (:func:`find_handler`).
    handler: Handler | None = None


def derive_checked(program: ast.Program, modules: Sequence[ResolvedModule],
                   binding: Binding | None,
                   prelude: Sequence[ast.TopLevelDecl], prelude_source: str,
                   recorded: Mapping[int, Instantiation]) -> Derivation:
    """The :class:`Derivation` of a checked *program*: its one link, and
    the instances its *recorded* instantiations reach."""
    linked = link_checked(program, modules, binding, prelude, prelude_source)
    handler = find_handler(linked.program)
    templates, instances, seed_targets, growing, library = derive_instances(
        linked.program, [(m.path, m.program) for m in linked.modules],
        linked.prelude, recorded, handler)
    return Derivation(linked, templates, instances, seed_targets,
                      growing=growing, library=library, handler=handler)


# =====================================================================
# The judgments an instantiation decides (#1679)
# =====================================================================
#
# A rule whose answer depends on what a generic is instantiated at is
# judged here, once the check has inferred every call's type arguments and
# the instances they reach are derived: an ability constraint (E613), a
# `State<T>` cell no cell lowers at (E607), an `Exn<E>` payload no tag
# lowers at (E612), a handler state declaration its cell diverges from
# (E533), an ability operation, `==` or `!=` on a value whose type does not
# satisfy its ability (E613), a Map or Set keyed by a type no collection is
# keyed by (E135, #1732), and a Map operation over an Array or zero-size
# value (E135).  Code generation and the verifier made each of these
# per clone, after `vera check` had accepted the program.  Each is reported
# at the ROOT call, the call in a body that is not generic whose type
# arguments reach the failing instance, with the chain from it named,
# since that call is where the type argument is chosen.


@dataclass(frozen=True)
class HandlerCell:
    """A ``handle[State<T>]`` or ``handle[Exn<E>]`` expression's cell as the
    check resolved it: the effect, its type argument, and for ``State`` the
    type the handler's state is declared at (``None`` where it declares
    none).  A cell typed by a type parameter is judged at each instance of
    the generic it is written in (:func:`judge`)."""

    effect: str
    cell: Type
    state: Type | None = None


def _scope(decl: ast.FnDecl) -> Iterator[ast.Node]:
    """Every node of *decl*'s own scope: its signature, contracts and body,
    and those of each ``where`` helper that is not generic, recursively.  A
    generic helper is a scope of its own."""
    yield from _walk(replace_where(decl))
    for helper in decl.where_fns or ():
        if not helper.forall_vars:
            yield from _scope(helper)


@dataclass(frozen=True)
class _Refusal:
    """One judgment an instance fails: its code, what fails (the clause a
    message ends with), and the property the root call's type argument
    needs.  A *fix* of ``None`` is the root call's own: instantiate it where
    the judgment holds."""

    code: str
    what: str
    needs: str = ""
    fix: str | None = None
    #: The variable of the instance's template the judgment fails at (an
    #: ability constraint's), which the root call's fix traces back to the
    #: root's variables (#1910); ``None`` where the judgment names none.
    var: str | None = None
    #: Whether a type built from others (`Option<T>`) can pass the
    #: judgment: an ability's that is derived from a type's parts, and
    #: neither ``Ord``'s nor a collection's key's.
    composite: bool = True
    #: What fails, for a judgment several instances one root call reaches
    #: can fail together: it is reported once at the call, at the instance
    #: nearest to it.
    once: tuple[str, str] | None = None


_ABILITY_RATIONALE = (
    "A generic's ability constraint holds for every type argument it is "
    "instantiated at.  The check infers each call's type arguments and "
    "holds each constraint against the type it is instantiated at, at the "
    "call whose arguments choose it.")
_CELL_RATIONALE = (
    "A State<T> cell is one global of the module, which holds one word, so a "
    "cell whose value is a (ptr, len) pair (String, Array<T>) or has no "
    "representation (Unit, Never) is not lowered.  A cell typed by a type "
    "parameter is judged at each type it is instantiated at, at the call "
    "whose arguments choose it.")
_PAYLOAD_RATIONALE = (
    "An Exn<E> payload is thrown as a WebAssembly tag's parameters, so a "
    "payload with no representation (Unit, Never) has nothing to throw.  A "
    "payload typed by a type parameter is judged at each type it is "
    "instantiated at, at the call whose arguments choose it.")
_STATE_RATIONALE = (
    "For the builtin State effect the handler state declaration IS the "
    "State<T> cell, and a generic handler's cell is its type parameter's "
    "instantiation, so a declaration that names another type diverges from "
    "the cell where the instantiation makes them differ: the obligations "
    "and the runtime guards key off the cell.")
_VALUE_RATIONALE = (
    "A Map operation is lowered through an operation generated for the "
    "representation of its value, and none is generated for an Array (a "
    "(ptr, len) pair) or for a type with no value (Unit, or a Future of "
    "one).  A value typed by a type parameter is judged at each type it is "
    "instantiated at, at the call whose arguments choose it.")
_KEY_RATIONALE = (
    "A Map key and a Set element are compared and hashed by value, which a "
    "collection does for the primitive types it is keyed by, and for a "
    "refinement or an alias of one.  A value of any other type would be "
    "compared by its address, so two equal values would be two entries.  "
    "The rule holds wherever the type is chosen: where it is written, where "
    "it is inferred, and at the call whose arguments choose a generic's.")


def _bare(link_name: str) -> str:
    from vera.binding import bare_name
    return bare_name(link_name)


def _type_text(ty: Type) -> str:
    from vera.types import pretty_type
    return pretty_type(ty)


def _ability_refusals(template: Template, inst: Instance,
                      env: TypeEnv) -> list[_Refusal]:
    """The ability constraints of *template* its instance *inst* does not
    satisfy (:func:`vera.abilities.satisfies`)."""
    from vera.abilities import ABILITIES, ability_types_text, satisfies
    from vera.lowering import ability_lowerable

    found: list[_Refusal] = []
    for constraint in template.decl.forall_constraints or ():
        ability = constraint.ability_name
        ty = inst.sigma.get(constraint.type_var)
        if (ty is None or not ability_lowerable(ability)
                or satisfies(ability, ty, env)):
            continue  # an ability no code lowers is E340 at the constraint
        found.append(_Refusal(
            "E613",
            f"type '{_type_text(ty)}' does not satisfy ability '{ability}', "
            f"which '{_bare(inst.key)}' requires of {constraint.type_var}: "
            f"{ability} holds for {ability_types_text(ability)}",
            f"supports '{ability}'",
            var=constraint.type_var, composite=ABILITIES[ability].derives,
            once=(ability, _type_text(ty))))
    return found


def _operation_refusals(node: ast.Node, types: Mapping[int, Type],
                        sigma: Mapping[str, Type],
                        env: TypeEnv) -> list[_Refusal]:
    """The operand of the ability operation, `==` or `!=` *node* whose type,
    at the instance *sigma* describes, does not satisfy the operation's
    ability.  The check judged a type that holds no type parameter where the
    operation is written (E242, E243, E244), and a generic need not name the
    ability in a ``where`` clause, so the rest are judged here (#1732)."""
    from vera.abilities import ABILITIES, ability_types_text, satisfies
    from vera.types import yields_no_value

    operands: tuple[ast.Expr, ...]
    if isinstance(node, ast.FnCall):
        info = env.lookup_ability_op(node.name)
        if info is None or info.parent_effect not in ABILITIES:
            return []
        ability, op, operands = info.parent_effect, node.name, node.args
    elif (isinstance(node, ast.BinaryExpr)
            and node.op in (ast.BinOp.EQ, ast.BinOp.NEQ)):
        ability, op, operands = "Eq", node.op.value, (node.left, node.right)
    else:
        return []
    for operand in operands:
        written = types.get(operand.node_id or 0)
        if written is None:
            continue
        ty = substitute(written, dict(sigma))
        # An operand that never yields a value asks for no operation.
        if yields_no_value(ty) or satisfies(ability, ty, env):
            continue
        var = next((v for v in _variables_in(written) if v in sigma
                    and not satisfies(ability, sigma[v], env)), None)
        return [_Refusal(
            "E613",
            f"its '{op}' takes a value of type '{_type_text(ty)}', which "
            f"does not satisfy ability '{ability}': {ability} holds for "
            f"{ability_types_text(ability)}", f"supports '{ability}'",
            var=var, composite=ABILITIES[ability].derives,
            once=(ability, _type_text(ty)))]
    return []


def _cell_refusals(node: ast.HandleExpr, record: HandlerCell,
                   inst: Instance, template: Template,
                   source: str) -> list[_Refusal]:
    """What the handler *node*, written in *template*, fails at its
    instance *inst*: a cell or payload no instantiation lowers at this
    type, or a state declared at a type its cell is not.  A handler that
    holds no type parameter was judged where it is written (E340, E336)."""
    from vera.lowering import exn_payload_type_lowerable, state_cell_type_lowerable
    from vera.types import (
        contains_typevar,
        is_pair_represented,
        state_cell_decl_equal,
    )

    generic_cell = contains_typevar(record.cell)
    if not generic_cell and (record.state is None
                             or not contains_typevar(record.state)):
        return []
    cell = substitute(record.cell, inst.sigma)
    written, shown = _type_text(record.cell), _type_text(cell)
    if record.effect == "Exn":
        if generic_cell and not exn_payload_type_lowerable(cell):
            return [_Refusal(
                "E612",
                f"its Exn<{written}> payload is an Exn<{shown}>, which code "
                f"generation cannot lower: {shown} has no runtime "
                f"representation to throw", "an Exn payload carries")]
        return []
    if generic_cell and not state_cell_type_lowerable(cell):
        why = ("its value is a (ptr, len) pair, and a cell holds one word"
               if is_pair_represented(cell)
               else f"{shown} has no runtime representation to store")
        return [_Refusal(
            "E607",
            f"its State<{written}> cell is a State<{shown}>, which code "
            f"generation cannot lower: {why}", "a State cell holds")]
    if record.state is None:
        return []
    declared = substitute(record.state, inst.sigma)
    if state_cell_decl_equal(cell, declared):
        return []
    return [_Refusal(
        "E533",
        f"its handler's state is declared @{_type_text(declared)} but its "
        f"cell is State<{shown}>",
        fix=_state_fix(node, record, template, source))]


def _state_fix(node: ast.HandleExpr, record: HandlerCell,
               template: Template, source: str) -> str:
    """E533's fix: declare the handler's state at its cell's type, so every
    instance's state is its cell.  Written as a replacement where the cell
    is a type parameter the generic holds a parameter of, whose slot then
    initialises the state."""
    from vera.types import TypeVar

    cell = record.cell
    declared = (span_text(source, node.state.span)
                if node.state is not None else None)
    if (isinstance(cell, TypeVar) and declared is not None
            and any(isinstance(p, ast.NamedType) and p.name == cell.name
                    and not p.type_args for p in template.decl.params)):
        state = f"@{cell.name} = @{cell.name}.0"
        if declared.startswith("(") and declared.endswith(")"):
            state = f"({state})"
        return (f"Declare the handler's state at its cell's type, the type "
                f"parameter {cell.name}, so every instantiation's state is "
                f"its cell: replace '{declared}' with '{state}'.")
    from vera.types import written_type
    # The cell is the template's handler's type argument, written in the
    # template over its own type parameters, so it is a type the program
    # writes (#1778).
    shown = written_type(cell, template.decl.forall_vars or ())
    if shown is None:
        # A type parameter this template does not declare (a `where`
        # helper's cell over its parent's): written in no scope the fix
        # names, so the sentence stands alone (PR 1859 review).
        return ("Declare the handler's state at its cell's type, so every "
                "instantiation's state is its cell.")
    return (f"Declare the handler's state at its cell's type, `@{shown}`, "
            f"so every instantiation's state is its cell.")


def _value_refusals(
    node: ast.FnCall, types: Mapping[int, Type],
    sigma: Mapping[str, Type] | None,
) -> list[tuple[Type, str]]:
    """The value type of the Map operation *node* code generation lowers no
    operation over, as (type, reason), read from the check's *types*: under
    *sigma*, an instance's, the one that holds a type parameter, and where
    *sigma* is ``None`` the one that holds none."""
    from vera.lowering import COLLECTION_COMPONENTS, map_value_refusal
    from vera.types import contains_typevar

    found: list[tuple[Type, str]] = []
    for role, index, arg in COLLECTION_COMPONENTS.get(node.name, ()):
        if role != "value" or index >= len(node.args):
            continue
        ident = node.args[index].node_id
        ty = types.get(ident) if ident is not None else None
        if ty is None:
            continue
        if arg is not None:
            container = base_type(ty)
            if (not isinstance(container, AdtType)
                    or len(container.type_args) <= arg):
                continue
            ty = container.type_args[arg]
        if contains_typevar(ty) != (sigma is not None):
            continue
        if sigma is not None:
            ty = substitute(ty, dict(sigma))
        reason = map_value_refusal(ty)
        if reason is not None:
            found.append((ty, reason))
    return found


def _value_what(node: ast.FnCall, ty: Type, reason: str) -> str:
    return (f"the value of its '{node.name}' call is '{_type_text(ty)}', "
            f"{reason}, and code generation lowers no Map operation over "
            f"{reason}")


def _key_operand(node: ast.Node) -> tuple[str, str, int] | None:
    """The collection, the role and the argument index of the key or element
    the Map or Set operation *node* is passed; ``None`` for any other
    node."""
    from vera.lowering import COLLECTION_COMPONENTS

    if not isinstance(node, ast.FnCall):
        return None
    return next(
        (("Map" if role == "key" else "Set", role, index)
         for role, index, arg in COLLECTION_COMPONENTS.get(node.name, ())
         if role != "value" and arg is None and index < len(node.args)),
        None)


@dataclass(frozen=True)
class _KeyUse:
    """A place in a body or a declaration that keys a collection by a type:
    the node, the collection, and whether *node* is an operation given a
    key or an element of the type (its own type then says nothing of it)."""

    node: ast.Node
    keyed: Keyed
    operand: bool

    @property
    def span(self) -> ast.Span | None:
        """Where the use is reported: an operation given a key at the call,
        any other at the value or the type that holds the collection."""
        return ast.report_span(self.node, about_the_call=self.operand)

    @property
    def pair(self) -> tuple[str, str]:
        return self.keyed.container.name, _type_text(self.keyed.key)

    @property
    def rank(self) -> tuple[int, int]:
        """Which use of one key type a report names: the operation given a
        key, then the type as written, then the innermost expression."""
        kind = (0 if self.operand
                else 1 if isinstance(self.node, ast.TypeExpr) else 2)
        span = self.node.span
        lines = 0 if span is None else span.end_line - span.line
        width = 0 if span is None else span.end_column - span.column
        return kind, lines * 10_000 + width


class _KeyUses:
    """Every place of a program that keys a collection by a type, read from
    the check's types: the type of each expression and of each type the
    program writes, through the fields of a data type at its type arguments
    (:func:`vera.abilities.keyed_types`)."""

    def __init__(self, types: Mapping[int, Type], env: TypeEnv) -> None:
        self._types = types
        self._env = env
        self._held: dict[Type, tuple[Keyed, ...]] = {}

    def _of(self, node: ast.Node) -> Iterator[_KeyUse]:
        from vera.abilities import Keyed, keyed_types

        operand = _key_operand(node)
        if operand is not None and isinstance(node, ast.FnCall):
            name, _, index = operand
            key = self._types.get(node.args[index].node_id or 0)
            if key is not None:
                yield _KeyUse(node, Keyed(AdtType(name, (key,)), key), True)
        ty = self._types.get(getattr(node, "node_id", None) or 0)
        if ty is None or isinstance(ty, PrimitiveType):
            return
        held = self._held.get(ty)
        if held is None:
            held = self._held[ty] = tuple(keyed_types(ty, self._env))
        for keyed in held:
            yield _KeyUse(node, keyed, False)

    def refused(self, decl: ast.Node) -> list[_KeyUse]:
        """The uses in *decl* of a type no collection is keyed by, one for
        each type and collection, in the order they are written."""
        from vera.abilities import key_refused

        best: dict[tuple[str, str], _KeyUse] = {}
        for node in _walk(decl):
            for use in self._of(node):
                if key_refused(use.keyed.key):
                    seen = best.get(use.pair)
                    if seen is None or use.rank < seen.rank:
                        best[use.pair] = use
        return sorted(best.values(), key=lambda use: (
            (0, 0) if use.span is None
            else (use.span.line, use.span.column)))

    def variables(self, template: Template) -> list[tuple[str, _KeyUse]]:
        """The type parameters *template* keys a collection by, each with
        its best use."""
        best: dict[tuple[str, str], _KeyUse] = {}
        for node in _scope(template.decl):
            for use in self._of(node):
                key = base_type(use.keyed.key)
                if isinstance(key, TypeVar):
                    pair = use.keyed.container.name, key.name
                    seen = best.get(pair)
                    if seen is None or use.rank < seen.rank:
                        best[pair] = use
        return [(var, use) for (_, var), use in sorted(
            best.items(), key=lambda item: item[0])]

    def refusals(self, variables: Sequence[tuple[str, _KeyUse]],
                 inst: Instance) -> list[_Refusal]:
        """The collections *inst*'s template keys by a type parameter that
        *inst* instantiates at a type none is keyed by."""
        from vera.abilities import key_refused, key_types_text

        found: list[_Refusal] = []
        for var, use in variables:
            ty = inst.sigma.get(var)
            if ty is None or not key_refused(ty):
                continue
            name, role = use.keyed.container.name, use.keyed.role
            where = (f"the {role} of its '{use.node.name}' call"
                     if use.operand and isinstance(use.node, ast.FnCall)
                     else f"the {role} of its "
                          f"'{_inferred_text(use.keyed.container)}'")
            found.append(_Refusal(
                "E135",
                f"{where} is '{_type_text(ty)}', and a {name} {role} is "
                f"{key_types_text()}",
                "can key a Map" if role == "key" else "can be a Set's element",
                var=var, composite=False, once=(name, _type_text(ty))))
        return found


def _inferred_text(ty: Type) -> str:
    from vera.types import pretty_inferred_type
    return pretty_inferred_type(ty)


def _key_what(use: _KeyUse, types: Mapping[int, Type]) -> str:
    """What the refused key use *use* reports."""
    from vera.abilities import key_types_text

    keyed = use.keyed
    name, role, key = keyed.container.name, keyed.role, _inferred_text(keyed.key)
    rule = f"and a {name} {role} is {key_types_text()}"
    if use.operand and isinstance(use.node, ast.FnCall):
        return f"The '{use.node.name}' call's {role} is '{key}', {rule}."
    container = _inferred_text(keyed.container)
    whole = _inferred_text(types[getattr(use.node, "node_id")])
    if whole == container:
        return f"'{container}' has the {role} type '{key}', {rule}."
    return (f"'{whole}' holds a '{container}', whose {role} type is '{key}', "
            f"{rule}.")


def _key_fix(use: _KeyUse, source: str, env: TypeEnv) -> str:
    """The fix for a collection keyed by a type none is: for the key an
    operation is given, its ``show`` text, written as the call with the
    argument replaced, where that text identifies the value."""
    from vera.abilities import show_identifies

    keyed = use.keyed
    how = "Key the map" if keyed.role == "key" else "Hold the set"
    operand = _key_operand(use.node)
    if (use.operand and operand is not None
            and isinstance(use.node, ast.FnCall)
            and show_identifies(keyed.key, env)):
        replaced = _with_argument(use.node, operand[2], "show({})", source)
        if replaced is not None:
            return (f"{how} by the value's show text, which it compares by "
                    f"content: {replaced}")
    return (f"{how} by a String or a number that identifies the value, and "
            f"write or infer the collection at that type.")


def _example(te: ast.TypeExpr, variables: frozenset[str]) -> str | None:
    """A value of the formal type *te* with each of *variables* at Int,
    where one is a literal: ``0``, ``Some(0)``, ``[0]``; else ``None``."""
    if isinstance(te, ast.NamedType):
        if te.name in variables and not te.type_args:
            return "0"
        if te.name in ("Option", "Array") and te.type_args and len(
                te.type_args) == 1:
            inner = _example(te.type_args[0], variables)
            if inner is None:
                return None
            return f"Some({inner})" if te.name == "Option" else f"[{inner}]"
    return None


def _at_int(te: ast.TypeExpr, variables: frozenset[str]) -> str | None:
    """*te* as the program writes it, each of *variables* at `Int`; None
    where a variable stands in a type written otherwise than by name and
    arguments (a function type, a refinement)."""
    if isinstance(te, ast.NamedType):
        if te.name in variables and not te.type_args:
            return "Int"
        if te.type_args:
            inner = [_at_int(a, variables) for a in te.type_args]
            if any(i is None for i in inner):
                return None
            return f"{te.name}<{', '.join(i for i in inner if i)}>"
    if _mentions(te, variables):
        return None
    return ast.format_type(te)


def _mentions(te: object, variables: frozenset[str]) -> bool:
    return any(isinstance(n, ast.NamedType) and n.name in variables
               for n in _walk(te))


def _local_type_names(program: ast.Program) -> frozenset[str]:
    """The type names *program* declares that no importer sees: every
    alias (aliases are module-local) and each private data type."""
    return frozenset(
        tld.decl.name for tld in program.declarations
        if isinstance(tld.decl, ast.TypeAliasDecl)
        or (isinstance(tld.decl, ast.DataDecl)
            and tld.visibility != "public"))


def _hidden_at(root: Template, at: tuple[str, ...] | None,
               local_names: Mapping[tuple[str, ...] | None, frozenset[str]],
               ) -> frozenset[str]:
    """The type names the generic *root* may write in its result that a
    call written in the file *at* cannot name: none where the generic is
    the call's own file's, else its file's local names.  *local_names*
    holds the entry's (`None`, the prelude's too) and each linked
    module's, the files a template comes from (`_programs`)."""
    if root.origin == at:
        return frozenset()
    return local_names[root.origin]


@dataclass(frozen=True)
class _FixedInBody:
    """A failing variable no type argument of the root call reaches: the
    template *caller* instantiates *callee* at a type of its own, so the
    instance fails whatever the root call is instantiated at.  *opened*
    where the call fixes none of *variables* (callee's), which it leaves
    at the phantom type."""

    caller: str
    callee: str
    opened: bool = False
    variables: tuple[str, ...] = ()


@dataclass(frozen=True)
class _Grown:
    """A failing variable the template *caller* instantiates *callee*'s at
    a type built from one of its own (`Option<T>` for `T`), for a judgment
    no such type passes: no type argument of the root call clears it."""

    caller: str
    callee: str


def _left_open(callee: Template, record: Instantiation | None,
               variables: Iterable[str]) -> bool:
    """Whether the call *record* records fixes none of *callee*'s
    *variables*: each is unmapped, or mapped to a variable of no template
    (a hole, which the phantom type fills)."""
    if record is None:
        return False
    names = _recorded_names(callee, record)
    return all(
        (ty := record.mapping.get(names.get(v, ""))) is None
        or isinstance(base_type(ty), TypeVar) for v in variables)


def _failing_root_variables(
        path: Sequence[Instance], var: str, flows: Sequence[_Flow], *,
        composite: bool = True,
        templates: Mapping[str, Template] | None = None,
        recorded: Mapping[int, Instantiation] | None = None,
) -> frozenset[str] | _FixedInBody | _Grown | None:
    """The variables of the root instance ``path[0]`` the variable *var* of
    the failing instance ``path[-1]`` is instantiated from, traced back
    along *path* through the *flows* of the calls between each instance and
    the next (#1910); or, where none reaches it, the call that fixes it in
    a body (or leaves it open, by *recorded*); or, for a judgment no type
    built from others passes (not *composite*), the call that builds one;
    ``None`` where no variable of the root is found.  A variable of an
    ancestor of an instance (a ``where`` helper's parent's) stays as it is
    until the path reaches its owner."""
    tracked = {(path[-1].key, var)}
    for caller, callee in reversed(list(zip(path, path[1:]))):
        calls = {key for key, inst in caller.calls.items() if inst is callee}
        used = [flow for flow in flows
                if flow.call.node_id in calls and flow.target in tracked]
        reached = {flow.source for flow in used}
        kept = {pair for pair in tracked if pair[0] != callee.key}
        if not (reached or kept):
            own = tuple(sorted(v for _, v in tracked))
            template = (templates or {}).get(callee.key)
            opened = template is not None and all(
                _left_open(template, (recorded or {}).get(key), own)
                for key in calls)
            return _FixedInBody(caller.key, callee.key, opened, own)
        if not composite and any(flow.grows(False) for flow in used):
            return _Grown(caller.key, callee.key)
        tracked = kept | reached
    return frozenset(v for owner, v in tracked
                     if owner == path[0].key) or None


def _call_fix(call: ast.Node, source: str, root: Template, needs: str, *,
              result: Type | None = None,
              record: Instantiation | None = None,
              hidden: frozenset[str] = frozenset(),
              failing: frozenset[str] | _FixedInBody | _Grown | None = None,
              ) -> str:
    """The root call's fix: instantiate its generic at Int, which every
    judgment here holds for, written as the call with each argument whose
    formal holds one of the generic's type parameters replaced by a value
    at Int, where each such formal has one.  A generic no formal of which
    holds a type parameter is instantiated at the phantom type where nothing
    gives its result a type (a `match` scrutinee, an operand; the type a
    result is expected at fixes such a variable, #1684), so its fix is that
    type, where the result's type holds the variable, or a parameter that
    carries one.  The binding is offered only where the type the check
    gave the call (*result*, with *record*, the instantiation it
    recorded there) holds each variable the call left open, as the
    variable the check minted for it (`T$2` for `T`): an alias can drop a
    variable its written form names (`type Erased<T> = Int;`), and a
    binding of that type fixes none, so the written form is never read
    for it.  The call's own type serves the entry's generic, a module's
    and a `where` helper's alike.  The binding is written as a block in
    the call's place, `{ let @T = call; @T.0 }`, so it ends at its brace
    and no later slot of its type reads it, and only where every name it
    writes resolves where the call is: *hidden* names the types the
    generic's file declares that the call's file cannot see.

    *failing* is the variables of the generic the failed judgment is
    instantiated from (:func:`_failing_root_variables`), every variable
    where it is ``None`` (#1910).  An argument is rewritten only where
    every failing variable is one a parameter holds, and only the
    arguments whose parameters hold one; where a failing variable is one
    no parameter holds, the fix is the parameter's or the binding's, for
    each variable no parameter holds; and where none reaches the judgment,
    the fix is at the call in a body that fixes it, or leaves it open (a
    :class:`_FixedInBody`), or builds a type no root argument clears (a
    :class:`_Grown`)."""
    generic = _bare(root.decl.name)
    advice = f"Instantiate '{generic}' at a type that {needs}, Int for example"
    text = span_text(source, call.span)
    args: tuple[ast.Expr, ...] = getattr(call, "args", ())  # pragma: no mutate — every root call holds its arguments (a spy over the typed program's tests: 0 of 54 without)
    variables = frozenset(root.decl.forall_vars or ())
    if isinstance(failing, _Grown):
        caller, callee = _bare(failing.caller), _bare(failing.callee)
        return (f"No argument of '{text or generic}' fixes the type "
                f"'{callee}' is instantiated at: '{caller}' instantiates it "
                f"at a type built from one of its own, and no type built "
                f"from others {needs}, whatever the call instantiates "
                f"'{generic}' at.  Where '{caller}' calls '{callee}', pass "
                f"a type that {needs} itself, one of those the message "
                f"names, not one built from another.")
    if isinstance(failing, _FixedInBody) and failing.opened:
        caller, callee = _bare(failing.caller), _bare(failing.callee)
        own = ", ".join(failing.variables)
        return (f"No argument of '{text or generic}' fixes the type "
                f"'{callee}' is instantiated at: where '{caller}' calls it, "
                f"nothing fixes {own}, so that call instantiates it at "
                f"{type_arg_name(PHANTOM_TYPE)}, whatever the call "
                f"instantiates '{generic}' at.  Fix {own} where '{caller}' "
                f"calls '{callee}', with an argument or a binding of its "
                f"result at a type that {needs}, Int for example.")
    if isinstance(failing, _FixedInBody):
        caller, callee = _bare(failing.caller), _bare(failing.callee)
        return (f"No argument of '{text or generic}' fixes the type "
                f"'{callee}' is instantiated at: '{caller}' instantiates it "
                f"at a type of its own, whatever the call instantiates "
                f"'{generic}' at.  Instantiate '{callee}' at a type that "
                f"{needs} where '{caller}' calls it, Int for example.")
    wanted = variables if failing is None else failing
    held = frozenset(v for v in variables if any(
        _mentions(formal, frozenset({v})) for formal in root.decl.params))
    if wanted - held:
        names = (tuple(v for v in root.decl.forall_vars or () if v not in held)
                 or ("T",))
        var = names[0]
        head = (f"No argument of '{text or generic}' fixes "
                f"{', '.join(names)}, so the call "
                f"instantiates "
                f"{', '.join(names) if held else repr(generic)} at "
                f"{type_arg_name(PHANTOM_TYPE)}, nothing giving its result a "
                f"type")
        if len(names) == 1:
            param = (f"give '{generic}' a parameter that carries {var} "
                     f"('@{var}' for example) and pass it a value at a type "
                     f"that {needs}, Int for example.")
        else:
            # Every variable needs its own: a parameter for one leaves the
            # others at the phantom type.
            carried = ", ".join(f"'@{v}'" for v in names)
            param = (f"give '{generic}' a parameter for each of "
                     f"{', '.join(names)} ({carried}) and pass each a value "
                     f"at a type that {needs}, Int for example.")
        if not _result_holds_open(result, record, names):
            # A variable the call's type does not hold (one only a `where`
            # constraint names, one an alias drops), or a call the check
            # recorded no type for: no binding of the result is known to
            # fix it.
            return f"{head}: {param}"
        # The binding written out, each variable at Int, where the call is
        # (inside a branch too: a sibling's type gives it none, #1866).
        # Written as a block in the call's place, so the binding ends at
        # its brace and no later slot of that type reads it; and only
        # where each name it writes resolves where the call is (an
        # imported generic's alias does not).
        # A variable an argument fixes is at the argument's type, which the
        # block, writing each at Int, would not name (#1910).
        bound = _at_int(root.decl.return_type, variables)
        if (text is None or bound is None
                or _mentions(root.decl.return_type, hidden)
                or _mentions(root.decl.return_type, held)):
            return (f"{head}: bind its result at a type that {needs} (a "
                    f"`let` of that type), or {param}")
        return (f"{head}: bind its result at a type that {needs}, with "
                f"the block `{{ let @{bound} = {text}; @{bound}.0 }}` in "
                f"the call's place; or {param}")
    if text is None or call.span is None or len(args) != len(root.decl.params):  # pragma: no mutate — unreached: `judge` calls this only at a call the check recorded an instantiation for, which a call of the wrong arity never gets (E201 returns before inference), and every such call has its text in its source (0 of 120 calls over the instrument, the fix-text file and test_checker*.py)
        return advice + "."  # pragma: no mutate — unreached, as the guard above: the guard is never true
    edits: list[tuple[int, int, str]] = []
    for arg, formal in zip(args, root.decl.params, strict=True):  # pragma: no mutate — equivalent: the guard above returns unless the call has one argument per parameter, so the zip is never uneven and its strictness never decides
        if not _mentions(formal, wanted):
            continue
        example = _example(formal, variables)
        lo = _offset(source, call.span, arg.span, start=True)
        hi = _offset(source, call.span, arg.span, start=False)  # pragma: no mutate — start=None reads as start=False
        if example is None or lo is None or hi is None:
            return advice + ", by annotating the value it is fixed from."
        edits.append((lo, hi, example))
    fixed = text
    for lo, hi, example in sorted(edits, reverse=True):
        fixed = fixed[:lo] + example + fixed[hi:]
    return f"{advice}: replace '{text}' with '{fixed}'."


def _result_holds_open(result: Type | None, record: Instantiation | None,
                       names: Sequence[str]) -> bool:
    """Whether *result*, the type the check gave a generic call, holds
    each of *names* the call left open, by the variable the check minted
    for it: the callee's result type with each variable the call fixed
    at its type in *record* and each it left open at a variable of its
    own, `T$2` for `T` (read by `fresh_typevar_origin`).  The types the
    call fixed a variable at hold no variable a call left open: no argument
    fixes one here, and the type a result is expected at fixes one only
    where it has no open part (`_expected_bindings`, #1684).  False where
    the check recorded no type or no instantiation."""
    if result is None or record is None:  # pragma: no mutate — unreached: `judge` passes the type and the instantiation the check recorded at a root call, and a root call is one it recorded both at (0 of 90 calls over the instrument, the fix-text file and test_checker*.py)
        return False  # pragma: no mutate — unreached, as the guard above: the guard is never true
    minted = {fresh_typevar_origin(TypeVar(v))
              for v in _variables_in(result)}
    return all(n in minted for n in names if n not in record.mapping)


def _offset(source: str, base: ast.Span, span: ast.Span | None, *,
            start: bool) -> int | None:
    """Where *span* starts (or ends) in the text of *source* that *base*
    covers (:func:`vera.errors.span_bounds`)."""
    outer = span_bounds(source, base)
    inner = span_bounds(source, span)
    if outer is None or inner is None:  # pragma: no mutate — a parsed call and its argument both have bounds (line coverage: the return below never ran)
        return None
    at = (inner[0] if start else inner[1]) - outer[0]
    return at if 0 <= at <= outer[1] - outer[0] else None  # pragma: no mutate — an argument lies strictly inside its call's text (a spy: 0 of 174 at an end or outside)


def judge(derivation: Derivation, types: Mapping[int, Type],
          cells: Mapping[int, HandlerCell], env: TypeEnv,
          entry_file: str | None, entry_source: str,
          recorded: Mapping[int, Instantiation] | None = None,
          ) -> list[Diagnostic]:
    """Every judgment the program's instantiations decide (#1679), as the
    diagnostics the check reports: each failing instance at each root call
    that reaches it, and, where it is written, each type no collection is
    keyed by and each Map operation over an Array or zero-size value that
    holds no type parameter.

    *types* are the check's semantic types by node identity, *cells* the
    handlers' cells, *env* the check's environment, whose data types are
    every type a value of the program can carry (Eq derives over them)."""
    templates = derivation.templates
    files: dict[tuple[str, ...], tuple[str | None, str]] = {
        m.path: (str(m.file_path), m.source)
        for m in derivation.linked.modules}
    found: list[Diagnostic] = []
    refusals: dict[int, list[_Refusal]] = {}
    keys = _KeyUses(types, env)
    key_variables: dict[str, list[tuple[str, _KeyUse]]] = {}
    # The variable flows of the recorded calls, read where a fix traces a
    # failing variable back to its root call's (#1910).
    flows: list[_Flow] | None = None
    for growth in derivation.growing:
        origin = templates[growth.flow.caller].origin
        file, source = ((entry_file, entry_source) if origin is None
                        else files.get(origin, (None, "")))
        found.append(_growth_diagnostic(growth, templates, types, file,
                                        source))

    def of(inst: Instance) -> list[_Refusal]:
        done = refusals.get(id(inst))
        if done is None:
            template = templates[inst.key]
            source = (entry_source if inst.origin is None
                      else files.get(inst.origin, (None, ""))[1])
            done = _ability_refusals(template, inst, env)
            for node in _scope(template.decl):
                if isinstance(node, ast.HandleExpr):
                    record = cells.get(node.node_id) if node.node_id else None
                    if record is not None:
                        done.extend(_cell_refusals(node, record, inst,
                                                   template, source))
                elif isinstance(node, ast.FnCall):
                    done.extend(
                        _Refusal("E135", _value_what(node, *value),
                                 "can be a Map's value")
                        for value in _value_refusals(
                            node, types, inst.sigma))
                done.extend(_operation_refusals(node, types, inst.sigma, env))
            variables = key_variables.get(inst.key)
            if variables is None:
                variables = key_variables[inst.key] = keys.variables(template)
            done.extend(keys.refusals(variables, inst))
            refusals[id(inst)] = done
        return done

    bodies: list[tuple[str | None, str, ast.Decl,
                       tuple[str, ...] | None]] = [
        (entry_file, entry_source, tld.decl, None)
        for tld in derivation.linked.program.declarations]
    # The type names each file declares that no other file sees: its
    # aliases, which are module-local, and its private data types.
    local_names: dict[tuple[str, ...] | None, frozenset[str]] = {
        None: _local_type_names(derivation.linked.program),  # pragma: no mutate — unreached: hidden at a call in another file than the generic's, and no module calls the entry's functions (a module imports no entry program)
    }
    for mod in derivation.linked.modules:
        file, source = files[mod.path]
        bodies.extend((file, source, tld.decl, mod.path)
                      for tld in mod.program.declarations)
        local_names[mod.path] = _local_type_names(mod.program)

    for file, source, decl, at in bodies:
        # A type no collection is keyed by, in any declaration: the check
        # refused one where it is written, so what is left is inferred, or
        # chosen by a data type's type argument (#1732).
        refused = keys.refused(decl)
        found.extend(_diagnostic(
            "E135", file, source, use.span, _key_what(use, types),
            _key_fix(use, source, env), rationale=_KEY_RATIONALE)
            for use in refused)
        if not isinstance(decl, ast.FnDecl):
            continue
        # A Map operation whose value holds no type parameter, in any body:
        # the same at every instantiation, so judged as written.
        for node in _walk(decl):
            if isinstance(node, ast.FnCall):
                for ty, reason in _value_refusals(node, types, None):
                    found.append(_diagnostic(
                        "E135", file, source,
                        ast.report_span(node, about_the_call=True),
                        f"The '{node.name}' call's value is "
                        f"'{_type_text(ty)}', {reason}, and code generation "
                        f"lowers no Map operation over {reason}.",
                        _value_fix(node, source)))
        if decl.forall_vars:
            continue
        # Each root call, and every instance it reaches.
        for node in _scope(decl):
            if not isinstance(node, (ast.FnCall, ast.ModuleCall)):
                continue
            nid = node.node_id
            root = (derivation.seed_targets.get(nid)
                    if nid is not None else None)
            if root is None or nid is None:
                continue
            # As written: the typed program's call carries its resolved
            # name (`mod$m$f`, `f$where$g`), which the canonical form would
            # print (#1636).
            call_text = span_text(source, node.span) or _bare(root.key)
            paths: dict[int, list[Instance]] = {id(root): [root]}
            queue = [root]
            reported = {use.pair for use in refused}
            while queue:
                inst = queue.pop(0)
                for refusal in of(inst):
                    if refusal.once is not None:
                        if refusal.once in reported:
                            continue
                        reported.add(refusal.once)
                    failing: (frozenset[str] | _FixedInBody | _Grown
                              | None) = None
                    if refusal.var is not None and recorded is not None:
                        if flows is None:
                            flows = _flows(templates, recorded)
                        failing = _failing_root_variables(
                            paths[id(inst)], refusal.var, flows,
                            composite=refusal.composite,
                            templates=templates, recorded=recorded)
                    fix = (refusal.fix if refusal.fix is not None
                           else _call_fix(
                               node, source, templates[root.key],
                               refusal.needs,
                               result=types.get(nid),
                               record=(recorded or {}).get(nid),
                               hidden=_hidden_at(templates[root.key], at,
                                                 local_names),
                               failing=failing))
                    found.append(_diagnostic(
                        refusal.code, file, source,
                        ast.report_span(node, about_the_call=True),
                        f"The call '{call_text}' instantiates "
                        f"{_chain(paths[id(inst)], templates)}, where "
                        f"{refusal.what}.", fix,
                        rationale=(_KEY_RATIONALE if refusal.code == "E135"
                                   and refusal.once is not None else None)))
                for callee in inst.calls.values():
                    if id(callee) not in paths:
                        paths[id(callee)] = [*paths[id(inst)], callee]
                        queue.append(callee)
    return found


def _with_argument(node: ast.FnCall, index: int, form: str,
                   source: str) -> str | None:
    """"replace '<the call>' with '<the call>'", the argument at *index*
    written as *form*; ``None`` where the source holds no text of either."""
    text = span_text(source, node.span)
    if text is None or node.span is None:  # pragma: no mutate — a guard no checked call reaches (line coverage: its return never ran)
        return None
    lo = _offset(source, node.span, node.args[index].span, start=True)
    hi = _offset(source, node.span, node.args[index].span, start=False)  # pragma: no mutate — start=None reads as start=False
    if lo is None or hi is None:  # pragma: no mutate — a guard no checked call reaches (line coverage: its return never ran)
        return None
    return (f"replace '{text}' with "
            f"'{text[:lo] + form.format(text[lo:hi]) + text[hi:]}'.")


def _value_fix(node: ast.FnCall, source: str) -> str:
    """The fix for a Map operation over a value no operation is generated
    for: where the call passes the value, an `Option` of it, which a map
    stores by reference, written as the call with the argument replaced."""
    from vera.lowering import COLLECTION_COMPONENTS

    index = next((i for r, i, arg in COLLECTION_COMPONENTS[node.name]
                  if r == "value" and arg is None and i < len(node.args)),
                 None)
    replaced = (None if index is None
                else _with_argument(node, index, "Some({})", source))
    if replaced is None:
        return ("Give the collection's value a type it stores where the "
                "collection is built, an Option of the value.")
    return f"Store the value by reference in an Option: {replaced}"


_GROWTH_RATIONALE = (
    "A generic is compiled once for each type it is instantiated at.  A "
    "call that instantiates a generic of its own cycle of calls at a type "
    "strictly larger than one of the cycle's type variables needs, for "
    "every instance, an instance at a larger type, so the instances never "
    "end and no module can hold them: the rule a data declaration's "
    "recursion keeps (E129).")


def _growth_chain(growth: Growth, templates: Mapping[str, Template]) -> str:
    """The cycle *growth* closes, each generic at the types it reaches from
    its first one's variables: ``f<T> -> g<Option<T>> -> f<Option<Option<T>>>``."""
    start = templates[growth.flow.source[0]].decl
    current: dict[str, Type] = {
        v: TypeVar(v) for v in _declarers(templates, growth.flow.caller)}
    parts = [f"{_bare(start.name)}<{', '.join(start.forall_vars or ())}>"]
    for flow in (growth.flow, *growth.cycle):
        callee = templates[flow.record.callee]
        names = _recorded_names(callee, flow.record)
        reached: dict[str, Type] = {}
        for var in callee.decl.forall_vars or ():
            ty = flow.record.mapping.get(names.get(var, ""))
            reached[var] = (PHANTOM_TYPE if ty is None
                            else substitute(ty, current))
        current = {**current, **reached}
        parts.append(f"{_bare(callee.decl.name)}<"
                     + ", ".join(_type_text(t) for t in reached.values())
                     + ">")
    return " -> ".join(parts)


def _growth_fix(growth: Growth, templates: Mapping[str, Template],
                types: Mapping[int, Type], source: str) -> str:
    """The growing call's fix: each argument that grows a variable passed
    as the caller's variable it wraps, written as the call with each such
    argument replaced by the part of it that has the caller's variable's
    type, where its formal is the callee's variable itself and it has one."""
    call, flow = growth.flow.call, growth.flow
    callee = templates[flow.record.callee].decl
    advice = (f"Call '{_bare(callee.name)}' at the caller's type variable "
              f"itself, not at a ")
    advice += ("type built from it, or carry the nesting in a value of a "
               "recursive data type" if any(g.grows(False) for g in growth.grown)
               else "refinement of it")
    grown = {g.target[1]: g.source[1] for g in growth.grown}
    text = span_text(source, call.span)
    args: tuple[ast.Expr, ...] = getattr(call, "args", ())  # pragma: no mutate — every growing call holds its arguments (a spy: 0 of 14 without)
    if text is None or call.span is None or len(args) != len(callee.params):  # pragma: no mutate — a guard no checked call reaches (line coverage: its return never ran)
        return advice + "."
    edits: list[tuple[int, int, str]] = []
    for arg, formal in zip(args, callee.params, strict=True):
        if not _mentions(formal, frozenset(grown)):
            continue
        if not (isinstance(formal, ast.NamedType) and not formal.type_args
                and formal.name in grown):
            return advice + "."
        inner = _part_typed(arg, TypeVar(grown[formal.name]), types)
        inner_text = (None if inner is None
                      else span_text(source, inner.span))
        lo = _offset(source, call.span, arg.span, start=True)
        hi = _offset(source, call.span, arg.span, start=False)  # pragma: no mutate — start=None reads as start=False
        if inner_text is None or lo is None or hi is None:  # pragma: no mutate — a guard no checked call reaches (line coverage: its return never ran)
            return advice + "."  # pragma: no mutate — unreached: line coverage over the typed program's tests
        edits.append((lo, hi, inner_text))
    if not edits:
        return advice + "."
    fixed = text
    for lo, hi, inner_text in sorted(edits, reverse=True):
        fixed = fixed[:lo] + inner_text + fixed[hi:]
    return f"{advice}: replace '{text}' with '{fixed}'."


def _part_typed(expr: ast.Expr, ty: TypeVar,
                types: Mapping[int, Type]) -> ast.Expr | None:
    """The outermost part of *expr*, itself left out, whose type is the
    variable *ty*."""
    for node in _walk(expr):
        if (node is not expr and isinstance(node, ast.Expr)
                and node.node_id is not None):
            found = types.get(node.node_id)
            if isinstance(found, TypeVar) and found.name == ty.name:
                return node
    return None


def _holder(decl: ast.FnDecl, call: ast.Node) -> ast.FnDecl:
    """The function whose own body holds *call*: *decl*, or the ``where``
    helper of it, at any depth, that the call is written in."""
    for helper in decl.where_fns or ():
        found = _holder(helper, call)
        if found is not helper or any(
                node is call for node in _walk(replace_where(helper))):
            return found
    return decl


def _growth_diagnostic(growth: Growth, templates: Mapping[str, Template],
                       types: Mapping[int, Type], file: str | None,
                       source: str) -> Diagnostic:
    flow = growth.flow
    callee = templates[flow.record.callee].decl
    names = _recorded_names(templates[flow.record.callee], flow.record)
    ty = flow.record.mapping.get(names.get(flow.target[1], ""))  # pragma: no mutate — the target is always a recorded name with a type (a spy: 0 of 14 without)
    text = (span_text(source, flow.call.span)  # as written, as above
            or _bare(flow.record.callee)  # pragma: no mutate — a parsed call always has its text (line coverage: this never ran)
            )
    at = "?" if ty is None else _type_text(ty)  # pragma: no mutate — the target always has a recorded type (a spy: 0 of 14 without)
    holder = _holder(templates[flow.caller].decl, flow.call)
    return _diagnostic(
        "E139", file, source,
        ast.report_span(flow.call, about_the_call=True),
        f"The call '{text}' in '{_bare(holder.name)}' instantiates "
        f"'{_bare(callee.name)}' at {flow.target[1]} = {at}, and the cycle "
        f"of calls it closes grows that type at every turn: "
        f"{_growth_chain(growth, templates)} -> ..., so no finite set of "
        f"instances compiles the program.",
        _growth_fix(growth, templates, types, source))


def _chain(path: Sequence[Instance], templates: Mapping[str, Template]) -> str:
    """The instances from a root call's to the failing one, as a message
    names them: each generic and the types its variables are at."""
    parts = []
    for inst in path:
        decl = templates[inst.key].decl
        at = ", ".join(f"{v} = {_type_text(inst.sigma[v])}"
                       for v in decl.forall_vars or () if v in inst.sigma)
        parts.append(f"'{_bare(inst.key)}' at {at}")
    return ", which calls ".join(parts)


def _diagnostic(code: str, file: str | None, source: str,
                at: ast.Span | None, description: str, fix: str,
                rationale: str | None = None) -> Diagnostic:
    """The *code* diagnostic a judgment reports at *at* in *file*
    (:func:`vera.ast.report_span`), with *rationale* where the code has more
    than one."""
    from vera.binding import display_type_names
    from vera.errors import Diagnostic, locate_at

    placed = locate_at(file, source, at)
    description, fix = display_type_names(description, fix)
    if code == "E613":
        return Diagnostic(
            description=description, **placed,
            rationale=_ABILITY_RATIONALE, fix=fix,
            spec_ref='Chapter 9, Section 9.8 "Abilities"',
            error_code="E613")
    if code == "E607":
        return Diagnostic(
            description=description, **placed,
            rationale=_CELL_RATIONALE, fix=fix,
            spec_ref='Chapter 7, Section 7.5.1 "Handler Syntax"',
            error_code="E607")
    if code == "E612":
        return Diagnostic(
            description=description, **placed,
            rationale=_PAYLOAD_RATIONALE, fix=fix,
            spec_ref='Chapter 7, Section 7.5.1 "Handler Syntax"',
            error_code="E612")
    if code == "E533":
        return Diagnostic(
            description=description, **placed,
            rationale=_STATE_RATIONALE, fix=fix,
            spec_ref='Chapter 7, Section 7.5.1 "Handler Syntax"',
            error_code="E533")
    if code == "E139":
        return Diagnostic(
            description=description, **placed,
            rationale=_GROWTH_RATIONALE, fix=fix,
            spec_ref='Chapter 11, Section 11.4.1 "Compilable Subset"',
            error_code="E139")
    assert code == "E135", code  # noqa: S101
    return Diagnostic(
        description=description, **placed,
        rationale=rationale or _VALUE_RATIONALE, fix=fix,
        spec_ref='Chapter 9, Section 9.4 "Built-in Collections"',
        error_code="E135")


# =====================================================================
# The typed program
# =====================================================================


@dataclass
class TypedProgram:
    """A checked program, linked once, with every instance it needs built
    once and every node of every clone typed (#1679).

    *semantic* and *target* hold the checker's type and target of every
    expression by node identity: a template's from the check, a clone's
    node the template's under the instance's substitution.  *semantic* also
    holds the type each pattern matches and the type each type expression
    resolves to (#1525).  *call_targets*
    maps every generic call of a body the program compiles, a clone's
    included, to the instance it calls; *cells* each type argument of a
    clone's ``State`` or ``Exn`` to its whole type, which the clone's text
    does not spell and :func:`vera.naming.family_name` names the cell by;
    *origin* each clone node to the template node it was built from.  The
    verifier and code generation read
    this, and derive no type and no instantiation of their own."""

    program: ast.Program
    modules: list[ResolvedModule]
    linked: Linked
    templates: dict[str, Template]
    instances: list[Instance]
    semantic: dict[int, Type]
    target: dict[int, Type]
    call_targets: dict[int, Instance]
    cells: dict[int, Type]
    origin: dict[int, int]
    #: The instances a body that is not generic calls, each once, in the
    #: order the bodies are read.
    seeds: list[Instance] = field(default_factory=list)
    #: The library functions the compiled module holds, by name: those the
    #: program reaches (:func:`derive_instances`, spec section 9.1.2).  The
    #: one answer to "which of the library's functions does this module
    #: contain", read through :attr:`prelude`.
    library: frozenset[str] = frozenset()
    #: The program's ``handle``, and whether a host can serve it.
    handler: Handler | None = None
    _by_ident: dict[tuple[object, ...], Instance] | None = field(
        default=None, repr=False)
    _by_name: dict[str, Instance] | None = field(default=None, repr=False)
    _library_fns: frozenset[int] | None = field(default=None, repr=False)
    _constructors: dict[str, tuple[tuple[str, ...], tuple[Type, ...]]] | None = (
        field(default=None, repr=False))
    _data_constructors: dict[str, tuple[str, ...]] | None = field(
        default=None, repr=False)

    @property
    def prelude(self) -> tuple[ast.TopLevelDecl, ...]:
        """The prelude declarations the module is compiled with: every data
        type and alias of the files the program takes, and of their
        functions those in :attr:`library`.  Code generation compiles
        these, and the obligation table lists their rows."""
        return tuple(
            tld for tld in self.linked.prelude
            if not isinstance(tld.decl, ast.FnDecl)
            or tld.decl.name in self.library)

    def is_library(self, decl: ast.FnDecl) -> bool:
        """Whether *decl* is the library's: one of its functions or a
        ``where`` helper of one, or a clone of either (spec section 9.1.2).

        Asked of the declaration, never of its name: a clone's node stands
        for its template's (:attr:`origin`), a helper hoisted out of a
        function or a clone keeps its node's identity, and the library's
        declarations are the linked prelude's.  So a generic library
        function's helper, compiled under each clone of its function
        (``option_unwrap_or$Int$where$keep``), is the library's however
        many ``$`` segments its name has."""
        if self._library_fns is None:
            found: set[int] = set()
            pending = [tld.decl for tld in self.linked.prelude
                       if isinstance(tld.decl, ast.FnDecl)]
            while pending:
                fn = pending.pop()
                if fn.node_id is not None:
                    found.add(fn.node_id)
                pending.extend(fn.where_fns or ())
            self._library_fns = frozenset(found)
        if decl.node_id is None:
            return False
        return self.origin.get(decl.node_id, decl.node_id) in self._library_fns

    def instance(self, key: str, args: tuple[str, ...],
                 parent: Instance | None = None) -> Instance | None:
        """The instance of *key* at *args* (under *parent*), if the program
        needs it."""
        if self._by_ident is None:
            self._by_ident = {inst.ident: inst for inst in self.instances}
        return self._by_ident.get(
            (key, args, parent.ident if parent is not None else None))

    def instance_named(self, name: str) -> Instance | None:
        """The instance whose clone is named *name*."""
        if self._by_name is None:
            self._by_name = {inst.name: inst for inst in self.instances}
        return self._by_name.get(name)

    def semantic_type(self, node: ast.Node) -> Type | None:
        """The checker's type of *node*: an expression's, the type a pattern
        matches, the type a type expression resolves to.  ``None`` for a
        node it did not type (a node built after the check)."""
        return None if node.node_id is None else self.semantic.get(node.node_id)

    def target_type(self, node: ast.Node) -> Type | None:
        """The type *node* was checked against, or ``None``."""
        return None if node.node_id is None else self.target.get(node.node_id)

    def call_target(self, call: ast.Node) -> Instance | None:
        """The instance the generic call *call* calls, or ``None`` for a call
        that is not generic."""
        return None if call.node_id is None else self.call_targets.get(call.node_id)

    def cell_type(self, te: ast.TypeExpr) -> Type | None:
        """The whole type of *te*, a clone's ``State`` or ``Exn`` argument
        its text does not spell whole (*cells*), or ``None``."""
        return None if te.node_id is None else self.cells.get(te.node_id)

    def field_types_at(self, ctor: str, ty: Type | None,
                       ) -> tuple[Type, ...] | None:
        """The types of the fields of a *ctor* value of type *ty* (#1525):
        each field's declared type as the checker resolved it, with *ty*'s
        arguments for its data type's parameters; a `Tuple`'s are *ty*'s
        arguments.  ``None`` where *ctor* is no constructor the program
        declares, or *ty* gives a generic one no arguments."""
        base = base_type(ty) if ty is not None else None
        if ctor == "Tuple":
            if (isinstance(base, AdtType) and base.name == "Tuple"
                    and base.type_args):
                return base.type_args
            return None
        found = self._constructor_fields().get(ctor)
        if found is None:
            return None
        params, fields = found
        if not params:
            return fields
        if not (isinstance(base, AdtType) and base.type_args):
            return None
        mapping = dict(zip(params, base.type_args))
        return tuple(substitute(f, mapping) for f in fields)

    def field_is_generic(self, ctor: str, index: int) -> bool:
        """Whether field *index* of *ctor* takes its type from the value
        stored there: a field declared as a bare type parameter, whose
        instantiation the checker inferred from the argument, or any
        component of the built-in `Tuple`."""
        if ctor == "Tuple":
            return True
        found = self._constructor_fields().get(ctor)
        return (found is not None and index < len(found[1])
                and isinstance(found[1][index], TypeVar))

    def constructors_of(self, data_type: str) -> tuple[str, ...]:
        """The constructors of the data type *data_type* (a link name), in
        declaration order; empty for a type the program does not declare."""
        if self._data_constructors is None:
            self._constructor_fields()
        assert self._data_constructors is not None  # noqa: S101
        return self._data_constructors.get(data_type, ())

    def _constructor_fields(
        self,
    ) -> dict[str, tuple[tuple[str, ...], tuple[Type, ...]]]:
        """Every constructor the program, its modules and its prelude
        declare, by its link name, with its data type's parameters and its
        fields' types as the checker resolved them."""
        if self._constructors is None:
            linked = self.linked
            found: dict[str, tuple[tuple[str, ...], tuple[Type, ...]]] = {}
            by_type: dict[str, tuple[str, ...]] = {}
            tlds = (*linked.prelude, *linked.program.declarations,
                    *(t for m in linked.modules for t in m.program.declarations))
            for tld in tlds:
                decl = tld.decl
                if not isinstance(decl, ast.DataDecl):
                    continue
                by_type.setdefault(
                    decl.name, tuple(c.name for c in decl.constructors))
                for ctor in decl.constructors:
                    types = tuple(self.semantic_type(f) for f in ctor.fields or ())
                    if all(t is not None for t in types):
                        found[ctor.name] = (
                            tuple(decl.type_params or ()),
                            tuple(t for t in types if t is not None))
            self._constructors = found
            self._data_constructors = by_type
        return self._constructors


def _renumber(node: ast.FnDecl, origin: dict[int, int]) -> ast.FnDecl:
    """*node* rebuilt with a fresh identity for every node in it, each
    recorded in *origin* against the template node it stands for."""
    from dataclasses import replace

    memo: dict[int, object] = {}

    def copy(item: object) -> object:
        if isinstance(item, ast.Node):
            done = memo.get(id(item))
            if done is not None:
                return done
            changes: dict[str, Any] = {
                f.name: copy(getattr(item, f.name)) for f in fields(item)
                if f.name != "span" and not f.metadata.get("identity")
            }
            fresh = ast.fresh_node_id()
            if item.node_id is not None:
                origin[fresh] = origin.get(item.node_id, item.node_id)
            changes["node_id"] = fresh
            new = replace(item, **changes)
            memo[id(item)] = new
            return new
        if isinstance(item, tuple):
            return tuple(copy(x) for x in item)
        return item

    out = copy(node)
    assert isinstance(out, ast.FnDecl)  # noqa: S101
    return out


def _type_parsed_parts(te: ast.Node, ty: Type,
                       semantic: dict[int, Type]) -> None:
    """Type the parts of a clone's type expression, or of a slot or result
    reference's type, that its substitution parsed from a type argument's
    name (`T` at `Map<String, Int>`), or that stand for a template node
    the check typed no type of (a slot reference's type arguments, which
    name a slot): each is the matching part of the type its parent was
    typed at.  A part whose template node was typed is typed by that, when
    the walk reaches it.

    The parts pair with the type's arguments only where the expression
    names the type's own constructor: an alias applied to arguments
    (`Swap<Int, String>` under `type Swap<A, B> = Result<B, A>`) resolves
    to another constructor's arguments, in another order, and its parts
    are typed by their own template nodes."""
    ty = base_type(ty)
    parts: Sequence[tuple[ast.TypeExpr, Type]] = ()
    head = (te.name if isinstance(te, ast.NamedType)
            else te.type_name if isinstance(te, (ast.SlotRef, ast.ResultRef))
            else None)
    if (isinstance(te, (ast.NamedType, ast.SlotRef, ast.ResultRef))
            and te.type_args and isinstance(ty, AdtType)
            and head == ty.name
            and len(ty.type_args) == len(te.type_args)):
        parts = tuple(zip(te.type_args, ty.type_args))
    elif (isinstance(te, ast.FnType) and isinstance(ty, FunctionType)
          and len(ty.params) == len(te.params)):
        parts = (*zip(te.params, ty.params), (te.return_type, ty.return_type))
    for part, part_ty in parts:
        if part.node_id is None or part.node_id in semantic:
            continue
        semantic[part.node_id] = part_ty
        _type_parsed_parts(part, part_ty, semantic)


def _helper_in(fn: ast.FnDecl, name: str) -> ast.FnDecl | None:
    """The ``where`` helper named *name* at any depth of *fn*."""
    for helper in fn.where_fns or ():
        if helper.name == name:
            return helper
        found = _helper_in(helper, name)
        if found is not None:
            return found
    return None


def _walk(node: object) -> Iterator[ast.Node]:
    stack: list[object] = [node]
    while stack:
        item = stack.pop()
        if isinstance(item, ast.Node):
            yield item
            stack.extend(getattr(item, f.name) for f in fields(item)
                         if f.name != "span" and not f.metadata.get("identity"))
        elif isinstance(item, tuple):
            stack.extend(item)


def build(program: ast.Program, modules: Sequence[ResolvedModule],
          artifacts: CheckArtifacts) -> TypedProgram:
    """The typed program of the checked *program*, from its check's
    *artifacts* (:class:`vera.checker.core.CheckArtifacts`), whose
    derivation holds the program's one link and the instances it needs.

    Each instance is built once, in the order it was reached, from its
    template (a helper of a generic from the copy in its parent's clone),
    renumbered, and typed by its substitution; the recursion each clone's
    binder names are counted in is the declaring module's naming
    environment (#1208).  The typed program is built once per check: a
    second call returns the first's."""
    from dataclasses import replace

    from vera.monomorphize import Monomorphizer
    from vera.naming import AliasEnv, alias_env_from_program

    arts = artifacts
    derivation = arts.derivation
    assert derivation is not None, "a refused program has no typed program"  # noqa: S101
    if derivation.typed is not None:
        return derivation.typed
    linked = derivation.linked
    templates = derivation.templates
    instances = derivation.instances
    seed_targets = derivation.seed_targets
    checked_semantic: dict[int, Type] = arts.node_semantic_types
    checked_target: dict[int, Type] = arts.node_target_types
    semantic = dict(checked_semantic)
    target = dict(checked_target)
    call_targets: dict[int, Instance] = dict(seed_targets)
    cells: dict[int, Type] = {}
    origin: dict[int, int] = {}
    envs: dict[tuple[str, ...] | None, AliasEnv] = {
        None: alias_env_from_program(replace(
            linked.program,
            declarations=(*linked.prelude, *linked.program.declarations))),
        **{m.path: alias_env_from_program(m.program) for m in linked.modules},
    }
    mono = Monomorphizer()
    for inst in instances:
        if inst.parent is None:
            template: ast.FnDecl | None = templates[inst.key].decl
        else:
            assert inst.parent.clone is not None  # noqa: S101
            template = _helper_in(inst.parent.clone, inst.key)
        assert template is not None, inst.key  # noqa: S101
        clone = mono.monomorphize_fn(template, inst.spelled, envs[inst.origin])
        clone = _renumber(replace(clone, name=inst.name), origin)
        inst.clone = clone
        for node in _walk(clone):
            if node.node_id is None:
                continue
            source = origin.get(node.node_id)
            if source is None:
                continue
            ty = checked_semantic.get(source)
            if ty is not None:
                semantic[node.node_id] = substitute(ty, inst.sigma)
                if isinstance(node, (ast.TypeExpr, ast.SlotRef,
                                     ast.ResultRef)):
                    _type_parsed_parts(node, semantic[node.node_id],
                                       semantic)
            for te in _cell_args(node):
                assert te.node_id is not None  # noqa: S101
                cell = checked_semantic.get(origin[te.node_id])
                if cell is not None:
                    cells[te.node_id] = whole_type(cell, inst.whole)
            at = checked_target.get(source)
            if at is not None:
                target[node.node_id] = substitute(at, inst.sigma)
            callee = inst.calls.get(source)
            if callee is not None:
                call_targets[node.node_id] = callee
    if cells:
        # A cell a function that is not generic names is named from the
        # linked program's text, so a predicate is read as linked here too.
        from vera.binding import linked_twins, with_linked_predicates
        twins = linked_twins(program, linked.program)
        for mod, lmod in zip(modules, linked.modules, strict=True):
            linked_twins(mod.program, lmod.program, twins)
        cells = {node_id: with_linked_predicates(cell, twins)
                 for node_id, cell in cells.items()}
    seeds: list[Instance] = []
    for inst in seed_targets.values():
        if all(inst is not seen for seen in seeds):
            seeds.append(inst)
    derivation.typed = TypedProgram(
        program=program, modules=list(modules), linked=linked,
        templates=templates, instances=instances, semantic=semantic,
        target=target, call_targets=call_targets, cells=cells, origin=origin,
        seeds=seeds, library=derivation.library,
        handler=derivation.handler)
    return derivation.typed
