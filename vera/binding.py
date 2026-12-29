"""The resolver pass: every declaration's identity, every call's binding (#1694).

Spec §8.5 says what a bare or qualified function name denotes in a
namespace.  This module says it ONCE, for the entry file, every module the
program reaches and the prelude, before any later stage asks: each function
declaration gets a :class:`DeclId`, and each call occurrence (``FnCall``,
``ModuleCall``) maps to the ``DeclId`` of the declaration it calls.  The
checker, the verifier and code generation read :class:`Binding` instead of
resolving a name themselves, so two of them cannot read one call two ways.

A ``DeclId`` is the declaration's owner (the entry file, the prelude, a
module path, or the built-in registry), its name, and for a ``where`` helper
the chain of functions it is nested in.  Its link name is unique across the
whole program by construction:

* an entry-file or prelude declaration keeps its bare name, and the two
  spaces are disjoint because no declaration may take a prelude function's
  name (#1469, :func:`vera.prelude.reserved_function_names`);
* a module declaration is always ``mod$<path>$<name>``, which no bare
  identifier can spell, whether or not some namespace sees it under its
  bare name, so no ownership question is asked;
* a ``where`` helper is ``<parent>$where$<name>``, its parent's link name
  being unique.

Its WASM symbol is :data:`SYMBOL_PREFIX` + the link name.  No symbol code
generation generates for itself (``alloc``, ``gc_collect``, ``anon_0``,
``eq_String``, …) contains the prefix's character, and no Vera identifier
can, so a declaration and a generated function never share a symbol
(#1494).

The rule order for a bare call is this: the ``where`` helpers of the
innermost enclosing function first and then each ancestor's, the namespace's
own top-level functions, the built-ins and the prelude's functions, and last
the functions the namespace's direct imports admit, where exactly one
supplier binds and two leave the call unbound (E155 is the checker's report
of that).  The checker resolves every call by reading this binding
(``TypeChecker._bound_function``).  An occurrence the rules do not bind is
absent from :attr:`Binding.calls`; reporting it is the checker's job.
"""

from __future__ import annotations

import re
from collections.abc import (
    Collection, Container, Iterable, Iterator, Mapping, Sequence,
)
from dataclasses import dataclass, field, fields, replace
from enum import Enum
from typing import Any, Literal, TypeVar, cast

from vera import ast
from vera.module_view import reachable_paths
from vera.prelude import PRELUDE_NAMESPACE, in_library_namespace
from vera.registration import where_helper_parents
from vera.resolver import ResolvedModule, own_module_path
from vera.types import (
    AdtType,
    ConcreteEffectRow,
    EffectInstance,
    FunctionType,
    RefinedType,
    Type,
)

#: The owner of the entry file's declarations.  ``<`` cannot begin a module
#: path segment (§8.1), so no module's path is this one.
ENTRY: tuple[str, ...] = ("<entry>",)

#: The owner of the prelude's declarations, shaped as a module path like
#: :data:`vera.prelude.PRELUDE_NAMESPACE`, which it is.
PRELUDE: tuple[str, ...] = PRELUDE_NAMESPACE

#: The owner of a built-in function: it has no Vera declaration, and code
#: generation lowers each call through the built-in's registry record.
BUILTIN: tuple[str, ...] = ("<builtin>",)

#: What every declaration's WASM symbol starts with.  ``:`` is a WebAssembly
#: identifier character and no Vera identifier's.
SYMBOL_PREFIX = ":"

#: The handler-clause operator: ``check_handle_expr`` binds it for each
#: clause body, so no declaration is ever its target.
_HANDLER_OPERATORS = frozenset({"resume"})


@dataclass(frozen=True)
class DeclId:
    """One declaration's identity: a function, a ``where`` helper, a data
    type, a type alias, a constructor, an effect or an ability."""

    owner: tuple[str, ...]
    name: str
    #: The functions a ``where`` helper is nested in, outermost first; empty
    #: for a top-level declaration.  For a constructor, its data type's name.
    scope: tuple[str, ...] = ()
    #: ``"fn"`` (a function or a ``where`` helper), ``"data"``, ``"alias"``,
    #: ``"ctor"``, ``"effect"`` or ``"ability"``.  A function's name is a lower-case identifier and a
    #: type's or a constructor's an upper-case one (spec §1.7), so a function
    #: and a type of one owner never share a link name.
    kind: str = "fn"

    @property
    def link_name(self) -> str:
        """The name the declaration has in the linked program: unique."""
        if self.kind == "ctor":
            # The prelude's and the built-ins' constructors keep their
            # names; every other one is named under its data type, so two
            # namespaces' constructors of one spelling are two names.
            if self.owner in (PRELUDE, BUILTIN):
                return self.name
            parent = DeclId(self.owner, self.scope[0], kind="data")
            return f"{parent.link_name}${self.name}"
        if self.scope:
            parent = DeclId(self.owner, self.scope[-1], self.scope[:-1])
            return f"{parent.link_name}$where${self.name}"
        if self.owner in (ENTRY, PRELUDE, BUILTIN):
            return self.name
        return "mod$" + "$".join(self.owner) + "$" + self.name

    @property
    def symbol(self) -> str:
        """The WASM symbol (without its ``$``), in the declarations' own
        namespace."""
        return SYMBOL_PREFIX + self.link_name


def symbol(link_name: str) -> str:
    """The WASM symbol of the declaration (or a clone of it) whose linked
    name is *link_name*, without its ``$``."""
    return SYMBOL_PREFIX + link_name


#: What a split function's body symbol adds to its declaration's (#1851).
#: A function whose return runs a check after its body and which calls
#: itself in tail position compiles as two WASM functions: the entry,
#: under the declaration's own symbol, which calls the body and runs the
#: check once, and the body, under this symbol, which keeps its tail calls.
#: ``@`` is spelt by no Vera identifier and so by no link name.
BODY_SUFFIX = "@body"


def body_symbol(link_name: str) -> str:
    """The WASM symbol of the body of the split function whose linked name
    is *link_name*, without its ``$`` (#1851)."""
    return SYMBOL_PREFIX + link_name + BODY_SUFFIX


def source_name(wasm_name: str) -> str:
    """*wasm_name* with the declarations' prefix removed: the name a trap
    frame or a diagnostic shows for a declaration's symbol, and *wasm_name*
    itself for a generated function.  A split function's body is shown
    under its declaration's name (#1851): the body symbol is code
    generation's, never a name a user reads."""
    if wasm_name.startswith(SYMBOL_PREFIX):
        return wasm_name[len(SYMBOL_PREFIX):].removesuffix(BODY_SUFFIX)
    return wasm_name


#: The namespaces of a file's top level (§8.5.5).
NameSpace = Literal["function", "type", "constructor", "effect", "ability"]


@dataclass
class _Namespace:
    """What one file's bare and qualified calls can reach."""

    owner: tuple[str, ...]
    program: ast.Program
    #: The path a ``p::f`` call names this file by, if any (#1558).
    own_path: tuple[str, ...] | None
    #: The file's import lists, resolved.
    imports: ImportTable


@dataclass
class Binding:
    """The resolver pass's output: declarations and the calls bound to them."""

    #: Every function declaration of every namespace, by identity.
    decls: dict[DeclId, ast.FnDecl] = field(default_factory=dict)
    #: ``id(occurrence)`` of each bound ``FnCall`` / ``ModuleCall`` to the
    #: declaration it calls.
    calls: dict[int, DeclId] = field(default_factory=dict)
    #: Each namespace's data type and type alias names, by owner: each name
    #: the namespace writes, to the declaration it denotes there.  A
    #: built-in's or a prelude type's name denotes that type in every
    #: namespace and has no entry, and nor does a type parameter's.
    types: dict[tuple[str, ...], dict[str, DeclId]] = field(
        default_factory=dict)
    #: The same for each namespace's constructor names.
    ctors: dict[tuple[str, ...], dict[str, DeclId]] = field(
        default_factory=dict)
    #: Of those, the names each namespace binds to a constructor of a type
    #: it imports none of (#1513): the checker accepts such a constructor
    #: with a warning naming the import it is owed.
    stranger_ctors: dict[tuple[str, ...], frozenset[str]] = field(
        default_factory=dict)
    #: Each namespace's import lists, by owner, every listed name resolved
    #: to the declaration it names or the reason it names none (#2050).
    imports: Mapping[tuple[str, ...], ImportTable] = field(
        default_factory=dict)
    #: The declaration of each data type, type alias, constructor, effect
    #: and ability a namespace declares, as :attr:`decls` holds each function's.  A
    #: built-in type has none.
    type_decls: dict[DeclId, ast.Node] = field(default_factory=dict)
    #: The identity of each ``data`` declaration that takes a built-in type's
    #: name (:data:`vera.prelude.BUILTIN_TYPE_NAMES`), first or surplus.  The
    #: check refuses it (E158, §8.4.1), so a use of the name denotes the
    #: built-in type and never this declaration.  Empty for the prelude's own
    #: namespace, which declares those names.
    refused_types: set[DeclId] = field(default_factory=set)
    #: The occurrences themselves, so an ``id`` is never reused while the
    #: binding is alive.
    _nodes: list[ast.Node] = field(default_factory=list, repr=False)

    def of(self, call: ast.Node) -> DeclId | None:
        """The declaration *call* calls, or ``None`` if it binds none."""
        return self.calls.get(id(call))

    def declaration(self, ident: DeclId) -> ast.Node | None:
        """The node that declares *ident*, or ``None`` for a built-in."""
        return self.decls.get(ident) or self.type_decls.get(ident)

    def declared(
        self, owner: tuple[str, ...], name: str, namespace: NameSpace,
    ) -> ast.Node | None:
        """The declaration the namespace *owner* makes of the bare name
        *name* at its top level, in one of the namespaces of §8.5.5, or
        ``None``: the first, which every use of the name denotes.  A
        ``data`` and a ``type`` share the namespace of types."""
        if namespace == "function":
            return self.decls.get(DeclId(owner, name))
        if namespace in ("effect", "ability"):
            return self.type_decls.get(DeclId(owner, name, kind=namespace))
        names = self.types if namespace == "type" else self.ctors
        ident = names.get(owner, {}).get(name)
        return (self.type_decls[ident]
                if ident is not None and ident.owner == owner else None)

    def declares(
        self, owner: tuple[str, ...], name: str, namespace: NameSpace,
    ) -> bool:
        """Whether the namespace *owner* declares *name*, by
        :meth:`declared`."""
        return self.declared(owner, name, namespace) is not None

    def uses(
        self, program: ast.Program, owner: tuple[str, ...] = ENTRY,
    ) -> Iterator[tuple[ast.Node, DeclId | None]]:
        """Every use of a function's, a type's or a constructor's name in
        *program*, the namespace *owner*'s as it is written, with the
        declaration it names: a call's as :meth:`of` answers it, a type's
        or a constructor's by the rule the link step renames it by
        (:func:`_denoted`).  ``None`` where the binding has none."""
        types = self.types.get(owner, {})
        ctors = self.ctors.get(owner, {})
        stack: list[tuple[object, frozenset[str]]] = [(program, frozenset())]
        while stack:
            node, bound = stack.pop()
            if isinstance(node, ast.Node):
                bound = _type_params_over(node, bound)
                if isinstance(node, (ast.FnCall, ast.ModuleCall)):
                    yield node, self.of(node)
                elif (_renamed_field(node) is not None
                        and not isinstance(node, _TYPE_DECL_NODES)):
                    yield node, _denoted(node, types, ctors, bound)
                stack.extend((getattr(node, f.name), bound)
                             for f in fields(node))
            elif isinstance(node, tuple):
                stack.extend((item, bound) for item in node)

    def _bind(self, call: ast.Node, target: DeclId) -> None:
        self.calls[id(call)] = target
        self._nodes.append(call)


def _public_data(
    program: ast.Program,
) -> Iterator[tuple[ast.TopLevelDecl, ast.DataDecl]]:
    """Each public ``data`` declaration of *program*, in source order."""
    for tld in program.declarations:
        if (isinstance(tld.decl, ast.DataDecl)
                and (tld.visibility or "private") == "public"):
            yield tld, tld.decl


def _public_fns(program: ast.Program) -> dict[str, ast.FnDecl]:
    """The public functions of *program* an import can supply: the first of
    each name."""
    out: dict[str, ast.FnDecl] = {}
    for tld in program.declarations:
        if isinstance(tld.decl, ast.FnDecl) and tld.visibility == "public":
            out.setdefault(tld.decl.name, tld.decl)
    return out


def _top_level_fns(
    program: ast.Program, refused: Container[int] = frozenset(),
) -> dict[str, ast.FnDecl]:
    """The first declaration of each name the check registered: a surplus
    one is refused (E184) and the first stays canonical, as the checker has
    it (#1433), and a declaration it refused (E151, *refused*) takes no
    name, so the built-in or the prelude function keeps it."""
    out: dict[str, ast.FnDecl] = {}
    for tld in program.declarations:
        if isinstance(tld.decl, ast.FnDecl) and id(tld.decl) not in refused:
            out.setdefault(tld.decl.name, tld.decl)
    return out


def _calls_under(root: object) -> Iterator[ast.FnCall | ast.ModuleCall]:
    """Every call written under *root*: in an expression, in a refinement
    predicate a type expression carries (a parameter's, a ``let``'s, an
    alias body's, a constructor field's), in a contract or an invariant.  A
    function's ``where`` helpers are left out; each is its own frame."""
    stack: list[object] = [root]
    while stack:
        node = stack.pop()
        if isinstance(node, (ast.FnCall, ast.ModuleCall)):
            yield node
        if isinstance(node, ast.Node):
            for f in fields(node):
                if f.name == "where_fns" and isinstance(node, ast.FnDecl):
                    continue
                stack.append(getattr(node, f.name))
        elif isinstance(node, tuple):
            stack.extend(node)


def _helpers_named(name: str, program: ast.Program) -> Iterator[ast.FnDecl]:
    """Each ``where`` helper *name* of *program*, however deep, in source
    order."""
    stack = [tld.decl for tld in reversed(program.declarations)
             if isinstance(tld.decl, ast.FnDecl)]
    while stack:
        helpers = stack.pop().where_fns or ()
        yield from (h for h in helpers if h.name == name)
        stack.extend(reversed(helpers))


class Listed(Enum):
    """What a name in an import list names (:class:`ListedName`)."""

    #: A public function or data type of the module: the import binds it.
    BOUND = "bound"
    #: A private function or data type of the module.
    PRIVATE = "private"
    #: A ``where`` helper, which is part of no module's namespace (§5.8).
    HELPER = "helper"
    #: A declaration no import names: a constructor, which its data type's
    #: name admits (§8.4.2), a type alias or an effect with its operations
    #: (§8.4.1), or an ability with its operations (§8.5.5).
    NOT_IMPORTABLE = "not importable"
    #: The module declares nothing of the name.
    ABSENT = "absent"
    #: A name in the library's reserved namespace, which no module can
    #: declare: E154 wherever a program writes it (§8.4.1).
    RESERVED = "reserved"
    #: The module did not resolve, so nothing says what the name names.
    UNRESOLVED = "unresolved"


#: The outcomes an import is refused for at the name itself.
_REFUSED_AT_IMPORT = frozenset({
    Listed.PRIVATE, Listed.HELPER, Listed.NOT_IMPORTABLE, Listed.ABSENT})


@dataclass(frozen=True)
class ListedName:
    """One name of an import list: the declaration it names, or the reason
    it names none (#2050, spec §8.3.2)."""

    name: str
    outcome: Listed
    #: The first ``import`` statement that lists it.
    site: ast.ImportDecl
    #: What the module declares of the name, as a message says it; empty
    #: for a name it declares nothing of.
    kind: str = ""
    #: The declaration itself, or the one that declares it: a constructor's
    #: data type, an operation's effect or ability.
    decl: ast.Decl | None = None
    #: What it is declared in: a helper's parents, a constructor's data
    #: type, an operation's effect or ability.
    owners: tuple[str, ...] = ()
    #: The names that come with the declaration: a data type's constructors,
    #: an effect's or an ability's operations.
    brings: tuple[str, ...] = ()
    #: The public declarations an import can name instead: a constructor's
    #: data type, the functions a helper is declared in.
    instead: tuple[str, ...] = ()

    @property
    def refused(self) -> bool:
        """Whether the import is refused for this name (E150, E192)."""
        return self.outcome in _REFUSED_AT_IMPORT


@dataclass(frozen=True)
class ImportedModule:
    """What a namespace imports from one module: every ``import`` statement
    of its path together (#1433, spec §8.5.5)."""

    path: tuple[str, ...]
    #: Whether the path resolved to a module.
    resolved: bool
    #: Whether a statement imports the whole module, which admits every
    #: public declaration whatever another statement lists.
    wildcard: bool
    #: Every name a statement lists, in the order they are listed.
    names: Mapping[str, ListedName]
    #: The public functions and data types the statements admit.
    functions: Mapping[str, ast.FnDecl]
    data_types: Mapping[str, ast.DataDecl]

    def admits(self, name: str) -> bool:
        """Whether the statements let the namespace write *name*: a whole-
        module import does for any name, a list for those in it."""
        return self.wildcard or name in self.names

    @property
    def bound_names(self) -> tuple[str, ...]:
        """The listed names that name a declaration, sorted."""
        return tuple(sorted(
            name for name, listed in self.names.items()
            if listed.outcome is Listed.BOUND))


@dataclass(frozen=True)
class ImportTable:
    """One namespace's import lists, resolved."""

    modules: Mapping[tuple[str, ...], ImportedModule] = field(
        default_factory=dict)
    #: Each name the imports supply to the namespace, with every declaration
    #: supplying it in the order the statements do.  Two suppliers leave the
    #: name naming neither (§8.5.2.2).
    functions: Mapping[str, tuple[DeclId, ...]] = field(default_factory=dict)
    data_types: Mapping[str, tuple[DeclId, ...]] = field(default_factory=dict)
    constructors: Mapping[str, tuple[DeclId, ...]] = field(
        default_factory=dict)


class _Exports:
    """What one module declares, as an import list reads it."""

    def __init__(self, path: tuple[str, ...], program: ast.Program) -> None:
        self.path = path
        self.program = program
        self.functions = _public_fns(program)
        self.data_types: dict[str, ast.DataDecl] = {}
        for _tld, decl in _public_data(program):
            self.data_types.setdefault(decl.name, decl)

    def listed(self, name: str, site: ast.ImportDecl) -> ListedName:
        """What *name*, listed by *site*, names in this module.

        A function's name and a type's cannot be one (§1.7).  The first
        declaration of a name is the one it names (§8.5.5), and a function
        or a data type comes before the declarations no import names, which
        may share its name (`data Box { Box(Int) }`)."""
        def entry(outcome: Listed, kind: str, *,
                  decl: ast.Decl | None = None,
                  owners: tuple[str, ...] = (),
                  brings: tuple[str, ...] = (),
                  instead: tuple[str, ...] = ()) -> ListedName:
            return ListedName(
                name, outcome, site, kind, decl, owners, brings, instead)

        for tld in self.program.declarations:
            decl = tld.decl
            if (not isinstance(decl, (ast.FnDecl, ast.DataDecl,
                                      ast.TypeAliasDecl))
                    or decl.name != name):
                continue
            if isinstance(decl, ast.TypeAliasDecl):
                return entry(Listed.NOT_IMPORTABLE, "type alias", decl=decl)
            outcome = (Listed.BOUND if tld.visibility == "public"
                       else Listed.PRIVATE)
            if isinstance(decl, ast.FnDecl):
                return entry(outcome, "function", decl=decl)
            return entry(outcome, "data type", decl=decl, brings=tuple(
                ctor.name for ctor in decl.constructors))
        parents = where_helper_parents(
            tld.decl for tld in self.program.declarations
            if isinstance(tld.decl, ast.FnDecl)).get(name)
        if parents:
            return entry(
                Listed.HELPER, "where helper",
                decl=next(_helpers_named(name, self.program)),
                owners=tuple(sorted(parents)),
                instead=tuple(sorted(
                    fn.name for fn in self.functions.values()
                    if any(h.name == name for h in fn.where_fns or ()))))
        for tld in self.program.declarations:
            decl = tld.decl
            if isinstance(decl, ast.DataDecl):
                if any(ctor.name == name for ctor in decl.constructors):
                    return entry(
                        Listed.NOT_IMPORTABLE, "constructor", decl=decl,
                        owners=(decl.name,),
                        instead=((decl.name,) if tld.visibility == "public"
                                 else ()))
            elif isinstance(decl, (ast.EffectDecl, ast.AbilityDecl)):
                what = ("effect" if isinstance(decl, ast.EffectDecl)
                        else "ability")
                operations = tuple(op.name for op in decl.operations)
                if decl.name == name:
                    return entry(Listed.NOT_IMPORTABLE, what, decl=decl,
                                 brings=operations)
                if name in operations:
                    return entry(Listed.NOT_IMPORTABLE,
                                 f"operation of the {what}", decl=decl,
                                 owners=(decl.name,))
        return entry(Listed.ABSENT, "")


def _import_table(
    program: ast.Program, exports: Mapping[tuple[str, ...], _Exports],
) -> ImportTable:
    """*program*'s import lists, each name of each resolved once: the ONE
    place in the compiler that looks a listed name up (#2050).

    Statements naming one module contribute the union of what they admit
    (#1433), and a whole-module one admits every public declaration.  A path
    missing from *exports* did not resolve and supplies nothing."""
    names: dict[tuple[str, ...], dict[str, ListedName]] = {}
    wildcard: dict[tuple[str, ...], bool] = {}
    functions: dict[str, list[DeclId]] = {}
    data_types: dict[str, list[DeclId]] = {}
    constructors: dict[str, list[DeclId]] = {}

    def supply(into: dict[str, list[DeclId]], ident: DeclId) -> None:
        suppliers = into.setdefault(ident.name, [])
        if ident not in suppliers:
            suppliers.append(ident)

    for site in program.imports:
        path = tuple(site.path)
        listed = names.setdefault(path, {})
        wildcard[path] = wildcard.get(path, False) or site.names is None
        module = exports.get(path)
        for name in site.names or ():
            if name in listed:
                continue
            if in_library_namespace(name):
                listed[name] = ListedName(name, Listed.RESERVED, site)
            elif module is None:
                listed[name] = ListedName(name, Listed.UNRESOLVED, site)
            else:
                listed[name] = module.listed(name, site)
        if module is None:
            continue
        admitted = None if site.names is None else {
            name for name in site.names
            if listed[name].outcome is Listed.BOUND}
        for name in module.functions:
            if admitted is None or name in admitted:
                supply(functions, DeclId(path, name))
        for _tld, decl in _public_data(module.program):
            if admitted is None or decl.name in admitted:
                supply(data_types, DeclId(path, decl.name, kind="data"))
                for ctor in decl.constructors:
                    supply(constructors, DeclId(
                        path, ctor.name, (decl.name,), kind="ctor"))
    modules: dict[tuple[str, ...], ImportedModule] = {}
    for path, listed in names.items():
        module = exports.get(path)
        modules[path] = ImportedModule(
            path=path,
            resolved=module is not None,
            wildcard=wildcard[path],
            names=listed,
            functions={} if module is None else {
                name: fn for name, fn in module.functions.items()
                if any(i.owner == path for i in functions.get(name, ()))},
            data_types={} if module is None else {
                name: data for name, data in module.data_types.items()
                if any(i.owner == path for i in data_types.get(name, ()))},
        )
    return ImportTable(
        modules=modules,
        functions={k: tuple(v) for k, v in functions.items()},
        data_types={k: tuple(v) for k, v in data_types.items()},
        constructors={k: tuple(v) for k, v in constructors.items()},
    )


def import_tables(
    program: ast.Program,
    modules: Mapping[tuple[str, ...], ast.Program],
) -> dict[tuple[str, ...], ImportTable]:
    """The import table of the entry *program* and of each of *modules*, by
    owner.  A function of the programs' text alone: a declaration a check
    refuses is still the one its name names, and the refusal is the error
    the program owes."""
    exports = {path: _Exports(path, prog) for path, prog in modules.items()}
    return {
        ENTRY: _import_table(program, exports),
        **{path: _import_table(prog, exports)
           for path, prog in modules.items()},
    }


class _Binder:
    """One run of the pass."""

    def __init__(
        self,
        builtins: frozenset[str],
        prelude_fns: Mapping[str, ast.FnDecl],
        modules: Mapping[tuple[str, ...], ResolvedModule],
        builtin_types: frozenset[str] = frozenset(),
        builtin_ctors: frozenset[str] = frozenset(),
        refused: Container[int] = frozenset(),
        imports: Mapping[tuple[str, ...], ImportTable] | None = None,
        reserved_types: Container[str] = frozenset(),
    ) -> None:
        self.reserved_types = reserved_types
        self.builtins = builtins
        self.prelude_fns = prelude_fns
        self.modules = modules
        self.builtin_types = builtin_types
        self.builtin_ctors = builtin_ctors
        self.refused = refused
        self.programs = {path: mod.program for path, mod in modules.items()}
        self.out = Binding(imports=imports or {})

    def bind_names(self, ns: _Namespace) -> None:
        """The data type, alias and constructor names *ns* writes, each bound
        to the declaration it denotes there, by the order the checker's
        environment gives them (#1694): the namespace's own declarations
        (§8.5.2); the built-ins' and the prelude's, whose names no import
        takes; what exactly one direct import supplies, where two supply
        nothing (E156, E157); and last a constructor of a public type of a
        module the namespace can see but imports none of (#1513), when it
        names one declaration only."""
        if ns.owner == PRELUDE:
            return
        types: dict[str, DeclId] = {}
        ctors: dict[str, DeclId] = {}
        # The first declaration of each name: a surplus one is refused
        # (E184, E159) and the first stays canonical.
        for tld in ns.program.declarations:
            decl = tld.decl
            if isinstance(decl, ast.TypeAliasDecl):
                alias = DeclId(ns.owner, decl.name, kind="alias")
                if types.setdefault(decl.name, alias) is alias:
                    self.out.type_decls[alias] = decl
            elif isinstance(decl, ast.DataDecl):
                data = DeclId(ns.owner, decl.name, kind="data")
                if decl.name in self.reserved_types:
                    self.out.refused_types.add(data)
                if decl.name in types:
                    continue
                types[decl.name] = data
                self.out.type_decls[data] = decl
                for ctor in decl.constructors:
                    ident = DeclId(
                        ns.owner, ctor.name, (decl.name,), kind="ctor")
                    ctors.setdefault(ctor.name, ident)
                    self.out.type_decls.setdefault(ident, ctor)
            elif isinstance(decl, (ast.EffectDecl, ast.AbilityDecl)):
                # Local to the file (§8.4.1, §8.5.5), so no use is bound to
                # one across files and none is renamed.
                kind = ("effect" if isinstance(decl, ast.EffectDecl)
                        else "ability")
                self.out.type_decls.setdefault(
                    DeclId(ns.owner, decl.name, kind=kind), decl)
        for into, supplied, owned in (
            (types, ns.imports.data_types, self.builtin_types),
            (ctors, ns.imports.constructors, self.builtin_ctors),
        ):
            for name, suppliers in supplied.items():
                if (name not in into and name not in owned
                        and len(suppliers) == 1):
                    into[name] = suppliers[0]
        # #1513: a constructor of a type that reaches the namespace only
        # through a signature, as `CallsMixin._stranger_constructor` admits
        # it: exactly one visible module's public type declares the name,
        # the namespace binds no type of that type's name, and exactly one
        # visible module declares a type of it.
        candidates: dict[str, list[DeclId]] = {}
        declarers: dict[str, set[tuple[str, ...]]] = {}
        for path in reachable_paths(ns.program, self.programs):
            for tld in self.programs[path].declarations:
                decl = tld.decl
                if not isinstance(decl, ast.DataDecl):
                    continue
                declarers.setdefault(decl.name, set()).add(path)
                if (tld.visibility or "private") != "public":
                    continue
                for ctor in decl.constructors:
                    candidates.setdefault(ctor.name, []).append(DeclId(
                        path, ctor.name, (decl.name,), kind="ctor"))
        strangers: set[str] = set()
        for name, options in candidates.items():
            if (name in ctors or name in self.builtin_ctors
                    or len(options) != 1):
                continue
            parent = options[0].scope[0]
            if parent in types or len(declarers.get(parent, ())) != 1:
                continue
            ctors[name] = options[0]
            strangers.add(name)
        self.out.types[ns.owner] = types
        self.out.ctors[ns.owner] = ctors
        self.out.stranger_ctors[ns.owner] = frozenset(strangers)

    def namespace(
        self, owner: tuple[str, ...], program: ast.Program,
        resolved_as: tuple[str, ...] | None,
    ) -> _Namespace:
        return _Namespace(
            owner=owner,
            program=program,
            own_path=own_module_path(
                program, resolved_as, self.modules.values()),
            imports=self.out.imports.get(owner, ImportTable()),
        )

    def declare(self, ns: _Namespace) -> None:
        for name, decl in _top_level_fns(ns.program, self.refused).items():
            self._declare(DeclId(ns.owner, name), decl)

    def _declare(self, ident: DeclId, decl: ast.FnDecl) -> None:
        self.out.decls[ident] = decl
        for wfn in decl.where_fns or ():
            if id(wfn) not in self.refused:
                self._declare(
                    DeclId(ident.owner, wfn.name, (*ident.scope, ident.name)),
                    wfn)

    def bind(self, ns: _Namespace) -> None:
        own = _top_level_fns(ns.program, self.refused)
        for name, decl in own.items():
            self._bind_fn(ns, own, decl, [(name, decl)])
        # A call can be written outside every function too: in a refinement
        # an alias or a constructor field carries, or a data invariant.
        for tld in ns.program.declarations:
            if not isinstance(tld.decl, ast.FnDecl):
                self._bind_calls(ns, own, tld.decl, [])

    def _bind_fn(
        self, ns: _Namespace, own: Mapping[str, ast.FnDecl],
        decl: ast.FnDecl, frames: list[tuple[str, ast.FnDecl]],
    ) -> None:
        self._bind_calls(ns, own, decl, frames)
        for wfn in decl.where_fns or ():
            self._bind_fn(ns, own, wfn, [*frames, (wfn.name, wfn)])

    def _bind_calls(
        self, ns: _Namespace, own: Mapping[str, ast.FnDecl],
        root: ast.Node, frames: list[tuple[str, ast.FnDecl]],
    ) -> None:
        for node in _calls_under(root):
            if isinstance(node, ast.FnCall):
                target = self._bare(ns, own, node.name, frames)
            else:
                target = self._qualified(ns, node.path, node.name)
            if target is not None:
                self.out._bind(node, target)

    def _bare(
        self, ns: _Namespace, own: Mapping[str, ast.FnDecl], name: str,
        frames: list[tuple[str, ast.FnDecl]],
    ) -> DeclId | None:
        if name in _HANDLER_OPERATORS:
            return None
        # The innermost frame's helpers first, then each ancestor's; a
        # helper the check refused (E151, E184) takes no name.
        for depth in range(len(frames) - 1, -1, -1):
            for wfn in frames[depth][1].where_fns or ():
                if wfn.name == name and id(wfn) not in self.refused:
                    chain = tuple(n for n, _ in frames[:depth + 1])
                    return DeclId(ns.owner, name, chain)
        if name in own:
            return DeclId(ns.owner, name)
        if name in self.builtins:
            return DeclId(BUILTIN, name)
        if name in self.prelude_fns:
            return DeclId(PRELUDE, name)
        suppliers = [
            ident for ident in ns.imports.functions.get(name, ())
            if self._supplied(ns, ident.owner, name)
        ]
        return suppliers[0] if len(suppliers) == 1 else None

    def _supplied(
        self, ns: _Namespace, path: tuple[str, ...], name: str,
    ) -> bool:
        """Whether *ns*'s import of the module *path* supplies the function
        *name*: the import table admits it, and the check did not refuse
        its declaration."""
        module = ns.imports.modules.get(path)
        decl = module.functions.get(name) if module is not None else None
        return decl is not None and id(decl) not in self.refused

    def _qualified(
        self, ns: _Namespace, path: tuple[str, ...], name: str,
    ) -> DeclId | None:
        if ns.own_path is not None and path == ns.own_path:
            own = _top_level_fns(ns.program, self.refused)
            return DeclId(ns.owner, name) if name in own else None
        return DeclId(path, name) if self._supplied(ns, path, name) else None


def bind_program(
    program: ast.Program,
    resolved_modules: Iterable[ResolvedModule] = (),
    prelude_decls: Iterable[ast.TopLevelDecl] = (),
    *,
    refused: Container[int] = frozenset(),
    imports: Mapping[tuple[str, ...], ImportTable] | None = None,
    prelude_namespace: bool = False,
) -> Binding:
    """Run the pass over *program*, every module it reaches and the prelude
    declarations *prelude_decls* (those the program is compiled with).

    *refused* is the ``id`` of each declaration the check refused (E151,
    E184): one takes no name, as it takes none in the checker, so on a
    refused program each call binds where the checker's own resolution
    would have put it.  Code generation and the verifier pass none, since
    they run only on programs the check accepted.

    *prelude_namespace* says that *program* is the prelude itself, in which
    the built-in types' names are not reserved."""
    from vera.environment import TypeEnv
    from vera.prelude import BUILTIN_TYPE_NAMES, library_function_names

    modules = {mod.path: mod for mod in resolved_modules}
    prelude_fns = {
        tld.decl.name: tld.decl for tld in prelude_decls
        if isinstance(tld.decl, ast.FnDecl)
    }
    env = TypeEnv()
    builtins = (frozenset(env.functions)
                - library_function_names()) | {"apply_fn"}
    binder = _Binder(
        builtins, prelude_fns, modules,
        builtin_types=frozenset(env.data_types),
        builtin_ctors=frozenset(env.constructors),
        refused=refused,
        imports=imports if imports is not None else import_tables(
            program, {path: mod.program for path, mod in modules.items()}),
        reserved_types=() if prelude_namespace else BUILTIN_TYPE_NAMES,
    )
    namespaces = [binder.namespace(ENTRY, program, None)]
    namespaces.extend(
        binder.namespace(path, mod.program, path)
        for path, mod in modules.items())
    prelude_program = ast.Program(
        module=None, imports=(), declarations=tuple(prelude_decls),
        span=None)
    namespaces.append(binder.namespace(PRELUDE, prelude_program, None))
    for ns in namespaces:
        binder.declare(ns)
    for ns in namespaces:
        binder.bind(ns)
        binder.bind_names(ns)
    return binder.out


# =====================================================================
# The link step: each program with every declaration under its link name
# =====================================================================

def _relinked_call(
    node: ast.FnCall | ast.ModuleCall, target: DeclId | None,
    args: tuple[ast.Expr, ...],
) -> ast.Expr:
    """*node*, naming *target* by its link name.

    A built-in or a top-level prelude function keeps its bare name, which is
    its link name; every other declaration, a ``where`` helper included
    (a library function's helper too, ``<parent>$where$<name>``), is named
    by the one name it has in the linked program, so no later pass asks
    which declaration a call's name means.  A qualified call becomes a
    plain one.
    """
    if target is not None and (target.owner not in (BUILTIN, PRELUDE)
                               or target.scope):
        return ast.FnCall(
            name=target.link_name, args=args, piped=node.piped,
            stage_span=node.stage_span, name_span=node.name_span,
            span=node.span, node_id=node.node_id)
    if args is node.args:
        return node
    return replace(node, args=args)


def _relink(node: object, calls: Mapping[int, DeclId]) -> object:
    """*node* with every call the binding binds naming its target's link
    name.  Nodes are rebuilt only where something under them changed, and
    every rebuilt node keeps its span and its identity (``node_id``), so
    the checker's tables still answer for it."""
    if isinstance(node, (ast.FnCall, ast.ModuleCall)):
        args = cast(tuple[ast.Expr, ...], _relink(node.args, calls))
        return _relinked_call(node, calls.get(id(node)), args)
    if isinstance(node, ast.Node):
        changed: dict[str, Any] = {}
        for f in fields(node):
            old = getattr(node, f.name)
            new = _relink(old, calls)
            if new is not old:
                changed[f.name] = new
        return replace(node, **changed) if changed else node
    if isinstance(node, tuple):
        walked = tuple(_relink(x, calls) for x in node)
        if any(a is not b for a, b in zip(walked, node)):
            return walked
        return node
    return node


def _link_fn(
    decl: ast.FnDecl, ident: DeclId, calls: Mapping[int, DeclId],
) -> ast.FnDecl:
    """*decl* under *ident*'s link name, its calls relinked, and each of its
    ``where`` helpers linked the same way under its own identity.  *decl*
    itself when none of that changes anything, as for a prelude function."""
    if not decl.where_fns:
        own = cast(ast.FnDecl, _relink(decl, calls))
        if own is decl and ident.link_name == decl.name:
            return decl
        return replace(own, name=ident.link_name)
    own = cast(ast.FnDecl, _relink(replace(decl, where_fns=None), calls))
    helpers = tuple(
        _link_fn(wfn, DeclId(ident.owner, wfn.name,
                             (*ident.scope, ident.name)), calls)
        for wfn in decl.where_fns
    )
    return replace(own, name=ident.link_name, where_fns=helpers)


def _link_program(
    program: ast.Program, owner: tuple[str, ...], binding: Binding,
) -> ast.Program:
    types = {
        name: ident.link_name
        for name, ident in binding.types.get(owner, {}).items()
        if ident.link_name != name
    }
    ctors = {
        name: ident.link_name
        for name, ident in binding.ctors.get(owner, {}).items()
        if ident.link_name != name
    }
    decls: list[ast.TopLevelDecl] = []
    for tld in program.declarations:
        # The calls first: their binding is keyed by the occurrences the
        # program was bound over, which the renaming below replaces.
        if isinstance(tld.decl, ast.FnDecl):
            decl: ast.Decl = _link_fn(
                tld.decl, DeclId(owner, tld.decl.name), binding.calls)
        else:
            decl = cast(ast.Decl, _relink(tld.decl, binding.calls))
        if types or ctors:
            decl = cast(ast.Decl, _renamed(decl, types, ctors, frozenset()))
        decls.append(tld if decl is tld.decl else replace(tld, decl=decl))
    return replace(program, declarations=tuple(decls))


#: The declarations that open a scope of type parameters, and the field
#: each one's parameter names are in.
_TYPE_PARAM_SCOPES: dict[type, str] = {
    ast.FnDecl: "forall_vars",
    ast.DataDecl: "type_params",
    ast.TypeAliasDecl: "type_params",
    ast.EffectDecl: "type_params",
    ast.AbilityDecl: "type_params",
}

#: The constructor spellings: in an expression, in a pattern, in a
#: ``data`` declaration, and a destructure's shape (`let MkBox<…>`).  A
#: shape named by its type (`let Wrap<…>`) is in no constructor table, so
#: it keeps its spelling, and the SMT layer reads it by the value's sort
#: (#1924).
_CTOR_NODES = (
    ast.ConstructorCall, ast.NullaryConstructor, ast.ConstructorPattern,
    ast.NullaryPattern, ast.Constructor, ast.LetDestruct,
)

#: The nodes that declare a type's or a constructor's name.
_TYPE_DECL_NODES = (ast.DataDecl, ast.TypeAliasDecl, ast.Constructor)

_Named = TypeVar("_Named")


def _type_params_over(
    node: ast.Node, bound: frozenset[str],
) -> frozenset[str]:
    """The type parameters in scope inside *node*, *bound* being those in
    scope over it."""
    scope = _TYPE_PARAM_SCOPES.get(type(node))
    return (bound if scope is None
            else bound | frozenset(getattr(node, scope) or ()))


def _denoted(
    node: ast.Node, types: Mapping[str, _Named], ctors: Mapping[str, _Named],
    bound: frozenset[str],
) -> _Named | None:
    """What the type's or constructor's name *node* writes denotes, of a
    namespace's *types* and *ctors*; ``None`` where they have no entry, and
    for a name a type parameter in scope binds (*bound*), which is the
    parameter's.  The one reading of a written name: the link step renames
    by it, and :meth:`Binding.uses` answers by it."""
    name_field = _renamed_field(node)
    if name_field is None:
        return None
    name = getattr(node, name_field)
    if isinstance(node, _CTOR_NODES):
        return ctors.get(name)
    return None if name in bound else types.get(name)


def _renamed(
    node: object, types: Mapping[str, str], ctors: Mapping[str, str],
    bound: frozenset[str],
) -> object:
    """*node* with every data type, type alias and constructor name the
    namespace writes spelled by its link name (#1694): *types* and *ctors*
    map the names to rename.  A name a type parameter in scope binds
    (*bound*) is the parameter's, so it keeps its spelling.  Nodes are
    rebuilt only where something changed, and keep their spans."""
    if isinstance(node, ast.Node):
        bound = _type_params_over(node, bound)
        changed: dict[str, Any] = {}
        for f in fields(node):
            old = getattr(node, f.name)
            new = _renamed(old, types, ctors, bound)
            if new is not old:
                changed[f.name] = new
        renamed = _denoted(node, types, ctors, bound)
        name_field = _renamed_field(node)
        if renamed is not None and name_field is not None:
            changed[name_field] = renamed
        return replace(node, **changed) if changed else node
    if isinstance(node, tuple):
        walked = tuple(_renamed(x, types, ctors, bound) for x in node)
        if any(a is not b for a, b in zip(walked, node)):
            return walked
        return node
    return node


def _renamed_field(node: ast.Node) -> str | None:
    """The field of *node* that holds a type's or a constructor's name."""
    if isinstance(node, (ast.NamedType, ast.DataDecl, ast.TypeAliasDecl)):
        return "name"
    if isinstance(node, (ast.SlotRef, ast.ResultRef)):
        return "type_name"
    if isinstance(node, ast.LetDestruct):
        return "constructor"
    if isinstance(node, _CTOR_NODES):
        # A constructor the compiler wrote with its owner stated is the
        # prelude's (`compare`'s `Less`, #1414), whatever the program holds.
        if isinstance(node, ast.NullaryConstructor) and node.owner:
            return None
        return "name"
    return None


def relink_calls_to(
    decl: ast.FnDecl, targets: Collection[DeclId], binding: Binding,
) -> ast.FnDecl:
    """*decl* with each call *binding* binds to one of *targets* naming it
    by its link name, and every other call as written.  *decl* must be a
    declaration *binding* was computed over."""
    calls = {
        key: ident for key, ident in binding.calls.items()
        if ident in targets
    }
    return cast(ast.FnDecl, _relink(decl, calls))


def bare_name(link_name: str) -> str:
    """The source name a declaration's link name was made from: the last
    ``$where$`` segment of a helper's, the name after a module path's."""
    name = link_name.rpartition("$where$")[2]
    if name.startswith("mod$"):
        name = name.rpartition("$")[2]
    return name


def display_names(binding: Binding) -> dict[str, str]:
    """Each module declaration's link name to the spelling a message shows
    for it: the name it is declared under (a helper's chained under its
    parent's, ``f$where$h``).  The file a message or a trap frame names
    says which module the declaration is in."""
    return {
        ident.link_name: DeclId(ENTRY, ident.name, ident.scope).link_name
        for ident in binding.decls
        if ident.owner not in (ENTRY, PRELUDE, BUILTIN)
    }


def display_name(name: str, names: Mapping[str, str]) -> str:
    """*name* as a message shows it: its :func:`display_names` spelling, or,
    for a clone of a declaration or a helper hoisted from one, that
    declaration's spelling with the clone's suffix kept."""
    shown = names.get(name)
    if shown is not None:
        return shown
    best = ""
    for link_name in names:
        if (len(link_name) > len(best)
                and name.startswith(link_name + "$")):
            best = link_name
    shown = names[best] + name[len(best):] if best else name
    return display_clone_types(shown)[0]


#: A module data type's identity (:data:`_TYPE_LINK_NAME`) as a clone's
#: name carries it, escaped by :func:`vera.monomorphize.mangle_type_name`:
#: `$` is ``_U24_`` and ``_`` is ``__``, so each path segment and the type's
#: name are whole escape units and the run ends where the next unit
#: (``_R``, ``_C``, ``_J``) or the name does.
_MANGLED_TYPE_LINK_NAME = re.compile(
    r"mod_U24_((?:[a-z](?:[A-Za-z0-9]|__)*_U24_)+)([A-Z](?:[A-Za-z0-9]|__)*)")


def display_clone_types(*texts: str) -> tuple[str, ...]:
    """*texts*, one message's or one frame's parts, with every module data
    type a clone's name carries spelled as :func:`display_type_names`
    spells a type (#1694): ``epick$Shape`` for the clone of ``epick`` at
    ``mod$cm$Shape``, and the module's name before the type's
    (``cm.Shape``) where another type of that name meets it: a second
    module's, or the entry file's own, written bare in the message or in a
    clone's suffix (#1774)."""
    if not any("_U24_" in text for text in texts):
        return texts
    found: dict[str, tuple[str, str]] = {}
    for text in texts:
        for match in _MANGLED_TYPE_LINK_NAME.finditer(text):
            segments = match.group(1).split("_U24_")[:-1]
            found[match.group(0)] = (
                ".".join(seg.replace("__", "_") for seg in segments),
                match.group(2).replace("__", "_"))
    owners: dict[str, set[str]] = {}
    for path, name in found.values():
        owners.setdefault(name, set()).add(path)
    rest = _TYPE_LINK_NAME.sub(" ", " ".join(
        _MANGLED_TYPE_LINK_NAME.sub(" ", text) for text in texts))

    def bare_use(name: str) -> bool:
        """Whether the entry's own type of *name* is in the texts: written
        as a word, or as a unit of a clone's suffix (``pair$Shape_J``)."""
        unit = re.escape(name.replace("_", "__"))
        return (re.search(rf"(?<![A-Za-z0-9_$.]){re.escape(name)}"
                          rf"(?![A-Za-z0-9_])", rest) is not None
                or re.search(rf"(?:\$|_[JL]){unit}(?=_[JRC]|[^A-Za-z0-9_]|$)",
                             rest) is not None)

    def spelled(match: re.Match[str]) -> str:
        path, name = found[match.group(0)]
        return (f"{path}.{name}" if len(owners[name]) > 1 or bare_use(name)
                else name)

    return tuple(_MANGLED_TYPE_LINK_NAME.sub(spelled, text) for text in texts)


def display_text(text: str, names: Mapping[str, str]) -> str:
    """*text* with every link name in it spelled as :func:`display_name`
    spells it, the longest first so no name is rewritten inside another."""
    if "$" not in text:
        return text
    for link_name in sorted(names, key=len, reverse=True):
        if link_name in text:
            text = text.replace(link_name, names[link_name])
    return text


#: A module data type's identity, ``mod$<path>$<Name>`` (:class:`DeclId`):
#: the path's segments, then the type's upper-case name, and nothing after
#: it, so a constructor's or a clone's longer name is not read as one.
_TYPE_LINK_NAME = re.compile(
    r"mod\$((?:[a-z][A-Za-z0-9_]*\$)+)([A-Z][A-Za-z0-9_]*)(?![A-Za-z0-9_$])")


def display_type_names(*texts: str) -> tuple[str, ...]:
    """*texts*, one diagnostic's parts, with every module data type's
    identity spelled as a reader writes the type (#1694).

    A type shows its name, ``Shape``.  Where the diagnostic would then show
    two different types alike, two modules' ``Shape``s or a module's beside
    the file's own, each module's is qualified by its module, ``liba.Shape``,
    so the message names both owners.  The parts are read together, so a
    fix never names the type its description qualified ambiguously.
    """
    if not any("mod$" in text for text in texts):
        return texts
    shown: dict[str, tuple[str, str]] = {}
    for text in texts:
        for match in _TYPE_LINK_NAME.finditer(text):
            path = match.group(1)[:-1].replace("$", ".")
            shown[match.group(0)] = (path, match.group(2))
    if not shown:
        return texts
    owners: dict[str, set[str]] = {}
    for link_name, (_path, name) in shown.items():
        owners.setdefault(name, set()).add(link_name)
    rest = " ".join(_TYPE_LINK_NAME.sub(" ", text) for text in texts)

    def spelled(match: re.Match[str]) -> str:
        path, name = shown[match.group(0)]
        bare_use = re.search(
            rf"(?<![A-Za-z0-9_$.]){name}(?![A-Za-z0-9_])", rest)
        if len(owners[name]) > 1 or bare_use is not None:
            return f"{path}.{name}"
        return name

    return tuple(_TYPE_LINK_NAME.sub(spelled, text) for text in texts)


#: A user constructor's link name (:class:`DeclId`): its data type's link
#: name, a module's ``mod$<path>$<Type>`` or an entry file's ``<Type>``,
#: then ``$<Name>``.  Not inside a longer ``$`` chain, so a clone's
#: type-argument suffix is not read as one.
_CTOR_LINK_NAME = re.compile(
    r"(?<![A-Za-z0-9_$])(?:mod\$(?:[a-z][A-Za-z0-9_]*\$)+)?"
    r"[A-Z][A-Za-z0-9_]*\$([A-Z][A-Za-z0-9_]*)(?![A-Za-z0-9_$])")


def display_link_names(
    texts: Sequence[str], fn_names: Mapping[str, str],
) -> tuple[str, ...]:
    """*texts*, one diagnostic's parts, with every link name the linked
    program holds spelled as a reader writes it: a function's through
    *fn_names* (:func:`display_names`), a constructor's as its own name, and
    a data type's by :func:`display_type_names`."""
    shown = [display_text(text, fn_names) if fn_names else text
             for text in texts]
    shown = [_CTOR_LINK_NAME.sub(lambda m: m.group(1), text)
             if "$" in text else text for text in shown]
    return display_type_names(*display_clone_types(*shown))


#: A string literal as `vera.ast.format_expr` renders one, escapes included.
_STRING_LITERAL = re.compile(r'"(?:[^"\\]|\\.)*"')


def display_message(
    message: str, fn_names: Mapping[str, str] | None = None,
) -> str:
    """A runtime message the compiler composed from the linked program,
    with every link name in it spelled as a reader writes it: a function's
    and a helper's through *fn_names* (:func:`display_names`), a
    constructor's and a data type's as :func:`display_link_names` spells
    them.  A string literal the message quotes is the program's text and is
    left as written."""
    if "$" not in message:
        return message
    pieces: list[str] = []
    last = 0
    for match in _STRING_LITERAL.finditer(message):
        pieces.append(message[last:match.start()])
        pieces.append(match.group(0))
        last = match.end()
    pieces.append(message[last:])
    outside = display_link_names(pieces[0::2], fn_names or {})
    pieces[0::2] = outside
    return "".join(pieces)


@dataclass(frozen=True)
class Linked:
    """The program, its modules and its prelude, every declaration under
    its link name (:func:`link_program`)."""

    program: ast.Program
    modules: list[ResolvedModule]
    #: The prelude declarations the binding bound, which are the ones to
    #: compile (their link names are their own).
    prelude: tuple[ast.TopLevelDecl, ...]
    #: The buffer the prelude declarations' spans index into.
    prelude_source: str
    binding: Binding


def link(
    program: ast.Program,
    resolved_modules: Sequence[ResolvedModule],
    binding: Binding,
) -> tuple[ast.Program, list[ResolvedModule]]:
    """The entry *program* and its *resolved_modules*, linked.

    Every module's top-level function takes its link name
    (``mod$<path>$<name>``), every ``where`` helper its own
    (``<parent>$where$<name>``), and every call *binding* binds names the
    declaration it calls by that link name: a qualified call becomes a plain
    call of the name.  So no two declarations share a name, and a consumer
    looking a call's name up finds the one declaration the call means
    without asking which namespace or which ``where`` block it sits in.
    Every data type, type alias and constructor name is spelled the same
    way (#1694): a module's type and alias by ``mod$<path>$<Name>``, every
    user constructor by ``<its type's link name>$<Name>``, the prelude's and
    the built-ins' as they are.  Every node keeps its span.
    """
    linked = [
        replace(mod, program=_link_program(mod.program, mod.path, binding))
        for mod in resolved_modules
    ]
    return _link_program(program, ENTRY, binding), linked


def link_program(
    program: ast.Program,
    resolved_modules: Sequence[ResolvedModule],
) -> Linked:
    """:func:`link` over a fresh binding of *program*, its modules and the
    prelude they are compiled with."""
    from vera.prelude import prelude_declarations

    modules = {mod.path: mod.program for mod in resolved_modules}
    imports = import_tables(program, modules)
    prelude, prelude_source = prelude_declarations(program, modules, imports)
    binding = bind_program(
        program, resolved_modules, prelude, imports=imports)
    linked_program, linked_modules = link(program, resolved_modules, binding)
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


def source_twins(
    written: object, linked: object, into: dict[int, ast.Node] | None = None,
) -> dict[int, ast.Node]:
    """Each node the link step rebuilt in *linked*, by ``id``, to the node
    of *written* it was rebuilt from (:func:`link`).

    The link step rebuilds a node only where a name under it changed and
    keeps every other node as it is, so the two trees are walked in step: a
    node that is *written*'s own stops the walk, and a rebuilt one is
    recorded and descended field by field.  A qualified call is rebuilt as a
    plain one, whose arguments are its own.  So a message about a node of
    the linked program quotes the program as it is written: a qualified call
    with its path, each name as declared.
    """
    out: dict[int, ast.Node] = {} if into is None else into
    for old, new in _rebuilt_nodes(written, linked):
        out[id(new)] = old
    return out


def linked_twins(
    written: object, linked: object, into: dict[int, ast.Node] | None = None,
) -> dict[int, ast.Node]:
    """Each node of *written* the link step rebuilt, by ``id``, to the node
    of *linked* it became: :func:`source_twins` read the other way.

    A refinement type the checker computed holds its predicate as the
    program writes it (``vera.types.RefinedType``), and the verifier
    verifies the linked program, whose tables are keyed by the linked
    nodes.  The predicate's twin is the one the verifier reads: its calls,
    types and constructors are spelled by their link names, so each names
    the declaration its own namespace binds it to (#1694)."""
    out: dict[int, ast.Node] = {} if into is None else into
    for old, new in _rebuilt_nodes(written, linked):
        out[id(old)] = new
    return out


def with_linked_predicates(ty: Type, twins: Mapping[int, ast.Node]) -> Type:
    """*ty* with each refinement predicate in it read as its twin in *twins*
    (:func:`vera.binding.linked_twins`), and *ty* itself where nothing in
    it has a twin (#1694)."""
    if isinstance(ty, RefinedType):
        base = with_linked_predicates(ty.base, twins)
        predicate = cast(ast.Expr, twins.get(id(ty.predicate), ty.predicate))
        if base is ty.base and predicate is ty.predicate:
            return ty
        return RefinedType(base, predicate)
    if isinstance(ty, AdtType):
        args = tuple(with_linked_predicates(a, twins) for a in ty.type_args)
        if all(a is b for a, b in zip(args, ty.type_args)):
            return ty
        return AdtType(ty.name, args)
    if isinstance(ty, FunctionType):
        params = tuple(with_linked_predicates(p, twins) for p in ty.params)
        ret = with_linked_predicates(ty.return_type, twins)
        effect = ty.effect
        if isinstance(effect, ConcreteEffectRow):
            instances = {
                inst: tuple(with_linked_predicates(a, twins)
                            for a in inst.type_args)
                for inst in effect.effects
            }
            if any(any(a is not b for a, b in zip(args, inst.type_args))
                   for inst, args in instances.items()):
                effect = ConcreteEffectRow(
                    frozenset(EffectInstance(inst.name, args)
                              for inst, args in instances.items()),
                    effect.row_var)
        if (ret is ty.return_type and effect is ty.effect
                and all(a is b for a, b in zip(params, ty.params))):
            return ty
        return FunctionType(params, ret, effect)
    return ty


def _rebuilt_nodes(
    written: object, linked: object,
) -> Iterator[tuple[ast.Node, ast.Node]]:
    """Each node of *linked* the link step rebuilt, with the node of
    *written* it was rebuilt from (:func:`source_twins`)."""
    stack: list[tuple[object, object]] = [(written, linked)]
    while stack:
        old, new = stack.pop()
        if new is old:
            continue
        if isinstance(new, ast.Node) and isinstance(old, ast.Node):
            yield old, new
            for f in fields(new):
                if hasattr(old, f.name):
                    stack.append((getattr(old, f.name), getattr(new, f.name)))
        elif (isinstance(new, tuple) and isinstance(old, tuple)
                and len(new) == len(old)):
            stack.extend(zip(old, new))
