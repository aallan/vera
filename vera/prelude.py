"""Standard prelude — the library's injection.

The prelude makes ``Option<T>``, ``Result<T, E>``, ``Ordering``, and
``UrlParts`` available in every program without explicit ``data``
declarations, with the Option and Result combinators, and ``Json``,
``HtmlNode``, ``Decimal``, ``Request`` and ``Response`` with their
functions in a program that uses them.  Every declaration is Vera source in the
package's ``library/`` directory (:data:`LIBRARY_DIR`), which this module
reads.

All prelude declarations are prepended to the program's AST.  The prelude
is a module whose names are reserved (#1469): a declaration that takes one
is refused at check (E151 for a function, E158 for a type), so no
declaration a program makes stands in for a prelude one, and the prelude
injects its declarations whatever the program declares.
"""

from __future__ import annotations

import functools
import itertools
import re
from collections.abc import Callable, Iterable, Iterator, Mapping
from pathlib import Path
from types import MappingProxyType
from typing import TYPE_CHECKING

from vera import ast
from vera.heads import FnHead, Head, read_heads

if TYPE_CHECKING:  # pragma: no cover — vera.builtins reads this module
    from vera.binding import ImportTable
    from vera.builtins import BuiltinSpec, Signature
    from vera.environment import AdtInfo
    from vera.naming import AliasEnv


# #851 — synthetic origin filename for prelude-injected declarations.
# Injected FnDecls carry spans that index into the library's joined
# source text (returned by :func:`inject_prelude`), NOT into the
# user's file.  Diagnostics about prelude declarations must cite this
# synthetic file and resolve source lines against that text, so a
# prelude line number is never rendered against user source (#851's
# misattribution defect).
PRELUDE_FILE = "<prelude>"

# The prelude's NAMESPACE token (#1316).  Spec §8.4.1 scopes the alias
# namespace to the declaring module, and the prelude is a namespace like any
# other: its combinator bodies are injected into whatever program is being
# compiled, but they were DECLARED here, so they resolve type names against the
# prelude's own aliases and data types — never the entry file's.  Shaped as a
# module path so codegen's `_module_alias_scope` can install it with no special
# case; `<` cannot begin a module-path segment (§8.1 restricts them to
# identifiers), so it can never collide with a real module.
PRELUDE_NAMESPACE: tuple[str, ...] = (PRELUDE_FILE,)


# =====================================================================
# The library's Vera source
# =====================================================================
#
# The prelude's declarations are Vera source in ``.vera`` files shipped
# inside the package, under :data:`LIBRARY_DIR`, each in canonical form
# (``vera fmt``): the ONE place a library declaration is written.  This
# module reads them; nothing else writes a prelude declaration.
#
# Every file is a block injected whole: the ones of :data:`EVERY_PROGRAM`
# into every program, any other only into a program (or a module it imports)
# that uses it.  Which blocks a program takes is the only part of the prelude
# decided per program (:func:`prelude_declarations`), and it is a choice
# among the files, not source generated for the program.  Which of the
# functions they declare the compiled module holds is the typed program's
# (:attr:`vera.typed.TypedProgram.library`).
#
# A command reads the heads of every file (:mod:`vera.heads`: the names, the
# signatures, the contracts, the data types), and the bodies of the files its
# program takes, and no others.  :class:`_LibraryFile` holds both.
#
# The type parameters and the closure-parameter aliases the combinators
# use are in the reserved ``Vera`` namespace (#869, #1184, #1221): a
# combinator is a template reaching code generation only through its
# clones, and E154 keeps user programs out of the namespace, so no name a
# user declares re-types one of the library's.

#: The package directory the library's ``.vera`` files are shipped in
#: (``[tool.setuptools.package-data]`` in ``pyproject.toml``).
LIBRARY_DIR = Path(__file__).parent / "library"

#: The library functions a handler's host calls (``serve.vera``, spec
#: section 9.5.6).  No call in the program reaches them: the typed program
#: holds them when ``handle`` is a handler, and the module exports them.
HOST_CALLED: tuple[str, ...] = ("vera_request", "vera_response")

#: The library's files, by name, in the order they are injected: the
#: order of the text their declarations' spans index into
#: (:func:`_library_text`).
LIBRARY_FILES: tuple[str, ...] = (
    "core", "option", "result", "array", "string", "unicode", "io", "random",
    "math", "json", "html", "markdown", "decimal", "regex", "request",
    "response", "serve",
)

#: The files every program is compiled with.  A program takes any other when
#: it, or a module it imports, uses it (:func:`prelude_declarations`).
EVERY_PROGRAM = frozenset({
    "core", "option", "result", "array", "string", "io", "random"})


@functools.lru_cache(maxsize=None)
def library_source(name: str) -> str:
    """The Vera source of the library file *name* (:data:`LIBRARY_FILES`),
    read as every command reads a program (:func:`vera.parser.read_source`:
    UTF-8, every line end a ``\\n``).  Cached: the files are the package's."""
    from vera.parser import read_source

    return read_source(LIBRARY_DIR / f"{name}.vera")


@functools.lru_cache(maxsize=None)
def _library_text() -> str:
    """Every library file, in :data:`LIBRARY_FILES` order, joined into the
    one text a library declaration's span indexes into.  It is the whole
    library whichever files a program takes, so a declaration has one
    position in every program, and no two files share a line.

    Cached, as each file's text is (:func:`library_source`): every program's
    link holds this buffer (:func:`prelude_declarations`), so one joined for
    each program is a copy of the whole library in each result a process
    keeps."""
    return "\n".join(map(library_source, LIBRARY_FILES))


class _LibraryFile:
    """The library file *name*, read as far as it has been asked for: its
    heads, and its declarations with their bodies.  Both are placed at the
    file's lines of :func:`_library_text`.

    One of each file in a process (:func:`_library_file`), whichever program
    first asks, and every caller is handed the same trees.  That is sound
    because a tree is never changed after it is built: every AST node is a
    frozen dataclass holding tuples, and the passes that read the prelude
    build new nodes rather than write onto these (the one write a later pass
    makes onto a node, a ``node_id``, is made only to a node that has none,
    and :func:`vera.transform.transform` numbers every node here)."""

    def __init__(self, name: str) -> None:
        self.name = name

    def _placed(self) -> str:
        """The file's text, below as many empty lines as the files before it
        and the line that joins each to the next take."""
        before = LIBRARY_FILES[:LIBRARY_FILES.index(self.name)]
        return "\n" * sum(
            library_source(name).count("\n") + 1 for name in before
        ) + library_source(self.name)

    @functools.cached_property
    def heads(self) -> tuple[Head, ...]:
        """What the file declares, without a function's body."""
        return read_heads(self._placed(), self.name)

    @functools.cached_property
    def declarations(self) -> tuple[ast.TopLevelDecl, ...]:
        """The file's declarations whole, for a program that takes it."""
        return _parse_source(self._placed()).declarations


@functools.lru_cache(maxsize=None)
def _library_file(name: str) -> _LibraryFile:
    """The library file *name* (:data:`LIBRARY_FILES`): the one place what
    is read of it is held.  :func:`clear_parsed_library` empties it."""
    return _LibraryFile(name)


def clear_parsed_library() -> None:
    """Forget what was read of every library file (:func:`_library_file`)
    and the text the files join into (:func:`_library_text`), so the next
    program reads the library afresh.  For tests."""
    _library_file.cache_clear()
    _library_text.cache_clear()


def _library_heads() -> Iterator[Head]:
    """Everything the library declares, in file order, without bodies."""
    for name in LIBRARY_FILES:
        yield from _library_file(name).heads


def _library_fns() -> Iterator[FnHead]:
    """Every function the library declares, in file order."""
    for head in _library_heads():
        if isinstance(head, FnHead):
            yield head


@functools.lru_cache(maxsize=1)
def library_function_names() -> frozenset[str]:
    """Every function the library declares in Vera source.

    Each is a real Vera ``FnDecl`` injected by :func:`inject_prelude`.  Read
    by :func:`reserved_function_names`, which reserves them (#1469): no
    program declaration may take one (E151).  Read too by the resolver
    pass, which binds a call of one to the prelude's declaration.  Derived
    by reading the library's files, so a function joins by being written
    there.  The iterative array built-ins
    (``array_map`` / ``array_filter`` / ``array_fold``) are not here: they
    are code-generation-modelled built-ins like ``abs``.
    """
    return frozenset(decl.name for decl in _library_fns())


# =====================================================================
# Reserved names (#1469)
# =====================================================================
#
# The prelude is a module whose names are reserved: no declaration in the
# entry file or in any module may take one, whatever its shape.  This block
# is the ONE place the reserved set is composed; the checker's refusals
# (E151 for a function, E158 for a type) and the rendered lists in
# KNOWN_ISSUES.md and SKILL.md all read it.

#: The built-in data types the type checker registers itself rather than
#: from prelude source (spec §9.7.3).
BUILTIN_ADT_NAMES: tuple[str, ...] = ("MdBlock", "MdInline")

#: The built-in type names code generation recognises by name (spec §9.4):
#: how a value of one is rendered, compared and laid out.
BUILTIN_TYPE_NAMES: tuple[str, ...] = (
    "Array", "Future", "Map", "Set", "Tuple")

#: The built-in type names that are also the name of the type's constructor.
#: The checker reserves these in the constructor namespace too (E158).
BUILTIN_TYPE_CONSTRUCTORS: tuple[str, ...] = ("Future", "Tuple")


#: The library's reserved namespace (spec §8.4.1), in both of its forms: a
#: type name beginning ``Vera`` followed by an uppercase letter or digit
#: (``VeraOptionMapFn``, ``VeraA``), and a function name beginning ``vera_``
#: (``vera_json_cell``).  Anchored, and exact: ``Veranda``, ``vera`` and
#: ``veranda_count`` are ordinary names.  A type name is an ``UPPER_IDENT``
#: and a function name a ``LOWER_IDENT``, so one pattern answers for both.
#: The two prefixes are written here and nowhere else.
_TYPE_PREFIX = "Vera"
_FUNCTION_PREFIX = "vera_"
_LIBRARY_NAMESPACE_RE = re.compile(
    rf"\A(?:{_TYPE_PREFIX}[A-Z0-9]|{re.escape(_FUNCTION_PREFIX)})")


def in_library_namespace(name: str) -> bool:
    """Whether *name* is in the library's reserved namespace (spec §8.4.1).

    The one predicate every reader asks: the checker's E154 refusals of a
    declaration and of a mention, in every position a type or a function
    name is written, and :func:`library_builtins`, which leaves a library
    function under the prefix out of the built-ins.  A program can neither
    declare nor mention such a name; the library's own sources can.
    """
    return _LIBRARY_NAMESPACE_RE.match(name) is not None


def outside_library_namespace(name: str, taken: Callable[[str], bool]) -> str:
    """The name an E154 suggests in place of *name*, which is in the
    library's reserved namespace (spec §8.4.1, #1731).

    The first of these that begins as its form's identifier must (a
    lowercase letter for a function, an uppercase one for a type), is not
    in the namespace and is not *taken*: the rest of *name* after its
    prefix; ``my_`` (``My`` for a type) before the rest, or before *name*
    itself when the rest is empty; then that with ``2``, ``3`` and on
    after it.  Every E154 that prints a replacement asks this, so the
    name it prints is one the program can take wherever *taken* holds
    every name refused there.  Deterministic, and it ends when *taken*
    holds finitely many names: each candidate is tried once, in order.
    """
    if not in_library_namespace(name):
        raise ValueError(f"{name!r} is not in the library's namespace")
    type_form = name.startswith(_TYPE_PREFIX)
    prefix, lead = ((_TYPE_PREFIX, "My") if type_form
                    else (_FUNCTION_PREFIX, "my_"))
    rest = name[len(prefix):]
    base = lead + (rest or name)

    def usable(candidate: str) -> bool:
        first = candidate[:1]
        begins = first.isupper() if type_form else first.islower()
        return (begins and first.isascii()
                and not in_library_namespace(candidate)
                and not taken(candidate))

    for candidate in (rest, base):
        if usable(candidate):
            return candidate
    for n in itertools.count(2):  # pragma: no branch — ends at a free name
        if usable(f"{base}{n}"):
            return f"{base}{n}"
    raise AssertionError("unreachable")  # pragma: no cover


@functools.lru_cache(maxsize=1)
def reserved_function_names() -> frozenset[str]:
    """The function names no declaration may take: every function the
    prelude declares (#1469).  A ``fn`` or a ``where`` helper of one of
    these names is refused at check (E151), as a built-in's is.  A library
    function in the reserved namespace (:func:`in_library_namespace`) is
    not here: E154 refuses a declaration of it, as of any name there."""
    return frozenset(n for n in library_function_names()
                     if not in_library_namespace(n))


@functools.lru_cache(maxsize=1)
def reserved_type_names() -> frozenset[str]:
    """The type names no declaration may take: the prelude's data types,
    the built-in data types and the built-in type names (#1469).  A
    ``data`` declaration, a ``type`` alias or a type parameter of one of
    these names is refused at check (E158).  A library data type in the
    reserved namespace is not here, as a function there is not in
    :func:`reserved_function_names`: E154 refuses any name there."""
    return (frozenset(n for n in prelude_adt_names() if not in_library_namespace(n))
            | frozenset(BUILTIN_ADT_NAMES) | frozenset(BUILTIN_TYPE_NAMES))


@functools.lru_cache(maxsize=1)
def builtin_constructor_names() -> frozenset[str]:
    """Every constructor in scope in a program that declares none: those of
    the prelude's data types, of the built-in data types, and of the
    built-in types that are their own constructors, bar one in the
    library's reserved namespace, which no program names.  The type of each is
    one of :func:`reserved_type_names`.  A name here is not reserved by
    being here: a program's own data type may have a constructor called
    ``Some``."""
    from vera.environment import TypeEnv

    registered = TypeEnv().data_types
    return frozenset(itertools.chain(
        (ctor.name for decl in prelude_data_decls().values()
         for ctor in decl.constructors
         if not in_library_namespace(ctor.name)),
        *(registered[name].constructors for name in BUILTIN_ADT_NAMES),
        BUILTIN_TYPE_CONSTRUCTORS,
    ))


# =====================================================================
# Detection helpers
# =====================================================================

#: The names through which a program uses each demand-injected block: its
#: type, its constructors, and the built-ins whose signatures carry it.
_JSON_NAMES = frozenset({
    "Json", "JNull", "JBool", "JNumber", "JString", "JArray", "JObject",
    "json_parse", "json_stringify",
    "json_get", "json_has_field", "json_type",
    "json_keys", "json_array_get", "json_array_length",
    # #366 — typed accessors and compound field accessors
    "json_as_string", "json_as_number", "json_as_bool", "json_as_int",
    "json_as_array", "json_as_object",
    "json_get_string", "json_get_number", "json_get_bool",
    "json_get_int", "json_get_array",
})
_HTML_NAMES = frozenset({
    "HtmlNode", "HtmlElement", "HtmlText", "HtmlComment", "HtmlDocument",
    "html_parse", "html_to_string", "html_query", "html_text",
    "html_attr",
})
#: The Markdown file's functions.  Its data types are the checker's own
#: (:data:`BUILTIN_ADT_NAMES`), so a program that only builds an ``MdBlock``
#: demands nothing.
_MD_NAMES = frozenset({
    "md_parse", "md_render", "md_has_heading", "md_has_code_block",
    "md_extract_code_blocks",
})


@functools.lru_cache(maxsize=None)
def _file_names(name: str) -> frozenset[str]:
    """The functions and data types the library file *name* declares, its
    `vera_` helpers among them, read off the file, so a declaration joins by
    being written there.  No other library file names one of the maths
    file's, the `Decimal` file's, the regular expressions' or the Unicode
    file's, so a program is compiled with one only when it, or a module it
    imports, does (#1731, #509): the maths file is about 1,500 lines, and
    checking it into every program made a trivial program's compile nine
    times slower."""
    return frozenset(
        head.name for head in _library_file(name).heads
        if isinstance(head, (FnHead, ast.DataDecl)))


_HTTP_SERVER_NAMES = frozenset({"Request", "Response", "HttpServer"})
#: Per HttpServer type, the names that use that type: the type (which is
#: also its constructor's name) and the effect a handler declares.  The
#: entry's demand reads the block's names together (`_HTTP_SERVER_NAMES`);
#: a module's is per type (:func:`_modules_demand`).
_HTTP_SERVER_TYPE_NAMES = {
    "Request": frozenset({"Request", "HttpServer"}),
    "Response": frozenset({"Response", "HttpServer"}),
}


def _mentions(program: ast.Program, names: frozenset[str]) -> bool:
    """Whether any declaration of *program* names one of *names*: a type,
    a slot reference, a call or a constructor (:func:`_node_mentions`)."""
    return any(_node_mentions(tld.decl, names) for tld in program.declarations)


def _source_mentions_json(program: ast.Program) -> bool:
    """Check if user code references Json types or constructors.

    Walks all declarations (not just FnDecl) looking for Json-related
    AST nodes in parameters, return types, and bodies (via recursive
    field scan).  This catches modules that use Json values imported
    from other modules or received as parameters.
    """
    return _mentions(program, _JSON_NAMES)


def _source_mentions_html(program: ast.Program) -> bool:
    """Check if user code references HtmlNode types or constructors."""
    return _mentions(program, _HTML_NAMES)


def _source_mentions_http_server(program: ast.Program) -> bool:
    """Check if user code references the HttpServer handler types (#305)."""
    return _mentions(program, _HTTP_SERVER_NAMES)


def _imported_type_names(table: ImportTable | None) -> set[str]:
    """The data type names a namespace imports, and their constructors'.

    Importing a type brings its constructors with it (§8.4.2), so each of
    these names means the imported declaration there, whatever the prelude
    calls by the same name.  What a namespace imports is the binder's
    import table (:class:`vera.binding.ImportTable`)."""
    if table is None:  # pragma: no cover — every module has a table
        return set()
    return {*table.data_types, *table.constructors}


def _modules_demand(
    modules: Mapping[tuple[str, ...], ast.Program],
    imports: Mapping[tuple[str, ...], ImportTable],
    names: frozenset[str],
) -> bool:
    """Whether an imported module uses a demand-injected prelude block.

    A module demands the block when it writes one of the block's *names*
    that means the PRELUDE's declaration there.  A type name the module
    imports, and a constructor of such a type, means the imported one and
    demands nothing: a module that imports `a`'s type with a `JNull`
    constructor means `a`'s by `JNull` (PR #1508 review).  The prelude's
    own type names are reserved (#1469, E158), so no module declares or
    exports one; every other mention demands the block: `json_parse`, or a
    constructor only the prelude's type declares, makes a value of the
    prelude's type.
    """
    return any(
        _mentions(module, names - _imported_type_names(imports.get(path)))
        for path, module in modules.items())


def _node_mentions(node: object, names: frozenset[str]) -> bool:
    """Recursively check if any AST node references one of the names."""
    if isinstance(node, ast.NamedType):
        if node.name in names:
            return True
    if isinstance(node, ast.SlotRef):
        if node.type_name in names:
            return True
    if isinstance(node, (ast.FnCall, ast.ConstructorCall)):
        if node.name in names:
            return True
    if isinstance(node, ast.NullaryConstructor):
        if node.name in names:
            return True
    # Recurse into dataclass fields
    if hasattr(node, "__dataclass_fields__"):
        for field_name in node.__dataclass_fields__:
            val = getattr(node, field_name, None)
            if val is None:
                continue
            if isinstance(val, (list, tuple)):
                for item in val:
                    if hasattr(item, "__dataclass_fields__"):
                        if _node_mentions(item, names):
                            return True
            elif hasattr(val, "__dataclass_fields__"):
                if _node_mentions(val, names):
                    return True
    return False


# =====================================================================
# Parsing helpers
# =====================================================================

def _parse_source(source: str) -> ast.Program:
    """Parse and transform Vera source into an AST Program."""
    from vera.parser import parse
    from vera.transform import transform

    tree = parse(source)
    return transform(tree)


# =====================================================================
# Public API
# =====================================================================

#: The prefix the prelude's generic combinators give each type variable, so
#: that a user's own `T` never meets one (`VeraT` is the registry's `T`).
_PRELUDE_TYPEVAR_PREFIX = "Vera"


@functools.lru_cache(maxsize=1)
def prelude_forall_vars_read() -> Mapping[str, frozenset[str]]:
    """Which type variables each generic prelude combinator reads, by name,
    in the registry's spelling (``option_unwrap_or`` reads ``T``) (#1870).

    A built-in whose lowering is the prelude's Vera body reads its type
    variables there, and the E206 judgment (a generic instantiated at a
    zero-size type where its body reads the variable) asks which it reads.
    The answer is the one a declaration gets
    (``vera.registration._forall_vars_read``), over the prelude's own
    declaration, so the two cannot disagree.  This reads bodies, of the
    files that declare a generic built-in, and ``TypeEnv`` asks it for
    every program: those files are among :data:`EVERY_PROGRAM`.  Cached:
    the files are the package's.
    """
    from vera.registration import _forall_vars_read

    generic = {fn.name: fn.file for fn in _library_fns()
               if fn.forall_vars and _is_builtin(fn)}
    read: dict[str, frozenset[str]] = {}
    for name in dict.fromkeys(generic.values()):
        for tld in _library_file(name).declarations:
            if (isinstance(tld.decl, ast.FnDecl)
                    and tld.decl.name in generic):
                read[tld.decl.name] = frozenset(
                    _registry_var(v) for v in _forall_vars_read(tld.decl))
    return MappingProxyType(read)


def _registry_var(name: str) -> str:
    """A library type variable as the registry spells it: ``VeraT`` is
    ``T``.  The library writes its own in the reserved ``Vera`` namespace;
    the registry's are namespaced again where ``TypeEnv`` registers them
    (#970)."""
    return name.removeprefix(_PRELUDE_TYPEVAR_PREFIX)


#: The library files whose functions define effect operations (spec §9.1.2),
#: each with its effect and the prefix its functions' names add to the
#: operation's: ``io_read_file`` in ``io.vera`` is the definition of
#: ``IO.read_file``, and ``random_int`` in ``random.vera`` that of
#: ``Random.random_int``, whose own name already says its effect.
_OPERATION_FILES: Mapping[str, tuple[str, str]] = MappingProxyType({
    "io": ("IO", "io_"),
    "random": ("Random", ""),
})


def _defines_operation(fn: FnHead) -> bool:
    """Whether the library function *fn* is the definition of an effect
    operation (:func:`library_operations`) rather than a built-in."""
    _effect, prefix = _OPERATION_FILES.get(fn.file, ("", None))
    return prefix is not None and fn.name.startswith(prefix)


@functools.lru_cache(maxsize=1)
def library_operations() -> Mapping[tuple[str, str], str]:
    """The effect operations the library defines, each by the link name of
    the function that defines it: ``("IO", "read_file")`` is
    ``io_read_file`` (spec §9.1.2).

    The function's declaration is the one place the operation's signature
    is written (:func:`library_operation_signatures`, which the checker's
    record of the effect reads); a qualified call of the operation is a call of
    the function, which the typed program reaches
    (:func:`vera.typed.derive`) and code generation calls; and the function
    is not a built-in a program calls by name (:func:`library_builtins`
    leaves it out).  A host implements no such operation: it performs the
    byte operation the function's body calls.  Cached: the files are the
    package's.
    """
    operations: dict[tuple[str, str], str] = {}
    for fn in _library_fns():
        if _defines_operation(fn):
            effect, prefix = _OPERATION_FILES[fn.file]
            operations[effect, fn.name.removeprefix(prefix)] = fn.name
    return MappingProxyType(operations)


def library_operation_signatures(effect: str) -> Mapping[str, Signature]:
    """The signature of each operation of *effect* the library defines, by
    operation name, resolved from its defining function's declaration as a
    built-in record's is (:func:`_library_signatures`)."""
    signatures = _library_signatures()
    return {op: signatures[fn] for (eff, op), fn in library_operations().items()
            if eff == effect}


@functools.lru_cache(maxsize=1)
def _library_type_names() -> AliasEnv:
    """What a type name means in the library's own files: its aliases, its
    data types and the built-in data types."""
    from vera.naming import AliasEnv, alias_env_of_decls

    decls = list(_library_heads())
    aliases = alias_env_of_decls(
        d for d in decls if isinstance(d, ast.TypeAliasDecl))
    return AliasEnv(
        aliases=aliases.aliases, alias_params=aliases.alias_params,
        data_types={**{name: -1 for name in BUILTIN_ADT_NAMES},
                    **{d.name: index for index, d in enumerate(decls)
                       if isinstance(d, ast.DataDecl)}})


def library_adt_info(name: str) -> AdtInfo:
    """The checker's record of the library's data type *name*, which takes
    no type parameters, read off its declaration: the one place its
    constructors and their fields are written."""
    from vera.environment import AdtInfo, ConstructorInfo
    from vera.naming import resolve_type_expr

    env = _library_type_names()
    return AdtInfo(name=name, type_params=(), constructors={
        ctor.name: ConstructorInfo(
            ctor.name, name, (),
            tuple(resolve_type_expr(f, env) for f in ctor.fields or ()) or None)
        for ctor in prelude_data_decls()[name].constructors})


def is_opaque(constructors: Iterable[str]) -> bool:
    """Whether a data type with these *constructors* is one a program holds
    and cannot take apart: they are in the library's reserved namespace
    (:func:`in_library_namespace`), so no program names one.  What its
    representation is, nothing a program observes may say, so an ability
    never derives from its fields (:mod:`vera.abilities`)."""
    return any(map(in_library_namespace, constructors))


@functools.lru_cache(maxsize=1)
def _library_signatures() -> Mapping[str, Signature]:
    """The registry's signature of every function the library declares, by
    name, in file order.

    The declaration is the one place a library function's name, signature
    and contract are written.  Its parameter and result types, its type
    variables, their constraints and its effect row are resolved here by
    the resolver every reader of a type expression shares
    (:func:`vera.naming.resolve_type_expr`), against the library's own type
    aliases and data types, so the registry's signature is the one the
    checker gives the declaration when it checks the library's bodies.
    Cached: the files are the package's.
    """
    from vera.builtins import Signature
    from vera.naming import resolve_type_expr, with_type_params
    from vera.types import (
        FunctionType,
        Type,
        TypeVar,
        contains_unknown,
        substitute,
    )

    env = _library_type_names()
    out: dict[str, Signature] = {}
    for fn in _library_fns():
        forall = fn.forall_vars or ()
        rename: dict[str, Type] = {v: TypeVar(_registry_var(v)) for v in forall}
        signature = substitute(resolve_type_expr(
            ast.FnType(params=fn.params, return_type=fn.return_type,
                       effect=fn.effect),
            with_type_params(env, forall)), rename)
        if (not isinstance(signature, FunctionType)
                or contains_unknown(signature)):
            raise ValueError(  # pragma: no cover — the library's own typo
                f"library function {fn.name!r} has a type the registry"
                " cannot state")
        out[fn.name] = Signature(
            signature.params, signature.return_type,
            tuple(map(_registry_var, forall)) or None,
            signature.effect,
            tuple((c.ability_name, _registry_var(c.type_var))
                  for c in fn.forall_constraints or ()))
    return MappingProxyType(out)


def library_declaration(name: str) -> tuple[FnHead, AliasEnv]:
    """The head of the library function *name*, and the type names
    its text is read in: what a reader of its contract needs
    (:func:`vera.builtin_domains.call_contract`)."""
    return (next(fn for fn in _library_fns() if fn.name == name),
            _library_type_names())


def _is_builtin(fn: FnHead) -> bool:
    """Whether the library function *fn* is a built-in a program calls by
    name (spec §9.1.2).  Two kinds of top-level library function are not:
    the definition of an effect operation (:func:`_defines_operation`),
    called through its operation, and a function in the library's reserved
    namespace (:func:`in_library_namespace`), which the library's built-ins
    share among themselves and a program cannot name.  This is the one
    place both questions are asked."""
    return not _defines_operation(fn) and not in_library_namespace(fn.name)


@functools.lru_cache(maxsize=1)
def library_builtins() -> tuple[BuiltinSpec, ...]:
    """The built-in registry's record of every function the library
    declares that is a built-in (:func:`_is_builtin`: it neither defines an
    effect operation, :func:`library_operations`, nor is in the library's
    reserved namespace), built from its declaration
    (:func:`_library_signatures`), in file order: the records
    :data:`vera.builtins.BUILTINS` holds with a ``Prelude`` lowering.

    The contract is not copied: the verifier and code generation read it
    from the declaration.  What a declaration cannot state, the version
    that first registered the function, is
    :data:`vera.builtins.LIBRARY_SINCE`, and its keys must be exactly the
    library's built-ins.  Cached: the files are the package's.
    """
    from vera.builtins import LIBRARY_SINCE, BuiltinSpec, Prelude

    fns = [fn for fn in _library_fns() if _is_builtin(fn)]
    names = {fn.name for fn in fns}
    if names != set(LIBRARY_SINCE):
        raise ValueError(
            "vera.builtins.LIBRARY_SINCE must name exactly the library's"
            f" built-ins: missing {sorted(names - set(LIBRARY_SINCE))},"
            f" not a built-in {sorted(set(LIBRARY_SINCE) - names)}")
    signatures = _library_signatures()
    return tuple(
        BuiltinSpec(fn.name, signatures[fn.name], since=LIBRARY_SINCE[fn.name],
                    lowering=Prelude(fn.file))
        for fn in fns)


@functools.lru_cache(maxsize=1)
def prelude_data_decls() -> Mapping[str, ast.DataDecl]:
    """The prelude's own ``data`` declarations, by name (#1277).

    Derived by reading the library's files with the grammar's own parser,
    so a new prelude ADT joins by being written — no second list to keep in
    step, and no regex approximating the grammar.  Cached: the files are the package's.

    Read through :func:`prelude_adt_names`, the one set of the prelude's
    type names that codegen's ADT-membership floor and the reserved type
    names (:func:`reserved_type_names`, #1469) both read.

    READ-ONLY, because the cache hands every caller the same object: a
    plain dict would let one consumer's mutation reach every later compile
    in the process.  The proxy makes the shared identity safe rather than
    merely undocumented.
    """
    return MappingProxyType({
        head.name: head for head in _library_heads()
        if isinstance(head, ast.DataDecl)
    })


@functools.lru_cache(maxsize=1)
def prelude_adt_names() -> frozenset[str]:
    """Every ADT name the prelude can provide (#1277).

    The checker registers every one a program can write in every
    ``TypeEnv`` unconditionally (:mod:`vera.environment`), so they are data
    types in every namespace whatever a program declares — and codegen's
    per-namespace ADT membership (#1253) has to say the same, or the two
    sides disagree about what a NAME MEANS.  Its Pass-0.5 built-in
    snapshot covers only ``_register_builtin_adts``, which is taken
    before Pass 1.2 injects ``Json``, ``HtmlNode``, ``Decimal``,
    ``Request`` and ``Response``; this set is the floor that completes it.

    Unconditional, deliberately: whether a given program DEMANDS a block
    is `inject_prelude`'s question, and membership must not condition on
    it where the checker does not.  No declaration can take one of these
    names, so a name here never describes a user's layout: E158 refuses a
    name a program can write (:func:`reserved_type_names`, #1469), and E154
    refuses a name in the library's reserved namespace
    (:func:`in_library_namespace`).  A data type the library declares for
    its own use has such a name.  The checker registers it only in a
    program that takes its file, and no program can mention it.  Cached
    like :func:`prelude_data_decls`
    beneath it, and for the same reason: the files are the package's, so
    the answer is constant; ``_adt_members_in_scope`` reads it once per namespace.
    """
    return frozenset(prelude_data_decls())


def inject_prelude(
    program: ast.Program,
    modules: Mapping[tuple[str, ...], ast.Program] = MappingProxyType({}),
) -> str:
    """Prepend :func:`prelude_declarations` to *program*'s declarations.

    Mutates ``program.declarations``.  Returns the concatenated prelude
    source buffer the injected declarations' spans index into (#851).
    """
    new_decls, full_source = prelude_declarations(program, modules)
    if not new_decls:  # pragma: no cover
        return full_source
    # Program is a frozen dataclass, so we use object.__setattr__.
    object.__setattr__(
        program,
        "declarations",
        tuple(new_decls) + program.declarations,
    )
    return full_source


def prelude_declarations(
    program: ast.Program,
    modules: Mapping[tuple[str, ...], ast.Program] = MappingProxyType({}),
    imports: Mapping[tuple[str, ...], ImportTable] | None = None,
) -> tuple[tuple[ast.TopLevelDecl, ...], str]:
    """The prelude declarations *program* is compiled with, and the source
    buffer their spans index into; *program* is not changed.

    The buffer lets diagnostics about prelude code quote the actual
    prelude line under the synthetic :data:`PRELUDE_FILE` origin instead
    of misattributing the span's line number to the user's file (#851).
    The resolver pass (:mod:`vera.binding`) binds these declarations'
    calls, so the consumer that compiles them must compile these objects.

    The prelude provides, whatever the program declares (every name it
    takes is reserved, #1469):

    - ``data Option<T>``, ``data Result<T, E>``, ``data Ordering``,
      ``data UrlParts``.
    - Option combinators (``option_unwrap_or``, ``option_map``,
      ``option_and_then``) and Result combinators (``result_unwrap_or``,
      ``result_map``).
    - The closure-parameter type aliases the injected combinators
      resolve through (``VeraOptionMapFn``, ``VeraArrayMapFn``, …).
      Their names are in the prelude's reserved ``Vera`` namespace
      (#869/#1184/#1221), which E154 keeps user programs out of, so no
      user-written type expression resolves through them.  User code
      that wants a short name for a function type declares its own
      alias.
    - No array built-in: ``array_map``, ``array_filter`` and
      ``array_fold`` are built-ins emitted as iterative WASM by codegen
      (#480); ``array.vera`` holds their closure-parameter aliases
      and ``vera_frame``, the library's own.

    *modules* maps the path of each module *program* imports, directly or
    not, to its program as the checker saw it.  The demand-injected blocks
    (``Json``, ``HtmlNode`` and the HttpServer types) are asked of them
    too, because their bodies are compiled into the same WASM module as
    *program*'s: a module that uses ``Json`` in a program whose entry never
    names it compiled against no ``Json`` at all (PR #1508 review).  A
    module's mention demands a block only where it means the prelude's
    declaration there, which an imported type's constructor of the name
    does not (:func:`_modules_demand`).  Code generation and the verifier's
    monomorphization discovery pass the same programs, so the two sides
    inject the same prelude.  *imports* is the binder's import tables over
    the same programs (:func:`vera.binding.import_tables`), which it is
    asked for where the caller has none.
    """
    if imports is None:
        from vera.binding import import_tables

        imports = import_tables(program, modules)
    # Every name a prelude declaration takes is reserved (#1469: E151 for a
    # function, E158 for a type), so no declaration a program makes stands
    # in for one, and none is skipped: the prelude is a module whose names
    # are its own.
    #
    # A file outside EVERY_PROGRAM is taken when the program or a module it
    # imports names a function or a data type the file declares.  The blocks
    # here ask by names of their own: a constructor's, or an effect's (#305).
    # A module's HttpServer demand is per type (PR #1508 review).
    entry_http = _source_mentions_http_server(program)
    demanded = {
        "json": (_source_mentions_json(program)
                 or _modules_demand(modules, imports, _JSON_NAMES)),
        "html": (_source_mentions_html(program)
                 or _modules_demand(modules, imports, _HTML_NAMES)),
        "markdown": (_mentions(program, _MD_NAMES)
                     or _modules_demand(modules, imports, _MD_NAMES)),
        **{
            http_type.lower(): entry_http or _modules_demand(
                modules, imports, _HTTP_SERVER_TYPE_NAMES[http_type])
            for http_type in _HTTP_SERVER_TYPE_NAMES
        },
    }
    # What a handler's host asks names both types, and no program can name
    # what the file declares (E154), so its demand is theirs.
    demanded["serve"] = demanded["request"] and demanded["response"]

    def takes(name: str) -> bool:
        if name in EVERY_PROGRAM:
            return True
        if name in demanded:
            return demanded[name]
        return (_mentions(program, _file_names(name))
                or _modules_demand(modules, imports, _file_names(name)))

    return tuple(
        ast.TopLevelDecl(visibility="private", decl=tld.decl, span=None,
                         node_id=tld.node_id)
        for name in LIBRARY_FILES if takes(name)
        for tld in _library_file(name).declarations
    ), _library_text()
