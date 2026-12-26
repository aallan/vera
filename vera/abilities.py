"""Which types an ability holds for, and which types a collection is keyed by.

The two facts are stated here once (#1732).  :data:`ABILITIES` says which
types each built-in ability holds for (spec §9.8.1), and :func:`satisfies`
answers it for a type; :data:`KEY_TYPES` says which types a `Map` key and a
`Set` element may be (spec §9.4.2, §9.4.3), and :func:`key_refused` answers
that.  Their readers are the checker, where an operator, an ability operation
or a type is written; :func:`vera.typed.judge`, where a type is inferred or a
generic's instance chooses it; and ``scripts/render_lists.py``, which writes
both lists into the specification and SKILL.md.  Code generation reads
neither: a program that reaches it satisfies both.
"""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass
from typing import TYPE_CHECKING

from vera.prelude import is_opaque
from vera.types import (
    AdtType,
    FunctionType,
    PrimitiveType,
    Type,
    TypeVar,
    UnknownType,
    UnresolvedAdtType,
    base_type,
    substitute,
)

if TYPE_CHECKING:
    from vera.environment import TypeEnv


@dataclass(frozen=True)
class Ability:
    """The types one ability holds for.

    *named* are the types it holds for by name.  *by_component* are the
    built-in types it holds for where it holds for each type argument, and
    *derives* says that it holds for a data type where it holds for the type
    of each field of each constructor.  It holds for no other type: a
    function type never, and a built-in type that is in neither list
    never."""

    named: tuple[str, ...]
    by_component: tuple[str, ...] = ()
    derives: bool = False


#: The library's data types that `show` writes by a function of the
#: library's, by name, and that function.  Each is opaque to a program
#: (:func:`vera.prelude.is_opaque`), so its constructors are never shown.
#: `show` holds for one because it is here, code generation renders one by
#: calling the function (:mod:`vera.wasm.calls_handlers`), and a program that
#: calls `show` reaches the function (:mod:`vera.typed`).
SHOWN_BY: dict[str, str] = {"Decimal": "decimal_to_string"}

_PRIMITIVES = ("Int", "Nat", "Bool", "Float64", "String", "Byte", "Unit")

#: The built-in abilities, each with the types it holds for (spec §9.8.1).
ABILITIES: dict[str, Ability] = {
    "Eq": Ability(_PRIMITIVES, derives=True),
    "Ord": Ability(("Int", "Nat", "Float64", "String", "Byte")),
    "Hash": Ability(_PRIMITIVES, ("Array", "Tuple"), derives=True),
    "Show": Ability((*_PRIMITIVES, *SHOWN_BY), ("Array", "Tuple"),
                    derives=True),
}

#: The types a `Map` key and a `Set` element may be (spec §9.4.2, §9.4.3):
#: the ones a collection compares and hashes by value.
KEY_TYPES: tuple[str, ...] = ("Int", "Nat", "Bool", "Float64", "String", "Byte")


def _listed(names: tuple[str, ...], last: str) -> str:
    return f"{', '.join(names[:-1])} {last} {names[-1]}"


def ability_types_text(ability: str) -> str:
    """The types *ability* holds for, as a message names them."""
    rule = ABILITIES[ability]
    if not rule.derives:
        return _listed(rule.named, "and")
    built = _listed((*(f"{name}s" for name in rule.by_component),
                     "data types"), "and") if rule.by_component else "data types"
    return (f"{', '.join(rule.named)}, and {built} whose parts all support "
            f"{ability}")


def key_types_text() -> str:
    """The types a collection is keyed by, as a message names them."""
    return _listed(KEY_TYPES, "or")


def satisfies(ability: str, ty: Type, env: TypeEnv) -> bool:
    """Whether *ability* holds for *ty*, whose data types *env* declares.

    A refinement answers as its base does.  An unknown type, a name nothing
    declares (E136) and a type variable answer True: the first two have
    their error already, and a variable is judged at each instance of its
    generic (:func:`vera.typed.judge`, #1679)."""
    return _holds(ABILITIES[ability], ty, env, set())


#: The types whose `show` text identifies the value, and the containers and
#: data types of them.  `String` is not one: `show` writes its content
#: unquoted, so `Pair("a, b", "c")` and `Pair("a", "b, c")` have one text.
#: Nor are `Decimal` and `Float64`, where equal values have two texts (`1`
#: and `1.00`; `0.0` and `-0.0`).
_SHOW_IDENTIFIES = Ability(("Int", "Nat", "Bool", "Byte", "Unit"),
                           ("Array", "Tuple"), derives=True)


def show_identifies(ty: Type, env: TypeEnv) -> bool:
    """Whether two values of *ty* are equal exactly where their `show` texts
    are, so that the text can key a collection in the value's place."""
    return _holds(_SHOW_IDENTIFIES, ty, env, set())


def _holds(rule: Ability, ty: Type, env: TypeEnv, seen: set[AdtType]) -> bool:
    """Whether *rule* holds for *ty*; *seen* are the data types walked."""
    ty = base_type(ty)
    if isinstance(ty, (UnknownType, UnresolvedAdtType, TypeVar)):
        return True
    if isinstance(ty, PrimitiveType):
        return ty.name in rule.named
    if not isinstance(ty, AdtType):
        return False  # a function type: no ability holds for one
    info = env.data_types.get(ty.name)
    if ty.name in rule.by_component:
        return all(_holds(rule, a, env, seen) for a in ty.type_args)
    if info is None or is_opaque(info.constructors):
        # A built-in type with no declaration (`Map`, `Set`, or a container
        # the ability does not reach through), or one a program cannot take
        # apart (`Decimal`): the ability holds where it is named.
        return ty.name in rule.named
    if not rule.derives:
        return False
    # #1429: a declaration whose recursion grows its own type argument has
    # no finite set of instances to walk.  It is E129, so one already refused
    # answers True, and draws no second error; asked of every member the walk
    # reaches, since regularity is each declaration's own.
    if ty.name in env.refused_non_regular:
        return True
    if not env.regularity_index().is_regular(ty.name):
        return False
    # Every part must hold, so a type met before adds nothing: it is a
    # recursive occurrence, or it held.
    if ty in seen:
        return True
    seen.add(ty)
    return all(_holds(rule, field, env, seen)
               for field in _field_types(ty, env))


def _field_types(ty: AdtType, env: TypeEnv) -> Iterator[Type]:
    """The type of each field of each constructor of the data type *ty*, at
    its type arguments."""
    info = env.data_types[ty.name]
    mapping = dict(zip(info.type_params or (), ty.type_args))
    for ctor in info.constructors.values():
        for field in ctor.field_types or ():
            yield substitute(field, mapping)


def key_refused(ty: Type) -> bool:
    """Whether *ty* is a type no `Map` key and no `Set` element may be.

    A refinement answers as the type it refines.  A type variable and an
    unknown are not refused: a variable is judged where an instance fixes
    it, and an unknown has its error already."""
    ty = base_type(ty)
    if isinstance(ty, (UnknownType, UnresolvedAdtType, TypeVar)):
        return False
    return not (isinstance(ty, PrimitiveType) and ty.name in KEY_TYPES)


@dataclass(frozen=True)
class Keyed:
    """A `Map` or `Set` type a type holds, and the type it is keyed by."""

    container: AdtType
    key: Type

    @property
    def role(self) -> str:
        return "key" if self.container.name == "Map" else "element"


def keyed_types(ty: Type, env: TypeEnv | None = None,
                _seen: set[AdtType] | None = None) -> Iterator[Keyed]:
    """Every `Map` and `Set` type *ty* holds, outermost first: itself, in a
    type argument, in a function type's parameters and result, and, given
    *env*, in the fields of a data type at its type arguments."""
    ty = base_type(ty)
    seen = set() if _seen is None else _seen
    if isinstance(ty, FunctionType):
        for part in (*ty.params, ty.return_type):
            yield from keyed_types(part, env, seen)
        return
    if not isinstance(ty, AdtType) or not ty.type_args or ty in seen:
        # A data type with no type arguments chooses nothing: each type its
        # fields hold is judged where the declaration writes it.
        return
    seen.add(ty)
    if ty.name in ("Map", "Set"):
        yield Keyed(ty, ty.type_args[0])
    for arg in ty.type_args:
        yield from keyed_types(arg, env, seen)
    if (env is not None and ty.name in env.data_types
            and env.regularity_index().is_regular(ty.name)):
        for field in _field_types(ty, env):
            yield from keyed_types(field, env, seen)
