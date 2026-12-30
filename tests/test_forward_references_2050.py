"""A name used above its declaration denotes that declaration, in whichever
file declares it (#1489, #1552, #2050).

The class is every forward reference the check meets: a name written above
the declaration it denotes, read while the file's declarations are still
being registered.  The binder says what the file declares
(`vera.binding.Binding.declared`), for the entry file, for an imported module
as it is registered, and for the prelude.

The matrix crosses the kind of name with where the declaration is (below the
use, above it, or nowhere) and with the file that holds both.  Two further
families hold the names on which a list of the file's declarations and the
binder could disagree: a built-in type's name, whose declaration is refused
(E158, §8.4.1), and a `type` and a `data` of one name, where the first
declaration is the one the name denotes (E184, §8.5.5).  Each cell states the
program's whole list of diagnostics.
"""

from __future__ import annotations

from pathlib import Path

import pytest

from tests import pipeline
from vera.checker.core import TypeChecker
from vera.errors import Diagnostic
from vera.prelude import PRELUDE_FILE

pytestmark = pytest.mark.matrix(decides=[
    "vera/binding.py",
    "vera/checker/calls.py",
    "vera/checker/core.py",
    "vera/checker/modules.py",
    "vera/checker/registration.py",
    "vera/checker/resolution.py",
])

_C = "requires(true) ensures(true) effects(pure)"


def _takes(ty: str) -> str:
    return f"private fn f(@{ty} -> @Int) {_C} {{ 1 }}"


def _body(expr: str) -> str:
    return f"private fn f(@Unit -> @Int) {_C} {{ {expr} }}"


#: Each use, on one line, and the declaration of the name it uses.
KINDS: dict[str, tuple[str, str]] = {
    "alias": (_takes("Ali"), "type Ali = Int;"),
    "generic alias": (_takes("Ali<Int>"), "type Ali<T> = Array<T>;"),
    "generic alias, short": (_takes("Ali"), "type Ali<T> = Array<T>;"),
    "data": (_takes("Dat"), "private data Dat { Dc(Int) }"),
    "generic data": (_takes("Dat<Int>"), "private data Dat<T> { Dc(T) }"),
    "generic data, short": (_takes("Dat"), "private data Dat<T> { Dc(T) }"),
    "generic data, long": (
        _takes("Dat<Int, Int>"), "private data Dat<T> { Dc(T) }"),
    "data in a constructor field": (
        "private data Own { Oc(Dat<Int>) }", "private data Dat<T> { Dc(T) }"),
    "data in an alias": (
        "type Own = Array<Dat<Int>>;", "private data Dat<T> { Dc(T) }"),
    "data in an operation": (
        "effect Own { op go_op(Dat<Int> -> Unit); }",
        "private data Dat<T> { Dc(T) }"),
    "constructor": (
        _body("match Dc(1) { Dc(@Int) -> @Int.0 }"),
        "private data Dat { Dc(Int) }"),
    "effect in a row": (
        "private fn f(@Unit -> @Int) requires(true) ensures(true) "
        "effects(<Eff>) { 1 }",
        "effect Eff { op ping({ @Int | @Int.0 > 0 } -> Unit); }"),
    "effect in a function type": (
        "type Own = fn(Unit -> Unit) effects(<Eff>);",
        "effect Eff { op ping({ @Int | @Int.0 > 0 } -> Unit); }"),
    "operation": (
        _body("Eff.ping(1); 1"),
        "effect Eff { op ping({ @Int | @Int.0 > 0 } -> Unit); }"),
    # The alias is kept in the signature an E340 says to write.
    "operation, aliased parameter": (
        _body("Eff.ping(1); 1"),
        "effect Eff { op ping(Pos -> Unit); } type Pos = Int;"),
    "bare operation": (
        _body("ping(1); 1"),
        "effect Eff { op ping({ @Int | @Int.0 > 0 } -> Unit); }"),
    "ability in a constraint": (
        "private forall<T where Abi<T>> fn f(@T -> @Int) requires(true) "
        "ensures(true) effects(pure) { 1 }",
        "ability Abi<T> { op weigh({ @Int | @Int.0 > 0 }, T -> Int); }"),
    "ability's operation": (
        _body("weigh(1, 2)"),
        "ability Abi<T> { op weigh({ @Int | @Int.0 > 0 }, T -> Int); }"),
}

#: A use beside a declaration that takes a built-in's name (E158, E152), and
#: beside two aliases on a cycle (E132).
RESERVED: dict[str, tuple[str, str]] = {
    f"{noun} {use}": (_takes(use), decl)
    for noun, use, decl in [
        ("data", "Map<Int>", "private data Map<T> { Dc(T) }"),
        ("data", "Map<Int, Int>", "private data Map<K, V> { Dc(K, V) }"),
        ("data", "Option<Int, Int>", "private data Option<A, B> { Dc(A, B) }"),
        ("data", "Option", "private data Option { Dc }"),
        ("data", "Json<Int>", "private data Json<T> { Dc(T) }"),
        ("data", "Future", "private data Future { Dc }"),
        ("data", "Future<Int>", "private data Future { Dc }"),
        ("data", "Tuple", "private data Tuple { Dc }"),
        # The built-in's own arity, which the declaration does not take: read
        # by the declaration, each use drew an E135.
        ("nullary data", "Map<Int, Int>", "private data Map { Dc }"),
        ("nullary data", "Set<Int>", "private data Set { Dc }"),
        ("nullary data", "Array<Int>", "private data Array { Dc }"),
        ("nullary data", "Tuple<Int, Int>", "private data Tuple { Dc }"),
        ("data", "MdBlock<Int>", "private data MdBlock<T> { Dc(T) }"),
        ("data", "Int", "private data Int { Dc }"),
        ("data", "Int<Bool>", "private data Int<T> { Dc(T) }"),
        ("type", "Map", "type Map = Int;"),
        ("type", "Json<Int>", "type Json<T> = Array<T>;"),
        ("type", "Int<Bool>", "type Int<T> = Array<T>;"),
    ]
} | {
    # Names no declaration denotes: aliases on a cycle.
    "two types on a cycle": (
        _takes("Two"), "type Two = One; type One = Two;"),
    "two generics on a cycle": (
        _takes("Two<Int>"), "type Two<T> = One<T>; type One<T> = Two<T>;"),
    "effect IO": (
        "private fn f(@Unit -> @Int) requires(true) ensures(true) "
        "effects(<IO>) { 1 }", "effect IO { op print(Int -> Unit); }"),
    "effect State, short": (
        "private fn f(@Unit -> @Int) requires(true) ensures(true) "
        "effects(<State>) { 1 }", "effect State { op get(Unit -> Int); }"),
}

#: A use beside two declarations of its name, the first and the surplus one:
#: the use denotes the first (E184, §8.5.5).
TWICE: dict[str, tuple[str, str, str]] = {
    "type then data": (
        _takes("Two"), "type Two = Int;", "private data Two { Dc }"),
    "data then type": (
        _takes("Two"), "private data Two { Dc }", "type Two = Int;"),
    "type then generic data": (
        _takes("Two"), "type Two = Int;", "private data Two<T> { Dc(T) }"),
    "type then generic data, applied": (
        _takes("Two<Int>"), "type Two = Int;",
        "private data Two<T> { Dc(T) }"),
    "generic data then type": (
        _takes("Two<Int>"), "private data Two<T> { Dc(T) }",
        "type Two = Int;"),
    "generic data then type, short": (
        _takes("Two"), "private data Two<T> { Dc(T) }", "type Two = Int;"),
    # An alias on a cycle is not in scope in its own body, so the name is
    # read past the aliases there.
    "cyclic type then data": (
        _takes("Two"), "type Two = Array<Two>;", "private data Two { Dc }"),
    "cyclic type then generic data": (
        _takes("Two"), "type Two = Array<Two>;",
        "private data Two<T> { Dc(T) }"),
    "data then cyclic type": (
        _takes("Two"), "private data Two { Dc }", "type Two = Array<Two>;"),
    "two types on a cycle then data": (
        _takes("Two"), "type Two = One; type One = Two;",
        "private data Two<T> { Dc(T) }"),
    "data then data": (
        _takes("Two<Int>"), "private data Two<T> { Dc(T) }",
        "private data Two { Dd }"),
    "data then short data": (
        _takes("Two"), "private data Two { Dd }",
        "private data Two<T> { Dc(T) }"),
    "effect then effect": (
        "private fn f(@Unit -> @Int) requires(true) ensures(true) "
        "effects(<Two>) { 1 }",
        "effect Two { op one(Int -> Unit); }",
        "effect Two { op two(Bool -> Unit); }"),
    # The same, on a built-in type's name.
    "data then type, Json": (
        _takes("Json<Int, Int>"), "private data Json<T> { Dc(T) }",
        "type Json<A, B> = Array<A>;"),
    "data then type, Map": (
        _takes("Map<Int>"), "private data Map<T> { Dc(T) }",
        "type Map<A, B> = Array<A>;"),
    "data then type, Int": (
        _takes("Int<Bool>"), "private data Int<T> { Dc(T) }",
        "type Int = Bool;"),
    "type then data, Json": (
        _takes("Json<Int, Int>"), "type Json = Int;",
        "private data Json<A, B> { Dc(A, B) }"),
    "type then data, Map": (
        _takes("Map<Int>"), "type Map = Int;", "private data Map<T> { Dc(T) }"),
    "data then type, Future": (
        _takes("Future<Int>"), "private data Future { Dc }",
        "type Future = Bool;"),
    "type then data, Future": (
        _takes("Future<Int>"), "type Future = Bool;",
        "private data Future { Dc }"),
    # A name in the library's namespace: the mention is E154 on its own.
    "cyclic type then data, VeraFoo": (
        _body("1"), "type VeraFoo = Array<VeraFoo>;",
        "private data VeraFoo { Dc }"),
    "type then data, Int": (
        _takes("Int<Bool>"), "type Int = Bool;",
        "private data Int<T> { Dc(T) }"),
}

FAMILIES = {
    "kind": KINDS, "reserved": RESERVED,
    "twice": {kind: (use, f"{first} {surplus}")
              for kind, (use, first, surplus) in TWICE.items()},
}

CELLS = [
    (family, kind, place, holder)
    for family, rows in FAMILIES.items() for kind in rows
    for place in (("below", "above", "never") if family == "kind"
                  else ("below", "above"))
    for holder in ("entry", "module", "prelude")
]

#: The texts, each a diagnostic's description and fix, by code and number.
TEXT: dict[str, str] = {
    "E122.1": (
        "Pure function 'f' performs effect operations: Eff. | Declare the"
        " appropriate effects, e.g. effects(<Eff>)."),
    "E130.1": (
        "Cannot resolve @Int.0: no Int bindings in scope. | Ensure enough"
        " Int bindings are in scope, or use a lower index. Available "
        "bindings: @Unit.0: Unit."),
    "E132.1": (
        "Cyclic type alias `Two`: Two -> One -> Two. | Replace one alias "
        "in the cycle with a concrete type, or with an `ADT` declared via"
        " `data` (which can be self-referential because the indirection "
        "is a heap pointer)."),
    "E132.2": (
        "Cyclic type alias `Two`: Two -> Two. | Replace one alias in the "
        "cycle with a concrete type, or with an `ADT` declared via `data`"
        " (which can be self-referential because the indirection is a "
        "heap pointer)."),
    "E132.3": (
        "Cyclic type alias `VeraFoo`: VeraFoo -> VeraFoo. | Replace one "
        "alias in the cycle with a concrete type, or with an `ADT` "
        "declared via `data` (which can be self-referential because the "
        "indirection is a heap pointer)."),
    "E133.1": (
        "Type alias `Ali` expects 1 type argument(s) but 0 supplied. | "
        "Supply the missing type argument(s) at every use site of `Ali`, "
        "e.g. `Ali<Int>`."),
    "E133.2": (
        "'Dat' takes 1 type argument, but none are written. | Write 'Dat'"
        " with 1 type argument, 'Dat<Int>' for example."),
    "E133.3": (
        "'Dat' takes 1 type argument, but 2 are written. | Write 'Dat' "
        "with 1 type argument, 'Dat<Int>' for example."),
    "E133.4": (
        "'Option' takes 1 type argument, but 2 are written. | Write "
        "'Option' with 1 type argument, 'Option<Int>' for example."),
    "E133.5": (
        "'Option' takes 1 type argument, but none are written. | Write "
        "'Option' with 1 type argument, 'Option<Int>' for example."),
    "E133.6": (
        "'Future' takes 1 type argument, but none are written. | Write "
        "'Future' with 1 type argument, 'Future<Int>' for example."),
    "E133.7": (
        "'Map' takes 2 type arguments, but none are written. | Write "
        "'Map' with 2 type arguments, 'Map<Int, Int>' for example."),
    "E133.8": (
        "'Int' takes no type arguments, but 1 is written. | Write 'Int' "
        "with no type arguments."),
    "E133.9": (
        "Type alias `Two` expects 0 type argument(s) but 1 supplied. | "
        "Remove the extra type argument(s) so that `Two` is given exactly"
        " 0."),
    "E133.10": (
        "'Two' takes 1 type argument, but none are written. | Write 'Two'"
        " with 1 type argument, 'Two<Int>' for example."),
    "E133.11": (
        "'Json' takes 1 type argument, but 2 are written. | Write 'Json' "
        "with 1 type argument, 'Json<Int>' for example."),
    "E133.12": (
        "Type alias `Json` expects 0 type argument(s) but 2 supplied. | "
        "Remove the extra type argument(s) so that `Json` is given "
        "exactly 0."),
    "E133.13": (
        "'Map' takes 2 type arguments, but 1 is written. | Write 'Map' "
        "with 2 type arguments, 'Map<Int, Int>' for example."),
    "E133.14": (
        "Type alias `Map` expects 0 type argument(s) but 1 supplied. | "
        "Remove the extra type argument(s) so that `Map` is given exactly"
        " 0."),
    "E133.15": (
        "Type alias `Future` expects 0 type argument(s) but 1 supplied. |"
        " Remove the extra type argument(s) so that `Future` is given "
        "exactly 0."),
    "E133.16": (
        "Type alias `Int` expects 0 type argument(s) but 1 supplied. | "
        "Remove the extra type argument(s) so that `Int` is given exactly"
        " 0."),
    "E135.1": (
        "'Json' is declared with no type parameters, so it cannot be "
        "applied to type arguments. | Write 'Json' with no type "
        "arguments."),
    "E135.2": (
        "'Future' is declared with no type parameters, so it cannot be "
        "applied to type arguments. | Write 'Future' with no type "
        "arguments."),
    "E135.3": (
        "'Map' is declared with no type parameters, so it cannot be "
        "applied to type arguments. | Write 'Map' with no type arguments."),
    "E135.4": (
        "'Set' is declared with no type parameters, so it cannot be "
        "applied to type arguments. | Write 'Set' with no type arguments."),
    "E135.5": (
        "'Array' is declared with no type parameters, so it cannot be "
        "applied to type arguments. | Write 'Array' with no type "
        "arguments."),
    "E135.6": (
        "'Tuple' is declared with no type parameters, so it cannot be "
        "applied to type arguments. | Write 'Tuple' with no type "
        "arguments."),
    "E135.7": (
        "'MdBlock' is declared with no type parameters, so it cannot be "
        "applied to type arguments. | Write 'MdBlock' with no type "
        "arguments."),
    "E136.1": (
        "Unknown type 'Ali': nothing in scope declares it. | Declare it "
        "in this file ('data Ali { ... }' or 'type Ali = ...;'), import "
        "it from the module that declares it with 'import <module>(Ali);'"
        " (replace <module> with that module's path), or correct the "
        "spelling."),
    "E136.2": (
        "Unknown type 'Dat': nothing in scope declares it. | Declare it "
        "in this file ('data Dat { ... }' or 'type Dat = ...;'), import "
        "it from the module that declares it with 'import <module>(Dat);'"
        " (replace <module> with that module's path), or correct the "
        "spelling."),
    "E152.1": (
        "Effect 'IO' redeclares a built-in effect. | Delete this 'effect "
        "IO' block — the built-in operations are available automatically "
        "once a function declares 'effects(<IO>)'. If you intend a "
        "genuinely different effect, give it a distinct name (e.g. "
        "'IOCustom')."),
    "E152.2": (
        "Effect 'State' redeclares a built-in effect. | Delete this "
        "'effect State' block — the built-in operations are available "
        "automatically once a function declares 'effects(<State>)'. If "
        "you intend a genuinely different effect, give it a distinct name"
        " (e.g. 'StateCustom')."),
    "E154.1": (
        "Alias name 'VeraFoo' is reserved for the prelude. | Rename the "
        "alias — any name not starting with 'Vera' plus an uppercase "
        "letter or digit works (for example 'Foo')."),
    "E154.2": (
        "Type 'VeraFoo' is reserved for the prelude. | Write out the type"
        " this name stands for — a function type is spelled `fn(A -> B) "
        "effects(pure)` — or declare your own alias for it under a name "
        "outside the reserved namespace: any name that does not start "
        "with 'Vera' followed by an uppercase letter or digit. Stripping "
        "the prefix is not a fix by itself; the reserved name is not a "
        "declaration this program can reach under any spelling."),
    "E158.1": (
        "'Map' is a reserved built-in type name, so it cannot be "
        "redeclared as a data type. | Rename the data type to a name no "
        "prelude or built-in type uses (for example 'MyMap'), and update "
        "every use of it. If you meant the built-in 'Map', use it "
        "directly instead of declaring it."),
    "E158.2": (
        "'Option' is a reserved prelude type name, so it cannot be "
        "declared as a data type. | Rename the data type to a name no "
        "prelude or built-in type uses (for example 'MyOption'), and "
        "update every use of it. If you meant the prelude 'Option', use "
        "it directly instead of declaring it."),
    "E158.3": (
        "'Json' is a reserved prelude type name, so it cannot be declared"
        " as a data type. | Rename the data type to a name no prelude or "
        "built-in type uses (for example 'MyJson'), and update every use "
        "of it. If you meant the prelude 'Json', use it directly instead "
        "of declaring it."),
    "E158.4": (
        "'Future' is a reserved built-in type name, so it cannot be "
        "redeclared as a data type. | Rename the data type to a name no "
        "prelude or built-in type uses (for example 'MyFuture'), and "
        "update every use of it. If you meant the built-in 'Future', use "
        "it directly instead of declaring it."),
    "E158.5": (
        "'Tuple' is a reserved built-in type name, so it cannot be "
        "redeclared as a data type. | Rename the data type to a name no "
        "prelude or built-in type uses (for example 'MyTuple'), and "
        "update every use of it. If you meant the built-in 'Tuple', use "
        "it directly instead of declaring it."),
    "E158.6": (
        "'Set' is a reserved built-in type name, so it cannot be "
        "redeclared as a data type. | Rename the data type to a name no "
        "prelude or built-in type uses (for example 'MySet'), and update "
        "every use of it. If you meant the built-in 'Set', use it "
        "directly instead of declaring it."),
    "E158.7": (
        "'Array' is a reserved built-in type name, so it cannot be "
        "redeclared as a data type. | Rename the data type to a name no "
        "prelude or built-in type uses (for example 'MyArray'), and "
        "update every use of it. If you meant the built-in 'Array', use "
        "it directly instead of declaring it."),
    "E158.8": (
        "'MdBlock' is a reserved built-in type name, so it cannot be "
        "declared as a data type. | Rename the data type to a name no "
        "prelude or built-in type uses (for example 'MyMdBlock'), and "
        "update every use of it. If you meant the built-in 'MdBlock', use"
        " it directly instead of declaring it."),
    "E158.9": (
        "'Int' is a reserved built-in type name, so it cannot be declared"
        " as a data type. | Rename the data type to a name no prelude or "
        "built-in type uses (for example 'MyInt'), and update every use "
        "of it. If you meant the built-in 'Int', use it directly instead "
        "of declaring it."),
    "E158.10": (
        "'Map' is a reserved built-in type name, so it cannot be declared"
        " as a type alias. | Rename the type alias to a name no prelude "
        "or built-in type uses (for example 'MyMap'), and update every "
        "use of it. If you meant the built-in 'Map', use it directly "
        "instead of declaring it."),
    "E158.11": (
        "'Json' is a reserved prelude type name, so it cannot be declared"
        " as a type alias. | Rename the type alias to a name no prelude "
        "or built-in type uses (for example 'MyJson'), and update every "
        "use of it. If you meant the prelude 'Json', use it directly "
        "instead of declaring it."),
    "E158.12": (
        "'Int' is a reserved built-in type name, so it cannot be declared"
        " as a type alias. | Rename the type alias to a name no prelude "
        "or built-in type uses (for example 'MyInt'), and update every "
        "use of it. If you meant the built-in 'Int', use it directly "
        "instead of declaring it."),
    "E158.13": (
        "'Future' is a reserved built-in type name, so it cannot be "
        "declared as a type alias. | Rename the type alias to a name no "
        "prelude or built-in type uses (for example 'MyFuture'), and "
        "update every use of it. If you meant the built-in 'Future', use "
        "it directly instead of declaring it."),
    "E180.1": (
        "Unknown ability 'Abi' in constraint. | Declare 'ability Abi<T> {"
        " ... }' or use a built-in ability like Eq."),
    "E184.1": (
        "Duplicate data type 'Two' in this file. | Rename this data type "
        "and update the uses that mean it, or delete it if the two are "
        "meant to be the same data type."),
    "E184.2": (
        "Duplicate type alias 'Two' in this file. | Rename this type "
        "alias and update the uses that mean it, or delete it if the two "
        "are meant to be the same type alias."),
    "E184.3": (
        "Duplicate effect 'Two' in this file. | Rename this effect and "
        "update the uses that mean it, or delete it if the two are meant "
        "to be the same effect."),
    "E184.4": (
        "Duplicate type alias 'Json' in this file. | Rename this type "
        "alias and update the uses that mean it, or delete it if the two "
        "are meant to be the same type alias."),
    "E184.5": (
        "Duplicate type alias 'Map' in this file. | Rename this type "
        "alias and update the uses that mean it, or delete it if the two "
        "are meant to be the same type alias."),
    "E184.6": (
        "Duplicate type alias 'Int' in this file. | Rename this type "
        "alias and update the uses that mean it, or delete it if the two "
        "are meant to be the same type alias."),
    "E184.7": (
        "Duplicate data type 'Json' in this file. | Rename this data type"
        " and update the uses that mean it, or delete it if the two are "
        "meant to be the same data type."),
    "E184.8": (
        "Duplicate data type 'Map' in this file. | Rename this data type "
        "and update the uses that mean it, or delete it if the two are "
        "meant to be the same data type."),
    "E184.9": (
        "Duplicate type alias 'Future' in this file. | Rename this type "
        "alias and update the uses that mean it, or delete it if the two "
        "are meant to be the same type alias."),
    "E184.10": (
        "Duplicate data type 'Future' in this file. | Rename this data "
        "type and update the uses that mean it, or delete it if the two "
        "are meant to be the same data type."),
    "E184.11": (
        "Duplicate data type 'VeraFoo' in this file. | Rename this data "
        "type and update the uses that mean it, or delete it if the two "
        "are meant to be the same data type."),
    "E184.12": (
        "Duplicate data type 'Int' in this file. | Rename this data type "
        "and update the uses that mean it, or delete it if the two are "
        "meant to be the same data type."),
    "E200.1": (
        "Unresolved function 'ping'. | Define 'fn ping(...)' in this "
        "file, or import it from the module that declares it with 'import"
        " <module>(ping);' (replace <module> with that module's path, "
        "e.g. 'vera.math'); check the spelling too."),
    "E200.2": (
        "Unresolved function 'weigh'. | Define 'fn weigh(...)' in this "
        "file, or import it from the module that declares it with 'import"
        " <module>(weigh);' (replace <module> with that module's path, "
        "e.g. 'vera.math'); check the spelling too."),
    "E210.1": (
        "Unknown constructor 'Dc'. | Declare 'Dc' as a constructor of a "
        "'data' type in this file, or import the data type that declares "
        "it with 'import <module>(<Type>);' — importing a data type is "
        "what makes its constructors available (check the spelling and "
        "capitalisation too)."),
    "E217.1": (
        "Effect operation 'ping' cannot be called bare here; it must be "
        "called qualified as 'Eff.ping(...)' or performed inside an "
        "enclosing 'handle[Eff]' block. | Write 'Eff.ping(...)' — a host "
        "effect routes by qualifier — or perform the op inside a "
        "'handle[Eff] { ... } in { ... }' block."),
    "E220.1": (
        "Unresolved qualified call 'Eff.ping'. | Add 'Eff' to the "
        "function's effects clause and declare 'op ping(...)' in that "
        "effect, or correct the qualifier or operation name.  A module "
        "function is called with '::' ('module::fn(...)'), not '.'."),
    "E320.1": (
        "Unknown constructor 'Dc' in pattern. | Declare 'Dc' as a "
        "constructor of a 'data' type in this file, or import the data "
        "type that declares it with 'import <module>(<Type>);' — "
        "importing a data type is what makes its constructors available "
        "(check the spelling and capitalisation too)."),
    "E338.1": (
        "Unknown effect 'Eff' in an effect row: nothing in scope declares"
        " it. | Declare 'effect Eff { op ...; }' in this module, add "
        "'Eff' to the enclosing 'forall' as an effect variable, or "
        "correct the spelling (the built-in effects are Async, DB, "
        "Diverge, Exn, Http, HttpServer, IO, Inference, Random, State)."),
    "E340.1": (
        "Code generation cannot lower an effect row naming 'Eff': it is a"
        " user-declared effect, and nothing implements its operations. | "
        "Drop 'Eff' from the row (a row with nothing left is "
        "effects(pure)), and call a function under its own name in place "
        "of each of its operations: private fn ping_of(...) with the "
        "operation's signature ({ @Int | @Int.0 > 0 } -> Unit), called in"
        " place of Eff.ping(...)."),
    "E340.2": (
        "Code generation cannot lower the operation 'Eff.ping': 'Eff' is "
        "a user-declared effect, and nothing implements its operations. |"
        " Call a function under its own name in place of the operation: "
        "private fn ping_of(...) with the operation's signature ({ @Int |"
        " @Int.0 > 0 } -> Unit), called as ping_of(...) in place of "
        "Eff.ping(...)."),
    "E340.3": (
        "Code generation cannot lower the operation 'Eff.ping': 'Eff' is "
        "a user-declared effect, and nothing implements its operations. |"
        " Call a function under its own name in place of the operation: "
        "private fn ping_of(...) with the operation's signature (Pos -> "
        "Unit), called as ping_of(...) in place of Eff.ping(...)."),
    "E340.4": (
        "Code generation cannot lower the constraint 'Abi<T>': 'Abi' is a"
        " user-declared ability, and only Eq, Ord, Hash and Show are "
        "lowered. | Constrain T with a built-in ability (Eq, Ord, Hash or"
        " Show), or drop the constraint and take each operation as a "
        "function value: type AbiOp<T> = fn({ @Int | @Int.0 > 0 }, T -> "
        "Int) effects(pure); then a parameter @AbiOp<T>, called as "
        "apply_fn(@AbiOp<T>.0, ...)."),
    "E340.5": (
        "Code generation cannot lower a call to 'weigh': 'weigh' is an "
        "operation of the user-declared ability 'Abi', which nothing "
        "implements. | Write the operation as a function under its own "
        "name and call that in place of 'weigh' — private fn "
        "weigh_of(...) with the operation's signature at this call — or, "
        "inside a generic, take it as a function value: type AbiOp<T> = "
        "fn({ @Int | @Int.0 > 0 }, T -> Int) effects(pure); then a "
        "parameter @AbiOp<T>, called as apply_fn(@AbiOp<T>.0, ...)."),
    "E340.6": (
        "Code generation cannot lower the effect row entry 'State' "
        "without a type argument: State<T> names the type of its cell. | "
        "Write the type argument: State<Int> in place of State in the "
        "row, with the type the function's operations read and write."),
    "E340.7": (
        "Code generation cannot lower an effect row naming 'Two': it is a"
        " user-declared effect, and nothing implements its operations. | "
        "Drop 'Two' from the row (a row with nothing left is "
        "effects(pure)), and call a function under its own name in place "
        "of each of its operations: private fn one_of(...) with the "
        "operation's signature (Int -> Unit), called in place of "
        "Two.one(...)."),
}

#: Each cell's diagnostics in order, as `line:key` into `TEXT`: a row's, or
#: one file's where that file says something else.
EXPECTED: dict[str, str] = {
    "kind-alias-below":
        "",
    "kind-alias-above":
        "",
    "kind-alias-never":
        "1:E136.1",
    "kind-generic alias-below":
        "",
    "kind-generic alias-above":
        "",
    "kind-generic alias-never":
        "1:E136.1",
    "kind-generic alias, short-below":
        "1:E133.1",
    "kind-generic alias, short-above":
        "2:E133.1",
    "kind-generic alias, short-never":
        "1:E136.1",
    "kind-data-below":
        "",
    "kind-data-above":
        "",
    "kind-data-never":
        "1:E136.2",
    "kind-generic data-below":
        "",
    "kind-generic data-above":
        "",
    "kind-generic data-never":
        "1:E136.2",
    "kind-generic data, short-below":
        "1:E133.2",
    "kind-generic data, short-above":
        "2:E133.2",
    "kind-generic data, short-never":
        "1:E136.2",
    "kind-generic data, long-below":
        "1:E133.3",
    "kind-generic data, long-above":
        "2:E133.3",
    "kind-generic data, long-never":
        "1:E136.2",
    "kind-data in a constructor field-below":
        "",
    "kind-data in a constructor field-above":
        "",
    "kind-data in a constructor field-never":
        "1:E136.2",
    "kind-data in an alias-below":
        "",
    "kind-data in an alias-above":
        "",
    "kind-data in an alias-never":
        "1:E136.2",
    "kind-data in an operation-below":
        "",
    "kind-data in an operation-above":
        "",
    "kind-data in an operation-never":
        "1:E136.2",
    "kind-constructor-below":
        "",
    "kind-constructor-above":
        "",
    "kind-constructor-never":
        "1:E210.1 1:E320.1 1:E130.1",
    "kind-effect in a row-below":
        "1:E340.1",
    "kind-effect in a row-above":
        "2:E340.1",
    "kind-effect in a row-never":
        "1:E338.1",
    "kind-effect in a function type-below":
        "1:E340.1",
    "kind-effect in a function type-above":
        "2:E340.1",
    "kind-effect in a function type-never":
        "1:E338.1",
    "kind-operation-below":
        "1:E340.2",
    "kind-operation-above":
        "2:E340.2",
    "kind-operation-never":
        "1:E220.1",
    "kind-operation, aliased parameter-below":
        "1:E340.3",
    "kind-operation, aliased parameter-above":
        "2:E340.3",
    "kind-operation, aliased parameter-never":
        "1:E220.1",
    "kind-bare operation-below":
        "1:E217.1 1:E122.1",
    "kind-bare operation-above":
        "2:E217.1 2:E122.1",
    "kind-bare operation-never":
        "1:E200.1",
    "kind-ability in a constraint-below":
        "1:E340.4",
    "kind-ability in a constraint-above":
        "2:E340.4",
    "kind-ability in a constraint-never":
        "1:E180.1",
    "kind-ability's operation-below":
        "1:E340.5",
    "kind-ability's operation-above":
        "2:E340.5",
    "kind-ability's operation-never":
        "1:E200.2",
    "reserved-data Map<Int>-below":
        "2:E158.1",
    "reserved-data Map<Int>-below-prelude":
        "",
    "reserved-data Map<Int>-above":
        "1:E158.1",
    "reserved-data Map<Int>-above-prelude":
        "",
    "reserved-data Map<Int, Int>-below":
        "2:E158.1",
    "reserved-data Map<Int, Int>-below-prelude":
        "",
    "reserved-data Map<Int, Int>-above":
        "1:E158.1",
    "reserved-data Map<Int, Int>-above-prelude":
        "",
    "reserved-data Option<Int, Int>-below":
        "1:E133.4 2:E158.2",
    "reserved-data Option<Int, Int>-below-module":
        "2:E158.2",
    "reserved-data Option<Int, Int>-below-prelude":
        "1:E133.4",
    "reserved-data Option<Int, Int>-above":
        "1:E158.2 2:E133.4",
    "reserved-data Option<Int, Int>-above-module":
        "1:E158.2",
    "reserved-data Option<Int, Int>-above-prelude":
        "",
    "reserved-data Option-below":
        "1:E133.5 2:E158.2",
    "reserved-data Option-below-module":
        "2:E158.2",
    "reserved-data Option-below-prelude":
        "1:E133.5",
    "reserved-data Option-above":
        "1:E158.2 2:E133.5",
    "reserved-data Option-above-module":
        "1:E158.2",
    "reserved-data Option-above-prelude":
        "",
    "reserved-data Json<Int>-below":
        "1:E135.1 2:E158.3",
    "reserved-data Json<Int>-below-module":
        "2:E158.3",
    "reserved-data Json<Int>-below-prelude":
        "1:E135.1",
    "reserved-data Json<Int>-above":
        "1:E158.3 2:E135.1",
    "reserved-data Json<Int>-above-module":
        "1:E158.3",
    "reserved-data Json<Int>-above-prelude":
        "",
    "reserved-data Future-below":
        "2:E158.4",
    "reserved-data Future-below-prelude":
        "1:E133.6",
    "reserved-data Future-above":
        "1:E158.4",
    "reserved-data Future-above-prelude":
        "",
    "reserved-data Future<Int>-below":
        "2:E158.4",
    "reserved-data Future<Int>-below-prelude":
        "1:E135.2",
    "reserved-data Future<Int>-above":
        "1:E158.4",
    "reserved-data Future<Int>-above-prelude":
        "2:E135.2",
    "reserved-data Tuple-below":
        "2:E158.5",
    "reserved-data Tuple-below-prelude":
        "",
    "reserved-data Tuple-above":
        "1:E158.5",
    "reserved-data Tuple-above-prelude":
        "",
    "reserved-nullary data Map<Int, Int>-below":
        "2:E158.1",
    "reserved-nullary data Map<Int, Int>-below-prelude":
        "1:E135.3",
    "reserved-nullary data Map<Int, Int>-above":
        "1:E158.1",
    "reserved-nullary data Map<Int, Int>-above-prelude":
        "2:E135.3",
    "reserved-nullary data Set<Int>-below":
        "2:E158.6",
    "reserved-nullary data Set<Int>-below-prelude":
        "1:E135.4",
    "reserved-nullary data Set<Int>-above":
        "1:E158.6",
    "reserved-nullary data Set<Int>-above-prelude":
        "2:E135.4",
    "reserved-nullary data Array<Int>-below":
        "2:E158.7",
    "reserved-nullary data Array<Int>-below-prelude":
        "1:E135.5",
    "reserved-nullary data Array<Int>-above":
        "1:E158.7",
    "reserved-nullary data Array<Int>-above-prelude":
        "2:E135.5",
    "reserved-nullary data Tuple<Int, Int>-below":
        "2:E158.5",
    "reserved-nullary data Tuple<Int, Int>-below-prelude":
        "1:E135.6",
    "reserved-nullary data Tuple<Int, Int>-above":
        "1:E158.5",
    "reserved-nullary data Tuple<Int, Int>-above-prelude":
        "2:E135.6",
    "reserved-data MdBlock<Int>-below":
        "1:E135.7 2:E158.8",
    "reserved-data MdBlock<Int>-below-module":
        "2:E158.8",
    "reserved-data MdBlock<Int>-below-prelude":
        "1:E135.7",
    "reserved-data MdBlock<Int>-above":
        "1:E158.8 2:E135.7",
    "reserved-data MdBlock<Int>-above-module":
        "1:E158.8",
    "reserved-data MdBlock<Int>-above-prelude":
        "",
    "reserved-data Int-below":
        "2:E158.9",
    "reserved-data Int-below-prelude":
        "",
    "reserved-data Int-above":
        "1:E158.9",
    "reserved-data Int-above-prelude":
        "",
    "reserved-data Int<Bool>-below":
        "2:E158.9",
    "reserved-data Int<Bool>-below-prelude":
        "",
    "reserved-data Int<Bool>-above":
        "1:E158.9",
    "reserved-data Int<Bool>-above-prelude":
        "",
    "reserved-type Map-below":
        "1:E133.7 2:E158.10",
    "reserved-type Map-below-prelude":
        "1:E133.7",
    "reserved-type Map-above":
        "1:E158.10 2:E133.7",
    "reserved-type Map-above-prelude":
        "",
    "reserved-type Json<Int>-below":
        "1:E135.1 2:E158.11",
    "reserved-type Json<Int>-below-prelude":
        "1:E135.1",
    "reserved-type Json<Int>-above":
        "1:E158.11 2:E135.1",
    "reserved-type Json<Int>-above-prelude":
        "",
    "reserved-type Int<Bool>-below":
        "1:E133.8 2:E158.12",
    "reserved-type Int<Bool>-below-prelude":
        "1:E133.8",
    "reserved-type Int<Bool>-above":
        "1:E158.12 2:E133.8",
    "reserved-type Int<Bool>-above-prelude":
        "",
    "reserved-two types on a cycle-below":
        "2:E132.1",
    "reserved-two types on a cycle-above":
        "1:E132.1",
    "reserved-two generics on a cycle-below":
        "2:E132.1",
    "reserved-two generics on a cycle-above":
        "1:E132.1",
    "reserved-effect IO-below":
        "2:E152.1",
    "reserved-effect IO-above":
        "1:E152.1",
    "reserved-effect State, short-below":
        "1:E340.6 2:E152.2",
    "reserved-effect State, short-below-module":
        "2:E152.2 1:E340.6",
    "reserved-effect State, short-above":
        "1:E152.2 2:E340.6",
    "twice-type then data-below":
        "2:E184.1",
    "twice-type then data-above":
        "1:E184.1",
    "twice-data then type-below":
        "2:E184.2",
    "twice-data then type-above":
        "1:E184.2",
    "twice-type then generic data-below":
        "2:E184.1",
    "twice-type then generic data-above":
        "1:E184.1",
    "twice-type then generic data, applied-below":
        "1:E133.9 2:E184.1",
    "twice-type then generic data, applied-above":
        "1:E184.1 2:E133.9",
    "twice-generic data then type-below":
        "2:E184.2",
    "twice-generic data then type-above":
        "1:E184.2",
    "twice-generic data then type, short-below":
        "1:E133.10 2:E184.2",
    "twice-generic data then type, short-above":
        "1:E184.2 2:E133.10",
    "twice-cyclic type then data-below":
        "2:E184.1 2:E132.2",
    "twice-cyclic type then data-above":
        "1:E184.1 1:E132.2",
    # The alias is the first declaration, so nothing takes a type argument
    # (§8.5.5): no E133 for the surplus `data`'s parameter.
    "twice-cyclic type then generic data-below":
        "2:E184.1 2:E132.2",
    "twice-cyclic type then generic data-above":
        "1:E184.1 1:E132.2",
    "twice-data then cyclic type-below":
        "2:E184.2",
    "twice-data then cyclic type-above":
        "1:E184.2",
    "twice-two types on a cycle then data-below":
        "2:E184.1 2:E132.1",
    "twice-two types on a cycle then data-above":
        "1:E184.1 1:E132.1",
    "twice-data then data-below":
        "2:E184.1",
    "twice-data then data-above":
        "1:E184.1",
    "twice-data then short data-below":
        "2:E184.1",
    "twice-data then short data-above":
        "1:E184.1",
    "twice-effect then effect-below":
        "1:E340.7 2:E184.3",
    "twice-effect then effect-above":
        "1:E184.3 2:E340.7",
    "twice-data then type, Json-below":
        "1:E135.1 2:E158.3 2:E184.4",
    "twice-data then type, Json-below-module":
        "1:E133.11 2:E158.3 2:E184.4",
    "twice-data then type, Json-below-prelude":
        "1:E135.1 2:E184.4 1:E133.11",
    "twice-data then type, Json-above":
        "1:E158.3 1:E184.4 2:E135.1",
    "twice-data then type, Json-above-module":
        "1:E158.3 1:E184.4 2:E133.11",
    "twice-data then type, Json-above-prelude":
        "1:E184.4 2:E133.11",
    "twice-data then type, Map-below":
        "2:E158.1 2:E184.5",
    "twice-data then type, Map-below-prelude":
        "2:E184.5",
    "twice-data then type, Map-above":
        "1:E158.1 1:E184.5",
    "twice-data then type, Map-above-prelude":
        "1:E184.5",
    "twice-data then type, Int-below":
        "2:E158.9 2:E184.6",
    "twice-data then type, Int-below-prelude":
        "2:E184.6",
    "twice-data then type, Int-above":
        "1:E158.9 1:E184.6",
    "twice-data then type, Int-above-prelude":
        "1:E184.6",
    "twice-type then data, Json-below":
        "1:E135.1 2:E158.11 2:E184.7",
    "twice-type then data, Json-below-prelude":
        "1:E135.1 2:E184.7 1:E133.12",
    "twice-type then data, Json-above":
        "1:E158.11 1:E184.7 2:E135.1",
    "twice-type then data, Json-above-prelude":
        "1:E184.7 2:E133.12",
    "twice-type then data, Map-below":
        "2:E158.10 2:E184.8",
    # No user program reaches this cell: only the compiler's own prelude is
    # checked as the prelude, and it declares no alias of a reserved name.  An
    # alias of one is not read above its declaration there, so the built-in's
    # E133 is said beside the alias's.
    "twice-type then data, Map-below-prelude":
        "1:E133.13 2:E184.8 1:E133.14",
    "twice-type then data, Map-above":
        "1:E158.10 1:E184.8",
    "twice-type then data, Map-above-prelude":
        "1:E184.8 2:E133.14",
    "twice-data then type, Future-below":
        "2:E158.4 2:E184.9",
    "twice-data then type, Future-below-prelude":
        "2:E184.9 1:E135.2",
    "twice-data then type, Future-above":
        "1:E158.4 1:E184.9",
    "twice-data then type, Future-above-prelude":
        "1:E184.9 2:E135.2",
    "twice-type then data, Future-below":
        "2:E158.13 2:E184.10",
    "twice-type then data, Future-below-prelude":
        "2:E184.10 1:E133.15",
    "twice-type then data, Future-above":
        "1:E158.13 1:E184.10",
    "twice-type then data, Future-above-prelude":
        "1:E184.10 2:E133.15",
    "twice-cyclic type then data, VeraFoo-below":
        "2:E154.1 2:E154.2 2:E184.11 2:E132.3",
    "twice-cyclic type then data, VeraFoo-below-prelude":
        "2:E154.2 2:E184.11 2:E132.3",
    "twice-cyclic type then data, VeraFoo-above":
        "1:E154.1 1:E154.2 1:E184.11 1:E132.3",
    "twice-cyclic type then data, VeraFoo-above-prelude":
        "1:E154.2 1:E184.11 1:E132.3",
    # `type Int` is refused and the `data` is surplus (§8.5.5), so `Int` is the
    # primitive, which takes no type argument.
    "twice-type then data, Int-below":
        "1:E133.8 2:E158.12 2:E184.12",
    # No user program reaches this cell: only the compiler's own prelude is
    # checked as the prelude, and it declares no alias of a reserved name.  An
    # alias of one is not read above its declaration there, so the built-in's
    # E133 is said beside the alias's.
    "twice-type then data, Int-below-prelude":
        "1:E133.8 2:E184.12 1:E133.16",
    "twice-type then data, Int-above":
        "1:E158.12 1:E184.12 2:E133.8",
    "twice-type then data, Int-above-prelude":
        "1:E184.12 2:E133.16",
}


def _said(diags: list[Diagnostic]) -> list[str]:
    """Each diagnostic's code, line, and text but its rationale."""
    return [f"{d.error_code} {d.location.line}: {d.description} | {d.fix}"
            for d in diags]


def _checked_as_the_prelude(text: str) -> list[Diagnostic]:
    """*text* checked as `vera.checker.core.check_prelude_bodies` checks the
    prelude, which no command does to a program."""
    checker = TypeChecker(source=text, file=PRELUDE_FILE)
    checker._prelude_namespace = True
    checker.check_program(pipeline.parse(text).program)
    return list(checker.errors)


def _diagnostics(tmp_path: Path, text: str, holder: str) -> list[str]:
    """What the check of *text* says, as the entry file, as a module the
    entry imports, or as the prelude is checked."""
    if holder == "prelude":
        return _said(_checked_as_the_prelude(text))
    files = {"main.vera": text}
    if holder == "module":
        files = {"mid.vera": text,
                 "main.vera": f"import mid;\npublic fn go(@Unit -> @Int)"
                              f" {_C} {{ 1 }}\n"}
    diags = list(pipeline.check(
        pipeline.write_tree(tmp_path, files)).diagnostics)
    name = "mid.vera" if holder == "module" else "main.vera"
    assert {Path(d.location.file or "?").name for d in diags} <= {name}
    return _said(diags)


def _program(place: str, use: str, decl: str) -> str:
    return {"below": f"{use}\n{decl}\n", "above": f"{decl}\n{use}\n",
            "never": f"{use}\n"}[place]


@pytest.mark.parametrize(
    ("family", "kind", "place", "holder"), CELLS,
    ids=["-".join(cell) for cell in CELLS])
def test_a_name_denotes_its_declaration_wherever_it_is(
    tmp_path: Path, family: str, kind: str, place: str, holder: str,
) -> None:
    """The whole list of diagnostics of each cell."""
    said = _diagnostics(
        tmp_path, _program(place, *FAMILIES[family][kind]), holder)
    row = "-".join((family, kind, place))
    cell = EXPECTED.get(f"{row}-{holder}", EXPECTED[row])
    assert said == [
        f"{key.split('.')[0]} {line}: {TEXT[key]}"
        for line, key in (said.split(":") for said in cell.split())]


@pytest.mark.parametrize("holder", ["entry", "module", "prelude"])
@pytest.mark.parametrize("place", ["below", "above"])
@pytest.mark.parametrize("kind", TWICE)
def test_a_surplus_declaration_changes_no_use(
    tmp_path: Path, kind: str, place: str, holder: str,
) -> None:
    """§8.5.5 as an oracle: the first declaration is the one every use
    resolves against, so the surplus one adds its own E184 and changes
    nothing else the check says.

    One exception, by another rule: a `data` that takes a built-in type's
    name is refused, and a use of the name at the wrong arity then owes no
    E133 of its own (#1563), surplus or not.  The prelude refuses none."""
    use, first, surplus = TWICE[kind]
    both = _diagnostics(
        tmp_path / "both", _program(place, use, f"{first} {surplus}"), holder)
    alone = _diagnostics(tmp_path / "alone", _program(place, use, first), holder)
    if kind == "type then data, Map" and holder != "prelude":
        assert [d[:5] for d in alone].count("E133 ") == 1
        alone = [d for d in alone if not d.startswith("E133 ")]
    assert [d for d in both if not d.startswith("E184 ")] == alone
    assert len(both) == len(alone) + 1


#: What an importer reads of a module's registration, which meets the module's
#: forward references before the module's own check does: the name listed, the
#: module's use and declaration, the importer's body, and what the check says.
IMPORTED: dict[str, tuple[str, str, str, str, list[str]]] = {
    "generic data in a signature": (
        "take", f"public fn take(@Dat<Int> -> @Int) {_C} {{ 1 }}",
        "public data Dat<T> { Dc(T) }", "take(3)",
        ["E202 2: Argument 0 of 'take' has type Int, expected Dat<Int>."]),
    "data in a signature": (
        "take", f"public fn take(@Dat -> @Int) {_C} {{ 1 }}",
        "public data Dat { Dc }", "take(3)",
        ["E202 2: Argument 0 of 'take' has type Int, expected Dat."]),
    "data in a constructor field": (
        "Own", "public data Own { Oc(Dat<Int>) }",
        "public data Dat<T> { Dc(T) }", "match Oc(3) { Oc(_) -> 1 }",
        ["E213 2: Constructor 'Oc' field 0 has type Int, expected "
         "Dat<Int>."]),
    "data in an alias": (
        "Own", "type Own = Array<Dat<Int>>;", "public data Dat<T> { Dc(T) }",
        "1",
        ["E192 1: Cannot import 'Own' from module 'mid': it is a type alias, "
         "which no import can name. | Declare your own copy in this file, "
         "'type Own = Array<Dat<Int>>;', and remove this import of 'mid'.  "
         "It names 'Dat', which this file has to import or declare too."]),
    "effect in an alias": (
        "Own", "type Own = fn(Unit -> Unit) effects(<Eff>);",
        "effect Eff { op ping(Int -> Unit); }", "1",
        ["E192 1: Cannot import 'Own' from module 'mid': it is a type alias, "
         "which no import can name. | Module 'mid' has an error in its "
         "declaration of 'Own' (E340).  Correct that first."]),
}


@pytest.mark.parametrize("place", ["below", "above"])
@pytest.mark.parametrize("kind", IMPORTED)
def test_an_importer_reads_a_module_with_its_forward_references(
    tmp_path: Path, kind: str, place: str,
) -> None:
    """A type a module's registration did not find admits every argument, so
    without the module's declarations `take(3)` checked clean."""
    name, use, decl, body, expected = IMPORTED[kind]
    diags = pipeline.check(pipeline.write_tree(tmp_path, {
        "mid.vera": _program(place, use, decl),
        "main.vera": f"import mid({name});\n"
                     f"public fn go(@Unit -> @Int) {_C} {{ {body} }}\n",
    })).diagnostics
    said = _said([d for d in diags
                  if Path(d.location.file or "?").name == "main.vera"])
    assert len(said) == len(expected), said
    for got, want in zip(said, expected):
        assert got.startswith(want), got


def test_repro_a_surplus_data_takes_no_use_from_a_cyclic_alias(
    tmp_path: Path,
) -> None:
    """The alias is `Two`'s declaration, so nothing takes a type argument:
    an E133 said the mention in its body lacks the one the refused `data`
    declares."""
    said = _diagnostics(
        tmp_path,
        "type Two = Array<Two>;\nprivate data Two<T> { Dc(T) }\n", "entry")
    assert [d.split(":")[0] for d in said] == ["E184 2", "E132 1"]


@pytest.mark.parametrize("decl", [
    "public data Future { Dc }",
    "public data Future { Dc } type Future = Bool;",
    "type Future = Bool; public data Future { Dc }",
], ids=["data", "data then type", "type then data"])
def test_repro_a_refused_builtin_name_is_the_builtin_in_a_module(
    tmp_path: Path, decl: str,
) -> None:
    """`Future` is built in, so a module that takes the name is refused for
    the declaration alone: the name was read as the module's own `Future`,
    which was never registered, and each use said "nothing in scope declares
    it" (E136)."""
    said = _diagnostics(tmp_path, f"{decl}\n{_takes('Future<Int>')}\n",
                        "module")
    assert [d.split(":")[0] for d in said] == [
        "E158 1", *(["E184 1"] if "type" in decl else [])]


def test_an_importer_of_a_refused_builtin_name_owes_no_error(
    tmp_path: Path,
) -> None:
    """A name an import supplies from a refused `data`: a use at an arity
    the built-in does not take was written against that declaration, whose
    E158 is the one error it owes (#1563)."""
    diags = pipeline.check(pipeline.write_tree(tmp_path, {
        "mid.vera": "public data Future { Dc }\n",
        "main.vera": f"import mid(Future);\n{_takes('Future')}\n",
    })).diagnostics
    assert [d.split(":")[0] for d in _said(list(diags))] == ["E158 1"]


def test_repro_a_surplus_data_takes_no_use_from_a_primitive(
    tmp_path: Path,
) -> None:
    """`type Int` is refused (E158) and the `data` after it is surplus
    (E184), so `Int` is the primitive and `Int<Bool>` owes its E133: the
    surplus `data`'s one parameter let it pass."""
    said = _diagnostics(
        tmp_path,
        "type Int = Bool;\nprivate data Int<T> { Dc(T) }\n"
        + _takes("Int<Bool>") + "\n", "entry")
    assert [d.split(":")[0] for d in said] == ["E158 1", "E184 2", "E133 3"]
