# Chapter 8: Modules

## 8.1 Overview

Vera supports a file-based module system. Each `.vera` file is a module. Modules declare their identity, import declarations from other modules, and control which of their own declarations are visible to importers.

The module system provides:

1. **Module identity**: a dotted path that names the module.
2. **Imports**: selective or wildcard import of declarations from other modules.
3. **Visibility**: `public` and `private` access control on functions and data types.
4. **Resolution**: a file-system-based algorithm that maps import paths to source files.
5. **Cross-module type checking**: imported declarations are registered in the type environment for bare-call lookup.
6. **Cross-module verification**: imported function contracts are available to the SMT solver at call sites.
7. **Cross-module compilation**: imported function bodies are flattened into the importing module's WASM binary.

## 8.2 Module Declaration

Every module may optionally declare its identity with a `module` statement at the top of the file:

```vera
module vera.math;
```

The module path is a dot-separated sequence of lowercase identifiers. The path conventionally mirrors the file's location on disk relative to the project root (e.g., `vera.math` corresponds to `vera/math.vera`), but this is not enforced. A module is named in a program by the path its imports use (§8.6.2), not by this declaration.

The grammar for module declarations is:

```ebnf
module_decl: MODULE module_path SEMICOLON
module_path: LOWER_IDENT (DOT LOWER_IDENT)*
```

The module declaration must appear before any import declarations or top-level definitions. A file without a module declaration is still a valid module; it is treated as an anonymous module.

## 8.3 Import Declarations

A module imports declarations from other modules using `import` statements:

```vera
import vera.math;
import vera.collections(List, Maybe);
```

Import declarations appear after the module declaration (if any) and before any top-level definitions. There are two forms:

### 8.3.1 Wildcard Import

```vera
import vera.math;
```

A wildcard import makes all `public` declarations from the imported module available in the importing module. No parenthesised name list is given.

### 8.3.2 Selective Import

```vera
import vera.math(magnitude, larger);
```

A selective import makes only the named declarations available. Each name in the parenthesised list must refer to a `public` declaration in the imported module. A module named by more than one `import` statement is imported once, with the union of their lists; a wildcard admits everything. Attempting to import a `private` declaration is an error:

```text
Error: Cannot import 'helper' from module 'vera.math': it is private.
```

So is a name that refers to no importable declaration of the module (**E192**), whether the module declares nothing of that name or declares it as something no import can name:

```text
Error: Cannot import 'magnitud' from module 'vera.math': the module declares nothing of that name.
```

A constructor is one such name: importing its data type is what makes it available (§8.5.4). The others are a type alias, an effect and an effect's operations, which are module-local (§8.4.1), and an ability and its operations, which are not importable (§8.5.5). The rule holds for every name in every list, beside a whole-module import of the same module as well.

A name an import is refused for, by E150 or by E192, is reported once, at the import that lists it. A use of the name draws no error of its own, and nor does a use of a constructor or an operation the declaration would have brought with it.

**Design note.** Vera does not support wildcard exclusion syntax (e.g., `import m hiding(x)`). When a module exports names that conflict with local definitions or other imports, the canonical mechanism is selective import: list exactly the names needed. That is advice for the local-definition case (§8.5.2), and a requirement for the two-import case (§8.5.2.2). Wildcard exclusion would be a semantic equivalent of selective import (the same import set expressible two ways), violating the one-canonical-form principle (§0.2.3). When wildcard import causes a name clash, the local definition shadows the import (§8.5.2), and the imported version remains accessible via module-qualified call syntax (§8.5.3). Both mechanisms address a clashing data type or constructor name as well: each module's declaration is a type of its own (§8.5.4), and where a value of one must reach code expecting the other, the remedy is to declare the type once, in one module, and import it in the other (§8.5.2.2).

### 8.3.3 Grammar

```ebnf
import_decl: IMPORT module_path import_list? SEMICOLON
import_list: LPAREN import_name (COMMA import_name)* RPAREN
import_name: LOWER_IDENT | UPPER_IDENT
```

Import names can be lowercase (functions) or uppercase (data type names). Importing a data type also makes its constructors available.

## 8.4 Visibility

Every top-level `fn` and `data` declaration must have an explicit visibility modifier: `public` or `private`. Omitting the modifier is a compile error.

<!-- vera:run fn="magnitude" args="3" stdout="3" -->
```vera
public fn magnitude(@Int -> @Int)
  requires(true)
  ensures(@Int.result >= 0)
  effects(pure)
{
  if @Int.0 < 0 then {
    0 - @Int.0
  } else {
    @Int.0
  }
}

private fn helper(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Int.0 + 1
}
```

### 8.4.1 Visibility Rules

- `public` declarations are visible to any module that imports them.
- `private` declarations are visible only within the module that defines them.
- Type aliases (`type Foo = ...`), effect declarations (`effect E { ... }`), module declarations, and import statements do not take visibility modifiers. These declarations are **module-local**: they are not importable by other modules. If another module needs the same type alias or effect, it must declare its own copy. The prelude's own combinators resolve their closure-parameter types through aliases a program cannot name: those aliases carry reserved names, and a name beginning with `Vera` followed by an uppercase letter or digit is a compile error (**E154**), whether the program *declares* that name as a type, an alias, an effect, an ability or a constructor, *binds* it as a type parameter, or merely *mentions* it in a type or in an import's name list. The reservation is one rule across every namespace, so the prelude's internal namespace can be neither re-typed, shadowed by a binder, nor referenced, and a program that wants a short name for a function type declares its own alias for it. Outside a type position there is no alias escape, so the fix in the effect, ability and constructor namespaces is a name that does not start with the reserved prefix. The same namespace has a form a function name takes: a name beginning with `vera_` belongs to the library (§9.1.2), and is a compile error (**E154**) wherever a program writes one, as the name of a function, a `where` helper or an operation of an effect or an ability it declares, or in a call of one (bare, piped, in a contract, an `assert` or a refinement, qualified by an effect, or through a module path), in a handler clause, or in an import's name list. The refusal does not depend on whether the library declares the name, so a program cannot tell from it which such functions exist. The prefix is exact: `vera`, `veranda_count` and `my_vera_x` are ordinary names. A module path segment is not a function name and is not reserved. One predicate, `vera.prelude.in_library_namespace`, answers for both forms. The prelude is a module whose names are **reserved**: no declaration may take one, in the entry file or in any module, whatever its shape, so that each name the prelude declares has one meaning in every file. A `data` declaration, a `type` alias or a type parameter named after a prelude data type (`Option`, `Result`, `Ordering`, `UrlParts`, `Json`, `HtmlNode`, `Decimal`, `Request`, `Response`), a built-in data type (`MdBlock`, `MdInline`) or a built-in type name (`Array`, `Future`, `Map`, `Set`, `Tuple`) is **E158**, whatever number of type parameters it takes, and a function or a `where` helper named after one of the prelude's functions (`option_map`, `result_map`, `html_attr`, the `json_*` accessors and the rest, §9.1.2) is **E151** (one beginning with `vera_` is E154, above), on the same rule that reserves built-in function names (**E151**) and built-in effect names (**E152**); the fix is to rename the declaration. The built-in type names are reserved for a reason of their own as well: the compiler recognises `Future` and `Tuple` by name throughout code generation (how a value is rendered, compared and laid out), and a declaration of `Array`, `Map` or `Set` that takes the built-in's number of type arguments would be the same type as the built-in, so a value of the built-in would be accepted where a value of the declaration is expected and read through the wrong layout. For `Future` and `Tuple` the reservation also covers the **constructor** namespace (`data Box { Tuple(Bool) }` is also **E158**), because code generation keys the built-in on the constructor's name as well as the type's. No other constructor name is reserved: a declaration may take a built-in type's name as a constructor (`data Money { Decimal(Int) }`), a primitive's (`data Value { Int(Int) }`) or a prelude constructor's, and a declaration that takes a prelude constructor's name does not change what the prelude's constructor of that name means: constructor layouts are keyed per owning data type, so the two coexist (a `data ZzBox { Less(Bool) }` leaves `Ordering`'s `Less` rendering as `Less`). The primitive type names (`Int`, `Nat`, `Bool`, `Float64`, `String`, `Byte`, `Unit`, `Never`) are reserved too, as a `data` type and as a `type` alias alike, for a different reason: a type position resolves the name to the primitive before it consults any declaration, so a declaration of one could never be named (**E158**). `vera.prelude.reserved_function_names()` and `vera.prelude.reserved_type_names()` are the one source of the reserved set.
- Functions declared inside `where` blocks are always local to the parent function and do not take visibility modifiers.

### 8.4.2 Data Type Visibility

The same rules apply to `data` declarations:

```vera
public data Color {
  Red,
  Green,
  Blue
}

private data InternalState {
  Active(Int),
  Idle
}
```

When a `public` data type is imported, all of its constructors are also available. A `private` data type's constructors cannot be accessed from outside the module.

### 8.4.3 Generic Declarations

For generic functions, the visibility modifier precedes `forall`:

<!-- vera:no-run category="non-scalar-entry" reason="its exported functions take T parameters" -->
```vera
public forall<T> fn identity(@T -> @T)
  requires(true)
  ensures(true)
  effects(pure)
{
  @T.0
}
```

## 8.5 Name Resolution

### 8.5.1 Bare Calls

Imported declarations are available as **bare calls**: the importer does not need to qualify the name with the module path:

<!-- vera:run fn="abs_max" args="-3 -5" stdout="3" -->
```vera
module vera.examples.modules;

import vera.math(magnitude, larger);

public fn abs_max(@Int, @Int -> @Int)
  requires(true)
  ensures(@Int.result >= 0)
  effects(pure)
{
  magnitude(larger(@Int.0, @Int.1))
}
```

Here, `magnitude` and `larger` resolve to the imported functions from `vera.math`.

### 8.5.2 Shadowing

Local definitions shadow imported declarations. If a module imports `magnitude` from `vera.math` but also defines its own `magnitude`, the local definition takes precedence for bare-call resolution. The import is not an error; it is unused for that name.

The shadowing rule follows from registration order: imported names are injected into the type environment first, and the local declarations are registered after them, replacing any imported declaration of the same name. The injection uses `setdefault`, so an import never replaces a built-in.

### 8.5.2.1 Resolution Inside an Imported Module's Body

A module's own bodies resolve in **that module's** namespace: its declarations
plus what it imports (§8.5.1, §8.5.2). This is independent of which program is
compiling it. A bare call inside `mid.vera` names what `mid` can see, never what
the importing program happens to declare.

The importing program's namespace is a different set, and the two need not agree
on a name. A declaration is reachable by its **bare name in the importing
program** only when all three hold:

- it is `public`;
- the importing program's import list admits it (a wildcard import admits every
  public declaration; a selective import admits only the names it lists);
- the importing program does not itself declare that name (§8.5.2 shadowing).

A declaration failing any of these is **qualified-only**: it does not own the
bare name in the importing program. It is still called by bare name from its own
module's bodies, which resolve in their own namespace as above.

Qualified-only is not the same as importer-callable. A module-qualified call
(§8.5.3) reaches a declaration only when it is `public` **and** its module is
imported directly **and** the import list admits the name; the other cases are
rejected rather than routed: a private declaration is `E232`, a name outside the
import list is `E231`, and a module the program does not import at all is not in
scope to qualify. So the only declarations that fail the bare-name predicate and
remain callable by an importer are the public, admitted ones of a directly
imported module that the importer also shadows. Everything else that is
qualified-only (private declarations, names outside the import list, and
everything in a transitively reached module) is reachable only from its own
module's bodies.  Every module declaration is compiled under a module-qualified
internal name (§8.9.1), which is a naming rule, not a call surface.

Two same-named qualified-only declarations in different modules are distinct, and
neither is the importer's.

A module reached only **transitively** (§8.6.4) contributes nothing to the
importing program's namespace, so all of its declarations are qualified-only
there, whatever their visibility.

These are properties of the importer, not of the declaration: the same module,
imported two ways, can have a declaration own the bare name in one program and be
qualified-only in another.

### 8.5.2.2 Two Imports Supplying One Name

§8.5.2 orders a local declaration against an import. Nothing orders two
**imports** against each other. When two of a namespace's imports both supply
the same bare name (each `public`, each admitted by that import's list), and
the namespace declares nothing of that name itself, the bare name names two
declarations and the language chooses neither.

A program **MUST NOT** leave a namespace in that position. The rule covers all
three declaration namespaces, each with its own code:

| Clashing name | Code |
|---------------|------|
| function | **E155** |
| data type | **E156** |
| constructor | **E157** |

A constructor is admitted by its parent type's name (§8.5.4), so
`import m(Shape)` supplies `Sq` without naming it, and two modules exporting
differently-named types that share a constructor name clash on the constructor
alone. The three are therefore reported independently.

Two declarations in ONE namespace sharing a constructor name are the same clash
asked of a single file, and are **E159**, located at the second declaration and
naming the first; shadowing a *prelude* constructor is not that shape and stays
legal (§8.4.1).  A local declaration taking a constructor name an *imported*
type also declares is likewise outside this rule and is compiled correctly:
each namespace resolves a constructor name against its own declarations first,
then the types it imports, so the local declaration shadows the imported one
(§8.5.2) without changing what that name means inside the module that exports
it.

Each is rejected at check time, in whichever namespace holds the clash: the
entry program's, or any module's, since a module's bodies resolve in their own
namespace (§8.5.2.1) and the rule is a property of that namespace rather than of
the file being compiled. A name the built-in registry or the prelude already
owns is not a clash: the incumbent holds the bare name and the imports never
win it, exactly as a local declaration settles one (§8.5.2).

The refusal is a property of the **import list alone**. It does not require any
body to name the clashing name, and rewriting a call in module-qualified form
does not lift it; qualification disambiguates a call site, while the clash is
in the namespace. It is also the one error the clash gives: a use of the
clashing name resolves to nothing and draws no error of its own, such as an
unresolved call (E200) or an unknown constructor (E210, E320), which would only
restate it.

For a clashing **function** name, two resolutions, differing in which
suppliers the namespace can still reach:

- **Selective import** (§8.3.2): list exactly the names needed, so at most one
  import supplies the clashing name. The other module's declaration of it is
  then outside the import list and unreachable from this namespace (§8.5.2.1).
- **A local declaration** (§8.5.2): declare the name here. Every bare call is
  then the local one, so the imports no longer compete, and each import's
  declaration remains reachable through the module-qualified form (§8.5.3).

Both apply to a clashing **data type** or **constructor** name as well.  A
declaration settles a clash in its own namespace only (§8.5.5).  A `data`
declaration or a `type` alias settles a data type name, because the two share
one namespace, and a `data` declaration's constructors settle the constructor
names they take.  An effect, an ability, an operation of either or a `where`
helper of the clashing name settles nothing.  Each
module's `data` declaration is a type of its own, whatever it describes
(§8.5.4): two modules may each declare a `Box`, the same constructors in the
same order or not, and neither is the other's, so the check-time ambiguity is
all there is to resolve.  Where a value has to cross between the two modules,
the resolution is to declare the type once, in one module, and import it in the
other; a value of one module's `Box` passed where the other's is expected is a
type mismatch at check (**E202** for an argument), whose message names both
owners.

**Design note.** The alternative, defining an order (first import wins, or last),
was rejected. It would make the resolved declaration implicit in import
sequence, which §0.2.2 excludes, and it would enlarge the valid-program set with
programs whose meaning depends on that sequence, which §0.2.6 excludes. It would
also make a *dependency update* a silent semantic change: a library adding an
export would rebind a downstream namespace's bare call to a different body,
where refusal reports the change at the importer. Refusal is additionally the
reversible choice: an order could still be defined later, giving every refused
program a meaning, whereas retreating from an order to refusal would break
programs that had come to rely on it.

### 8.5.3 Module-Qualified Calls

Vera supports module-qualified function calls using `::` to separate the module path from the function name:

<!-- vera:template name="imports-math" sample="0"
import vera.math;

public fn example(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
$fence
}
-->

<!-- vera:in template="imports-math" -->
<!-- vera:run fn="example" stdout="5" -->
```vera
vera.math::magnitude(-5)
```

The path portion (`vera.math`) identifies the module using dot separators, and `::` separates the path from the function name (`magnitude`). Arguments follow in parentheses. This syntax can be used anywhere a function call is valid.

The grammar is:

```ebnf
module_call: module_path "::" LOWER_IDENT "(" arg_list? ")"
```

A module-qualified call through the path of a module the file imports resolves against that module's public declarations. Module-qualified calls are not affected by local shadowing -- if the importer defines its own `magnitude`, a module-qualified call `vera.math::magnitude(x)` still calls the module's version.

A module's own path names the module itself. Inside a file whose `module` declaration gives the path `ma`, `ma::two(x)` calls that file's own top-level `two` (a private one too, since the call is inside the module that declares it, §8.4.1), and it is checked, verified and compiled as the bare call to that top-level function is: it is a call-graph edge (§5.6), and a tail call where the bare call would be one. The one difference is the one a qualified call always has: nothing local shadows it, so where a `where` helper of `four` is also named `two`, the bare `two(x)` inside `four` reaches the helper and `ma::two(x)` the module's function. The path is the file's own only when the program reaches the file by it. An imported module's declaration must give the path it is imported by, and the entry file's must not be the path of a module the entry resolves, which that path names instead. So a file without a `module` declaration, or one imported under a path it does not declare, has no path of its own to qualify by, and the fix **E230** gives there is the declaration. Every other path must be a module the file imports (**E230**), and a name its own path does not declare at the top level is **E233**.

**Design note.** Vera does not support import aliasing (renaming a declaration at the import site). Where two reachable declarations share a name, the module-qualified call syntax (`vera.math::magnitude(x)`) names the one wanted without introducing a second name for the same declaration: for a name a local declaration shadows (§8.5.2), and, together with a local declaration or a selective import, for two imports supplying one name (§8.5.2.2). Aliasing would violate the one-canonical-form principle (§0.2.3): the same function could be referenced by different names in different files, making semantically identical call sites textually distinct.

### 8.5.4 Constructor Resolution

When a `public` data type is imported, its constructors are available as bare names:

```vera
import vera.collections(List);

-- Nil and Cons are now available
```

Constructor names follow the same shadowing rules as function names: a local
declaration shadows an imported constructor (§8.5.2), and a constructor name two
imports both supply is refused (§8.5.2.2, **E157**) exactly as a function name
is. An imported type's constructors are admitted by the type's name, so a
selective import naming the type admits all of them.

Here `vera.collections` supplies `List`, whose constructors are `Nil` and
`Cons`. The file's own `Stack` also declares a `Nil`, and in this file the bare
name `Nil` is `Stack`'s:

<!-- vera:run fn="pushed_is_empty" args="1" stdout="0" -->
```vera
import vera.collections(List);

private data Stack {
  Nil,
  Push(Int, Stack)
}

private fn is_empty(@Stack -> @Bool)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @Stack.0 {
    Nil -> true,
    Push(@Int, @Stack) -> false
  }
}

public fn pushed_is_empty(@Int -> @Bool)
  requires(true)
  ensures(true)
  effects(pure)
{
  is_empty(Push(@Int.0, Nil))
}
```

A constructor name no type in scope declares is an error: **E210** for a
construction with arguments, **E214** for a nullary one, **E320** and **E322**
for the same in a pattern. One case is a warning instead. When the constructor
belongs to a `public` data type of a module this file reaches through its
imports, but the file does not import the type (such as one that reaches it
only through an imported function's signature, as in `paint(Green)` after
`import ma(paint);` where `ma` imports `Colour` from `mb`), it compiles and is
reported at warning severity, with the import that names it
(`import mb(Colour);`) as the fix: **E210** or **E214** for a construction,
**E320** or **E322** for a pattern such as `Some(Green)`. It is typed by its own
declaration either way, so a pattern's fields bind at their declared types, a
`match` on the type must cover that declaration's constructors (§4.9.2), and a
constructor of another type cannot match the scrutinee (**E314**), exactly as
when the type is imported. It resolves this way only when it denotes exactly one
declaration: one module's public type declares the name, no other module the
file can see declares a type of the same name, and no data type of that name is
declared in this file or imported into it. Otherwise it is an error.

Importing a data type admits its constructors.  No module may declare a type
named like one the prelude provides (§8.4.1, **E158**), so an imported type's
name is never the prelude's.  Importing a `private` type is **E150**, as for any
other name.

Two modules may each declare a data type of one name, and constructors of one
name: each declaration is a type of its own, in compilation as in checking
(§11.16), so what the two describe does not matter and a value of one is not a
value of the other.  A value of one module's type that reaches code expecting
the other's (`bone(aone(6))`, with `liba::aone(@Int -> @Shape)` and
`libb::bone(@Shape -> @Int)`) is a type mismatch at check (**E202** for an
argument, **E314** for a pattern), whose message names both owners
(`liba.Shape`, `libb.Shape`) and whose fix names the expected type's import and
its constructors.  An entry file's `data Shape` beside a module's is two types
in the same way.

Two declarations being two types settles compilation, not scope: where two
imports both supply the bare name, §8.5.2.2's ambiguity refusal applies first,
so two identical declarations are still E156 / E157 at check time.

### 8.5.5 One Declaration per Name

A namespace holds one declaration of each name. A second declaration of a
name in the same namespace is rejected at check time (**E184**), located on
the surplus declaration with the first one's line in its rationale, and one
error is reported for each surplus declaration. The first declaration stays
the one every use of the name resolves against. Two declarations of one name
have no distinguishing spelling, so a use could reach only one of them,
chosen by declaration order, which the program does not state (§0.2.2); the
other could never be used.

Two `where` helpers named `h` in one block are the shape the rule refuses. The
second is reported (E184) at its own declaration, naming the first's line, and
the call in `f` resolves to the first:

<!-- vera:skip-check category="WRONG" code="E184" reason="two where helpers of one name in one block: E184 at the second" -->
```vera
private fn f(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  h(@Int.0)
}
where {
  fn h(@Int -> @Int)
    requires(true)
    ensures(true)
    effects(pure)
  {
    @Int.0 + 1
  }

  fn h(@Int -> @Int)
    requires(true)
    ensures(true)
    effects(pure)
  {
    @Int.0 + 2
  }
}
```

A `where` block nested in a helper is a different namespace, so reusing a name
there is not a duplicate. Inside `h` the call reaches `h`'s own `k`, the nearer
one, and `g(1)` is 11:

```vera
private fn g(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  h(@Int.0)
}
where {
  fn h(@Int -> @Int)
    requires(true)
    ensures(true)
    effects(pure)
  {
    k(@Int.0)
  }
  where {
    fn k(@Int -> @Int)
      requires(true)
      ensures(true)
      effects(pure)
    {
      @Int.0 + 10
    }
  }

  fn k(@Int -> @Int)
    requires(true)
    ensures(true)
    effects(pure)
  {
    @Int.0 + 1
  }
}
```

| Namespace | One declaration of a name per | Rule |
|-----------|-------------------------------|------|
| Functions | file | E184 |
| `where` helpers | `where` block (§5.6.2) | E184 |
| Types: `data` declarations and `type` aliases share one | file | E184 |
| Constructors | file | E159 across two `data` declarations (§8.5.2.2); E184 within one |
| Effects | file | E184 |
| Effect operations | effect | E184 |
| Abilities | file | E184; E185 for a built-in ability's name (§9.8) |
| Ability operations | every ability in scope, the built-in ones included (§9.8) | E184; E185 for a built-in ability's operation |
| Handler clauses | `handle` expression | E184 |
| Type parameters | parameter list: a `forall` list, or a `data`, `type`, `effect` or `ability` parameter list | E184 |

A file is the entry program or one module, and the rule holds in every file a
program reaches. The same name in a *different* namespace is not a duplicate:

- **A nested scope.** A `where` block nested in a helper is its own namespace,
  so its helpers may reuse names from the enclosing block. A helper may share
  a top-level function's name, and inside its parent the helper is the one a
  bare call reaches. A helper's own `forall` parameter may share a name with
  its parent's, and inside the helper the name is the helper's (§5.6.2). A
  `handle` expression nested inside another handler for the same effect has
  its own clauses.
- **A sibling scope.** Two functions' `where` blocks, two effects' operation
  lists, and two declarations' type-parameter lists are different namespaces.
  Two abilities' operation lists are not: ability operations share one
  namespace across every ability in scope (§9.8).
- **Another kind of namespace.** A `data` type and its constructors are
  two namespaces, so `data Box { Box(Int) }` declares each name once; an
  effect, an ability and a data type may likewise share a name.
- **Another file.** A local declaration shadows an imported one (§8.5.2).
  Aliases and effects are module-local (§8.4.1) and abilities are not
  importable, so a module's declaration of one never meets the importer's.
  Two imports supplying one name are §8.5.2.2's rule (E155, E156, E157).
- **The prelude.** A declaration in the entry file shadows the prelude's
  (§8.4.1). A built-in function or effect cannot be redeclared (E151, E152),
  nor can a built-in ability or one of its operations (E185); the built-in
  type names `Array`, `Map`, `Set`, `Future` and `Tuple`, the primitive type
  names and the prelude's data type names are reserved (E158).

An import names declarations rather than declaring one, and the lists that
name one module are unioned: `import m(f);` beside `import m(g);` admits both
`f` and `g`, to a bare call and to a module-qualified one alike, and a
whole-module `import m;` beside a selective list admits everything the module
exports. A name listed twice, or a module imported twice with one list, admits
nothing more, so neither is a duplicate.

## 8.6 Module Resolution Algorithm

The resolver maps an import path to a source file on disk using a simple file-system-based algorithm.

![Module resolution: path mapping relative to the importer then the project root, a parse cache keyed by module path, an in-progress set that rejects circular imports, and recursive resolution, with transitively reached modules compiled but not visible to the original importer.](../assets/diagrams/module-resolution.svg)

### 8.6.1 Path Mapping

Given an import path like `vera.math`:

1. Convert the dotted path to directory separators and append `.vera`:
   `vera.math` becomes `vera/math.vera`

2. Try to find the file relative to the importing file's parent directory.

3. If the importing file's parent differs from the project root, also try relative to the project root.

For example, if `examples/modules.vera` imports `vera.math`, the resolver looks for:
- `examples/vera/math.vera` (relative to importing file)
- `vera/math.vera` (relative to project root)

A candidate is found when the filesystem says it is a file; a symbolic link is the file it points at. When asking about a candidate fails, the operating system's error decides what the lookup does, whatever the platform or the interpreter that runs the compiler:

- An error that says no file is at the path (no such file or directory, a component of the path that is not a directory, a loop of symbolic links, a name too long for any file) is the same as a candidate that is not a file: the lookup goes on to the next candidate, and when none remains the import is **E012**.
- Any other error (a directory on the path that the process may not enter, above all) means the lookup cannot tell whether the candidate is the file the import names. The import is refused with **E013** at the import, naming the error. The lookup does not go on to a later candidate in its place, since the earlier one, if it is a file, is the one the import names; and it does not report the module missing, since it may be there.

A file that is found and cannot then be read is E013 too (§8.6.5).

### 8.6.2 Caching

Each resolved module is parsed and transformed exactly once. Subsequent imports of the same module path return the cached result. The cache key is the module path tuple (e.g., `("vera", "math")`).

Every later stage links a module by its path, so a module's path and its file name each other one to one in a program: a module path names one file, and a file is one module, under one path. Each import is still looked up from its own importing file (§8.6.1), and a program whose lookups break either half is refused at the import that meets the conflict:

- **E014**: an import finds a file for a path that another import in the program found as a different file (`main.vera` imports `lib` as `lib.vera`, and `a/mid.vera` imports `lib` as `a/lib.vera`, the file beside it). The fix states the rule: give one of the two modules another path, and change its imports, its own `module` line and the calls qualified by its old path to match.
- **E015**: an import reaches, by one path, a file that another import in the program reaches by another (`main.vera` imports `a/lib.vera` as `a.lib`, and `a/mid.vera` imports the same file as `lib`). The fix states the rule: import the file by one path everywhere, one that reaches it from both importers. A module's own imports are looked up from the directory of its file's one entry, a symbolic link followed, so an import that reaches the file by the same path through an entry in another directory (a second hard link) is E015 too, in either order, and an import that differs in both its path and its directory is one E015 whose fix asks for both. The first entry to reach the file is the one it is read from, and what that read reports stands: with two hard links in two directories, an import the file makes that only one directory satisfies is E012 when the other entry is read first.
- An import that breaks both halves at once, its path bound to another file and its file to another path, is one refusal and is reported once, as **E014**, at that import.
- An import that is refused binds nothing, whatever module another import of the same path binds: a name its importer calls from it is unresolved.

Whether two names are one file is the filesystem's answer: a symbolic link is the file it points at, two hard links are one file, and on a filesystem that compares names without case two spellings that differ only in case are one file. Whether a program is refused does not depend on the order its imports are resolved in, and a program with one conflict is refused with the same code in either order. The order decides which import a diagnostic names first and, in a program with more than one conflict, which of them are reported: an import that is refused binds nothing and is not read, so another conflict it takes part in may go unreported, and the program is told of one or more of its conflicts, by E014, E015 or both. Each import a diagnostic names is a real conflict.

### 8.6.3 Circular Import Detection

The resolver tracks the files that are currently being resolved (in-progress set). If an import reaches a file while it is already in progress, by its own path or by another, a circular import error is reported:

```text
Error: Circular import detected: 'vera.math' is already being resolved.
```

Circular imports are not allowed. The dependency graph must be acyclic.

### 8.6.4 Transitive Resolution

When a module is resolved, its own imports are also resolved recursively. This means importing module A, which imports module B, will resolve both A and B. However, declarations from B are not transitively visible to the original importer; only A's public declarations are available.

### 8.6.5 Resolution Errors

If the resolver cannot find a file for an import path, a diagnostic is emitted:

```text
Error: Cannot resolve import 'vera.missing': no file found.
  Looked for 'vera/missing.vera' relative to the importing file and project root.
  Fix: Create the file 'vera/missing.vera' or check the import path.
```

If parsing the resolved file fails, the parse error is reported as a resolution diagnostic with the import location (**E013**), at each import that reaches it. A resolved file that cannot be read, and a lookup the filesystem cannot answer (§8.6.1), are E013 at the import as well, naming the operating system's error. A file that is not UTF-8 is reported once, at the file (**E024**, §1.1), however many imports reach it.

A path that names two files in one program is **E014**, and a file imported by two paths is **E015** (§8.6.2).

## 8.7 Cross-Module Type Checking

When a program has imports, the type checker performs an additional registration pass before checking the main program.

### 8.7.1 Module Registration

For each resolved module:

1. Create a type checker instance with the module's source.
2. Give it the public data types the module ITSELF imports, as its own import lists admit them (§8.3), taken from those modules' registrations, so that the module's signatures resolve in the module's own namespace (§2.10). Then run the registration pass (Pass 1) over the module's declarations. Modules are registered in dependency order, and each one once for the whole check, whichever file imports it.
3. Harvest the module's own registered declarations, excluding the built-ins its environment starts with. A declaration named like a built-in type is the module's own, and is harvested (§8.5.4). The data types it imports are in scope in its registration, and are not exported by it.
4. Filter to `public` declarations only.
5. Check that each name a selective import lists refers to a `public` function or data type (§8.3.2).
6. Inject the filtered declarations into the main program's type environment using `setdefault`, which never replaces a built-in. The main program's own declarations are registered after this (Pass 1), so local definitions shadow imports.

This is Pass 0 of type checking. Pass 1 registers the main program's declarations, and Pass 2 checks their bodies.

### 8.7.2 Type Environment Injection

After module registration, the main type environment contains:

- All built-in types and functions.
- All imported `public` functions (with their full signatures and contracts).
- All imported `public` data types, with their constructors.
- All locally declared types and functions (from Pass 1).

A name two imports both supply is the exception, in every one of those namespaces: it is refused (§8.5.2.2) and enters none of them, so a use of it resolves to nothing rather than to whichever supplier was injected first. That holds for a clashing function name (`E155`), a clashing data type name (`E156`) and a clashing constructor name (`E157`) independently: a type excluded for a clash takes its constructors with it, and a constructor name two differently-named types supply is excluded on its own while both types remain.

Local declarations always take priority over imported declarations because of the registration order: imports are injected first, then local registration overwrites any collisions.

### 8.7.3 Per-Module Dictionaries

The checker maintains per-module dictionaries of all declarations (both public and private) for two purposes:

- **Module-qualified call lookup**: a `ModuleCall` through an imported module's path looks the function up in that module's public dictionary. One through the file's own path (§8.5.3) reads the file's own top-level functions instead, private ones included.
- **Better error messages**: when a selective import names a private declaration, the checker reports "it is private" rather than "not found".

## 8.8 Cross-Module Verification

The contract verifier extends the same module registration pattern to make imported function contracts available during SMT verification.

### 8.8.1 Contract Availability

When the verifier encounters a call to an imported function:

- The function's **preconditions** are checked at the call site: the verifier must prove that the arguments satisfy the imported function's `requires()` clauses.
- The function's **postconditions** are assumed: the verifier uses the imported function's `ensures()` clauses as axioms when reasoning about the call result.

This is the standard modular verification approach: each module verifies its own function bodies, and callers rely on the declared contracts.

### 8.8.2 Example

Given an imported function:

<!-- vera:run fn="magnitude" args="3" stdout="3" -->
```vera
public fn magnitude(@Int -> @Int)
  requires(true)
  ensures(@Int.result >= 0)
  effects(pure)
{
  if @Int.0 < 0 then {
    0 - @Int.0
  } else {
    @Int.0
  }
}
```

A caller in another module can rely on `magnitude(x) >= 0`:

<!-- vera:run fn="non_negative" args="3" stdout="3" -->
```vera
import vera.math(magnitude);

public fn non_negative(@Int -> @Int)
  requires(true)
  ensures(@Int.result >= 0)
  effects(pure)
{
  magnitude(@Int.0)
}
```

The verifier proves `non_negative`'s postcondition by assuming `magnitude`'s postcondition (`@Int.result >= 0`).

## 8.9 Cross-Module Compilation

The code generator uses a **flattening** strategy: imported function bodies are compiled into the same WASM module as the importing program. This produces a single self-contained `.wasm` binary.

### 8.9.1 Compilation Process

1. **Linking**: the resolver pass (`vera/binding.py`) binds every call, type name and constructor in every file to the declaration it denotes in that file's namespace (§8.5), and names each declaration by a **link name** unique across the program: an entry-file or prelude declaration keeps its name; a module's function, data type or alias is `mod$<path>$<name>`, the module path's segments joined by `$`; a `where` helper is `<its parent's link name>$where$<name>`; a user constructor is `<its type's link name>$<Name>`. Every bound occurrence is rewritten to its target's link name, and `$` cannot occur in a Vera identifier, so no link name is a name the program writes, and two modules' same-named declarations are two names.

2. **Pass 0, module registration**: For each resolved module, register all function signatures and ADT layouts into the code generator's state, under their link names. A module's signatures are measured in the module's own namespace (its own declarations and the data types its own import lists admit, the same derivation the checker's registration reads, §8.7.1), so a function returning a data type its module imported has the same WebAssembly signature whichever file is the entry. Type aliases are **not** merged into the shared state: an alias is module-local (§8.4.1), so each module's aliases are captured in a per-module namespace, and that module's declarations compile and register against `{prelude aliases, module's own aliases}`, never against the importing program's. Harvested return-type expressions are canonicalised (alias references substituted) against the defining module's namespace before entering the shared registries. That same per-module namespace is what slot names, slot-reference keys and `State`/`Exn` cell families are rendered against (in the checker, the verifier and the code generator alike), so a declaration is named in the module that declared it, whichever phase is asking.

3. **Pass 2.5, imported function compilation**: After compiling local functions (Pass 2), compile all imported function bodies, both public and private, as internal WASM functions. Private helpers must be compiled because imported public functions may call them.

4. **Calls**: a module-qualified call (`vera.math::magnitude(x)`) is linked to a plain call of its target's link name (`mod$vera$math$magnitude(x)`), since the imported function exists in the same WASM module, and so is a bare call in any file, an imported module's body included: the binding was made in the namespace that writes the call (§8.5.2.1), so a same-named declaration elsewhere is a different name and is never called instead.  A generic's monomorphized clones are named under its link name the same way, so an importer's same-named generic and a module's compile to different functions.

### 8.9.2 Export Rules

Imported functions are **not** exported from the WASM module. Only the importing program's `public` functions are WASM exports, except one that leaves `State<T>` unhandled (Chapter 12, Section 12.3.3). An imported public function is internal to the compiled binary: it exists as a callable helper but is not externally visible.

### 8.9.3 Guard Rail

A call that resolves to no function is an error at type-check time: **E200** for a bare call, **E230** for a module-qualified call to a path that is neither a module this file imports nor the file's own (§8.5.3), **E233** for a function the named module does not declare. A bare call to a name two imports supply is refused at the import instead (**E155**, §8.5.2.2). A bare call to an operation of a user-declared ability has no function behind it either, and is refused at type-check time too (**E340**, §9.8).

The code generator keeps a guard rail for the same condition (**E624**), which a program compiled without being checked first reaches. After module registration populates the known-function set, the guard rail only flags truly unknown calls; imported functions are recognised as known.

If a function call cannot be resolved against either local definitions or imported modules, the guard rail reports:

```text
Error: Function 'foo' is not defined in this module and was not found in any imported module.
```

## 8.10 Complete Example

A complete multi-module example demonstrating all features:

**`vera/math.vera`**, a utility module:

<!-- vera:run fn="magnitude" args="3" stdout="3" -->
```vera
module vera.math;

public fn magnitude(@Int -> @Int)
  requires(true)
  ensures(@Int.result >= 0)
  effects(pure)
{
  if @Int.0 < 0 then {
    0 - @Int.0
  } else {
    @Int.0
  }
}

public fn larger(@Int, @Int -> @Int)
  requires(true)
  ensures(@Int.result >= @Int.0)
  ensures(@Int.result >= @Int.1)
  effects(pure)
{
  if @Int.0 >= @Int.1 then {
    @Int.0
  } else {
    @Int.1
  }
}
```

**`vera/collections.vera`**, generic data types:

```vera
module vera.collections;

public data List<T> {
  Nil,
  Cons(T, List<T>)
}

public data Maybe<T> {
  Nothing,
  Just(T)
}
```

**`modules.vera`**, the importing program:

<!-- vera:run fn="clamp_to_range" args="10 1 5" stdout="5" -->
```vera
module vera.examples.modules;

import vera.math(magnitude, larger);
import vera.collections(List, Maybe);

public fn clamp_to_range(@Int, @Int, @Int -> @Int)
  requires(@Int.1 <= @Int.0)
  ensures(@Int.result >= @Int.1)
  ensures(@Int.result <= @Int.0)
  effects(pure)
{
  if @Int.2 < @Int.1 then {
    @Int.1
  } else {
    if @Int.2 > @Int.0 then {
      @Int.0
    } else {
      @Int.2
    }
  }
}

public fn abs_max(@Int, @Int -> @Int)
  requires(true)
  ensures(@Int.result >= 0)
  effects(pure)
{
  magnitude(larger(@Int.0, @Int.1))
}

private fn helper(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Int.0 + 1
}
```

Running this program:

```bash
$ vera check examples/modules.vera
OK: examples/modules.vera

$ vera verify examples/modules.vera
OK: examples/modules.vera
Verification: 9 verified (Tier 1), 1 runtime checks (Tier 3)
Reconciliation: 1 of 1 runtime checks (Tier 3) found in the compiled module

$ vera run examples/modules.vera --fn abs_max -- -3 -5
3

$ vera run examples/modules.vera --fn clamp_to_range -- 10 1 5
5
```

## 8.11 Limitations

The module system has the following limitations, each tracked as a GitHub issue:

<!-- render_lists:begin limitations -->
| Limitation | Issue | Notes |
|-----------|-------|-------|
| No re-exports | [#127](https://github.com/aallan/vera/issues/127) | A module cannot re-export declarations imported from other modules |
| No package system | [#130](https://github.com/aallan/vera/issues/130) | Module resolution is file-system-only; no package manager or registry |
<!-- render_lists:end limitations -->
