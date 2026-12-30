"""Tests for vera.prelude — standard prelude injection."""

from __future__ import annotations

import re

from tests import pipeline
from vera import ast
from vera.prelude import in_library_namespace
from vera.prelude import inject_prelude, prelude_data_decls


def test_builtin_constructor_names_are_the_ones_two_stages_register() -> None:
    """`builtin_constructor_names` composes the prelude's declarations with
    the built-in types'.  The checker's environment and code generation's
    layouts each register constructors of their own, and between them hold
    every one: the environment lacks `Tuple`, which the checker types by
    name, and the layouts lack the types injected on demand.  A constructor
    in the library's namespace (`Decimal`'s, #1731) is one no program names,
    and is left out."""
    from vera.codegen.core import CodeGenerator
    from vera.environment import TypeEnv
    from vera.prelude import (
        builtin_constructor_names, in_library_namespace, reserved_type_names,
    )

    env = TypeEnv()
    generator = CodeGenerator(pipeline.typed())
    generator._register_builtin_adts()
    laid_out = {name for ctors in generator._adt_layouts.values() for name in ctors}
    named = {name for name in set(env.constructors) | laid_out
             if not in_library_namespace(name)}
    assert builtin_constructor_names() == named
    assert {c.parent_type for c in env.constructors.values()} <= reserved_type_names()


def test_the_markdown_types_are_declared_once() -> None:
    """`MdInline` and `MdBlock` are declared in `library/markdown.vera` and
    written nowhere else (#2102).  The checker's record is the one read off
    the declaration, constructor by constructor and field by field, and code
    generation holds no layout of its own before the declaration is
    registered."""
    from vera.codegen.core import CodeGenerator
    from vera.environment import TypeEnv
    from vera.prelude import library_adt_info, prelude_data_decls

    env = TypeEnv()
    generator = CodeGenerator(pipeline.typed())
    generator._register_builtin_adts()
    for name in ("MdInline", "MdBlock"):
        assert name in prelude_data_decls()
        assert env.data_types[name] == library_adt_info(name)
        for ctor in prelude_data_decls()[name].constructors:
            assert env.constructors[ctor.name] is (
                env.data_types[name].constructors[ctor.name])
        assert name not in generator._adt_layouts


#: One value of each Markdown constructor, and what the program below prints
#: for it: every field, so a field read at another's offset prints
#: something else.
_MD_VALUES = (
    ("inline", 'MdText("t1")', "text t1"),
    ("inline", 'MdCode("c1")', "code c1"),
    ("inline", 'MdEmph([MdText("e1")])', "emph 1 e1"),
    ("inline", 'MdStrong([MdText("s1"), MdText("s2")])', "strong 2 s1"),
    ("inline", 'MdLink([MdText("l1")], "u1")', "link 1 l1 u1"),
    ("inline", 'MdImage("alt1", "src1")', "image alt1 src1"),
    ("block", 'MdParagraph([MdText("p1")])', "paragraph 1 p1"),
    ("block", 'MdHeading(4, [MdText("h1"), MdText("h2")])', "heading 4 2 h1"),
    ("block", 'MdCodeBlock("vera", "x1")', "codeblock vera x1"),
    ("block", 'MdBlockQuote([MdParagraph([MdText("q1")])])', "quote 1 q1"),
    ("block", 'MdList(true, [[MdParagraph([MdText("i1")])], '
              '[MdParagraph([MdText("i2")])]])', "list true 2 i1"),
    ("block", "MdThematicBreak", "break"),
    ("block", 'MdTable([[[MdText("a1")], [MdText("b1")], [MdText("b2")]], '
              '[[MdText("a2")]]])', "table 2 3 a1"),
    ("block", 'MdDocument([MdParagraph([MdText("d1")]), MdThematicBreak])',
     "document 2 d1"),
)

_MD_READER = """\
private fn text(@Array<MdInline> -> @String)
  requires(array_length(@Array<MdInline>.0) > 0)
  ensures(true)
  effects(pure)
{
  match @Array<MdInline>.0[0] {
    MdText(@String) -> "\\(array_length(@Array<MdInline>.0)) \\(@String.0)",
    _ -> "not text"
  }
}

private fn paragraph(@Array<MdBlock> -> @String)
  requires(array_length(@Array<MdBlock>.0) > 0)
  ensures(true)
  effects(pure)
{
  match @Array<MdBlock>.0[0] {
    MdParagraph(@Array<MdInline>) -> match @Array<MdInline>.0[0] {
      MdText(@String) -> @String.0,
      _ -> "not text"
    },
    _ -> "not a paragraph"
  }
}

private fn inline(@MdInline -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @MdInline.0 {
    MdText(@String) -> "text \\(@String.0)",
    MdCode(@String) -> "code \\(@String.0)",
    MdEmph(@Array<MdInline>) -> "emph \\(text(@Array<MdInline>.0))",
    MdStrong(@Array<MdInline>) -> "strong \\(text(@Array<MdInline>.0))",
    MdLink(@Array<MdInline>, @String) ->
      "link \\(text(@Array<MdInline>.0)) \\(@String.0)",
    MdImage(@String, @String) -> "image \\(@String.1) \\(@String.0)"
  }
}

private fn block(@MdBlock -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @MdBlock.0 {
    MdParagraph(@Array<MdInline>) -> "paragraph \\(text(@Array<MdInline>.0))",
    MdHeading(@Nat, @Array<MdInline>) ->
      "heading \\(@Nat.0) \\(text(@Array<MdInline>.0))",
    MdCodeBlock(@String, @String) -> "codeblock \\(@String.1) \\(@String.0)",
    MdBlockQuote(@Array<MdBlock>) ->
      "quote \\(array_length(@Array<MdBlock>.0)) \\(paragraph(@Array<MdBlock>.0))",
    MdList(@Bool, @Array<Array<MdBlock>>) ->
      "list \\(@Bool.0) \\(array_length(@Array<Array<MdBlock>>.0)) \\(paragraph(@Array<Array<MdBlock>>.0[0]))",
    MdThematicBreak -> "break",
    MdTable(@Array<Array<Array<MdInline>>>) ->
      "table \\(array_length(@Array<Array<Array<MdInline>>>.0)) \\(array_length(@Array<Array<Array<MdInline>>>.0[0])) \\(cell(@Array<Array<Array<MdInline>>>.0[0][0]))",
    MdDocument(@Array<MdBlock>) ->
      "document \\(array_length(@Array<MdBlock>.0)) \\(paragraph(@Array<MdBlock>.0))"
  }
}

private fn cell(@Array<MdInline> -> @String)
  requires(array_length(@Array<MdInline>.0) > 0)
  ensures(true)
  effects(pure)
{
  match @Array<MdInline>.0[0] {
    MdText(@String) -> @String.0,
    _ -> "not text"
  }
}
"""


def test_every_markdown_constructor_is_built_and_matched() -> None:
    """A value of each of the 14 constructors is built, matched in one
    `match` over its type and printed field by field.  The corpus names few
    of them, so no corpus program holds the others' layouts."""
    prints = ";\n".join(
        f'  IO.print(string_concat({reader}({value}), "\\n"))'
        for reader, value, _printed in _MD_VALUES)
    source = (_MD_READER + "\npublic fn main(@Unit -> @Unit)\n"
              "  requires(true)\n  ensures(true)\n  effects(<IO>)\n"
              f"{{\n{prints}\n}}\n")
    ran = pipeline.run(source)
    assert ran.stdout == "".join(
        f"{printed}\n" for _reader, _value, printed in _MD_VALUES)
    built = [re.match(r"\w+", value).group()  # type: ignore[union-attr]
             for _reader, value, _printed in _MD_VALUES]
    assert built == [
        ctor.name for name in ("MdInline", "MdBlock")
        for ctor in prelude_data_decls()[name].constructors]


def _make_program(src: str) -> ast.Program:
    return pipeline.parse(src).program


def _fn_names(prog: ast.Program) -> set[str]:
    return {
        tld.decl.name
        for tld in prog.declarations
        if isinstance(tld.decl, ast.FnDecl)
    }


def _data_names(prog: ast.Program) -> set[str]:
    return {
        tld.decl.name
        for tld in prog.declarations
        if isinstance(tld.decl, ast.DataDecl)
    }


def _alias_names(prog: ast.Program) -> set[str]:
    return {
        tld.decl.name
        for tld in prog.declarations
        if isinstance(tld.decl, ast.TypeAliasDecl)
    }


# Prelude ADT names injected by default
_PRELUDE_DATA_NAMES = {"Option", "Result", "Ordering", "UrlParts"}

# Prelude combinator function names
_OPTION_FN_NAMES = {"option_unwrap_or", "option_map", "option_and_then"}
_RESULT_FN_NAMES = {"result_unwrap_or", "result_map"}
# ``array_map``, ``array_filter``, and ``array_fold`` are all
# emitted as iterative WASM by codegen (#480); none of them have
# prelude-injected recursive implementations.  The set is empty but
# kept around so adding a future array helper that DOES need prelude
# injection is a one-line change.
_ARRAY_FN_NAMES: set[str] = set()


class TestPreludeADTs:
    """Tests for unconditional ADT injection."""

    def test_prelude_injects_all_adts(self) -> None:
        """Option, Result, Ordering, UrlParts injected without user defs."""
        prog = _make_program(
            "public fn main(@Unit -> @Int)\n"
            "  requires(true) ensures(true) effects(pure)\n"
            "{ 0 }\n"
        )
        inject_prelude(prog)
        names = _data_names(prog)
        assert _PRELUDE_DATA_NAMES.issubset(names)

class TestPreludeCombinators:
    """Tests for combinator injection."""

    def test_option_combinators_injected(self) -> None:
        """Option combinators injected without user Option definition."""
        prog = _make_program(
            "public fn main(@Unit -> @Int)\n"
            "  requires(true) ensures(true) effects(pure)\n"
            "{ 0 }\n"
        )
        inject_prelude(prog)
        names = _fn_names(prog)
        assert _OPTION_FN_NAMES.issubset(names)

    def test_result_combinators_injected(self) -> None:
        """Result combinators injected without user Result definition."""
        prog = _make_program(
            "public fn main(@Unit -> @Int)\n"
            "  requires(true) ensures(true) effects(pure)\n"
            "{ 0 }\n"
        )
        inject_prelude(prog)
        names = _fn_names(prog)
        assert _RESULT_FN_NAMES.issubset(names)

    def test_array_operations_not_injected(self) -> None:
        """No array combinators injected as prelude functions.

        All three combinators (``array_map``, ``array_filter``,
        ``array_fold``) are emitted as iterative WASM by codegen
        (#480).  The explicit absence assertions guard against
        accidental re-injection — especially ``*_go`` helpers that
        used to be paired with each recursive implementation.
        """
        prog = _make_program(
            "public fn main(@Unit -> @Int)\n"
            "  requires(true) ensures(true) effects(pure)\n"
            "{ 0 }\n"
        )
        inject_prelude(prog)
        names = _fn_names(prog)
        for forbidden in (
            "array_map", "array_map_go",
            "array_filter", "array_filter_go",
            "array_fold", "array_fold_go",
        ):
            assert forbidden not in names, (
                f"{forbidden} should not be prelude-injected — it's "
                f"emitted as iterative WASM by codegen (#480)."
            )

    def test_combinators_with_user_option(self) -> None:
        """Option combinators still injected when user defines standard Option."""
        prog = _make_program(
            "public data Option<T> { None, Some(T) }\n"
            "public fn main(@Unit -> @Int)\n"
            "  requires(true) ensures(true) effects(pure)\n"
            "{ 0 }\n"
        )
        inject_prelude(prog)
        names = _fn_names(prog)
        assert _OPTION_FN_NAMES.issubset(names)

class TestPreludeShadowing:
    """Tests for user-defined function shadowing."""

    def test_user_fn_shadows_combinator(self) -> None:
        """User-defined option_map is not overwritten."""
        prog = _make_program(
            "public data Option<T> { None, Some(T) }\n"
            "public fn option_map(@Unit -> @Int)\n"
            "  requires(true) ensures(true) effects(pure)\n"
            "{ 0 }\n"
        )
        inject_prelude(prog)
        user_fns = [
            tld.decl
            for tld in prog.declarations
            if isinstance(tld.decl, ast.FnDecl)
            and tld.decl.name == "option_map"
        ]
        assert len(user_fns) >= 1
        # Exactly one user-defined (no forall_vars), rest are prelude
        assert sum(1 for fn in user_fns if fn.forall_vars is None) == 1
        for fn in user_fns:
            if fn.forall_vars is not None:
                assert fn.forall_vars  # prelude version has forall_vars


class TestPreludeTypeAliases:
    """Tests for type alias injection."""

    def test_option_aliases_injected(self) -> None:
        """The Option combinators' aliases arrive with the combinators."""
        prog = _make_program(
            "public fn main(@Unit -> @Int)\n"
            "  requires(true) ensures(true) effects(pure)\n"
            "{ 0 }\n"
        )
        inject_prelude(prog)
        names = _alias_names(prog)
        assert "VeraOptionMapFn" in names
        assert "VeraOptionBindFn" in names

    def test_result_alias_injected(self) -> None:
        """VeraResultMapFn injected with Result combinators."""
        prog = _make_program(
            "public fn main(@Unit -> @Int)\n"
            "  requires(true) ensures(true) effects(pure)\n"
            "{ 0 }\n"
        )
        inject_prelude(prog)
        names = _alias_names(prog)
        assert "VeraResultMapFn" in names

    def test_array_aliases_injected(self) -> None:
        """Array type aliases always injected."""
        prog = _make_program(
            "public fn main(@Unit -> @Int)\n"
            "  requires(true) ensures(true) effects(pure)\n"
            "{ 0 }\n"
        )
        inject_prelude(prog)
        names = _alias_names(prog)
        assert "VeraArrayMapFn" in names
        assert "VeraArrayFilterFn" in names
        assert "VeraArrayFoldFn" in names

    def test_no_alias_is_injected_under_a_user_facing_name(self) -> None:
        """#1221: the injected alias namespace is reserved, entirely.

        ``inject_prelude`` runs at codegen and at the verifier's mono
        discovery, never at the checker, so every name it injects is a
        name codegen resolves and the checker leaves opaque.  Keeping
        the whole set inside the namespace E154 reserves is what makes
        that asymmetry unobservable: no spelling a user program can
        contain resolves on one side only.
        """
        prog = _make_program(
            "public fn main(@Unit -> @Int)\n"
            "  requires(true) ensures(true) effects(pure)\n"
            "{ 0 }\n"
        )
        inject_prelude(prog)
        unreserved = sorted(
            name for name in _alias_names(prog)
            if not in_library_namespace(name)
        )
        assert not unreserved, (
            f"prelude aliases outside the reserved namespace: {unreserved}"
        )


def test_the_reserved_regex_actually_discriminates() -> None:
    """The two negative assertions either side of this are evidence only
    if the regex discriminates (PR #1283 review).

    Both state their property as "the set of names the regex does NOT match
    is empty".  A regex broadened to match every identifier empties that set
    without reserving anything, and both tests go green while E154's gate
    reserves nothing at all — the vacuous-pass shape this file exists to
    prevent one level up.  Pinned in the file that depends on it, since the
    regex is imported here rather than restated.
    """
    assert in_library_namespace("VeraOptionMapFn")
    assert not in_library_namespace("OptionMapFn")
    assert not in_library_namespace("Int")
    # The anchoring and the uppercase/digit requirement, which are what
    # keep ordinary words and user spellings out of the namespace.
    assert not in_library_namespace("Veranda")
    assert not in_library_namespace("Vera_thing")
    assert not in_library_namespace("Vera")
    assert not in_library_namespace("MyVeraThing")
    # The function-name form (#1731): exactly `vera_`.
    assert in_library_namespace("vera_json_cell")
    assert not in_library_namespace("vera")
    assert not in_library_namespace("veranda_count")


class TestPreludeInternalAliases:
    """#1184/#1221: the combinators resolve through reserved names."""

    def test_every_declared_alias_name_is_reserved(self) -> None:
        """The structural statement of the fix, as a drift guard.

        A prelude alias outside the reserved namespace is re-typable by
        any user or module declaration of that name — silently, and
        differently in the main-file and module namespaces (#1184) —
        and, being resolved by codegen while the checker leaves it
        opaque, partitions a function's parameters differently on the
        two sides (#1221).  Checked against the CHECKER's own reserved
        regex, not a second spelling of the rule, so adding an alias
        the gate would not cover fails here.
        """
        from vera import prelude

        declared = {
            name
            for block in map(prelude.library_source, prelude.LIBRARY_FILES)
            for name in re.findall(
                r"^type\s+([A-Za-z_][A-Za-z0-9_]*)", block, re.MULTILINE,
            )
        }
        assert declared, "no prelude alias blocks found — guard is inert"
        unreserved = sorted(
            name for name in declared
            if not in_library_namespace(name)
        )
        assert not unreserved, (
            f"prelude alias declarations a user program may spell: "
            f"{unreserved}"
        )

    def test_no_combinator_spells_an_unreserved_alias(self) -> None:
        """The bodies' half: every closure parameter names a reserved alias.

        A combinator that reaches for the unprefixed spelling of one of
        its aliases resolves through a name the prelude no longer
        declares — silently, to whatever a user program happens to have
        declared under it.
        """
        from vera import prelude

        unprefixed = {
            name.removeprefix("Vera")
            for block in map(prelude.library_source, prelude.LIBRARY_FILES)
            for name in re.findall(
                r"^type\s+([A-Za-z_][A-Za-z0-9_]*)", block, re.MULTILINE,
            )
        }
        assert unprefixed, "no prelude alias blocks found — guard is inert"
        for block_name in prelude.LIBRARY_FILES:
            block = prelude.library_source(block_name)
            for name in unprefixed:
                assert not re.search(rf"(?<!Vera)\b{name}\b", block), (
                    f"{block_name} resolves through {name!r}, which the "
                    f"prelude does not declare; use the reserved "
                    f"Vera{name} (#1184/#1221)"
                )

    def test_reserved_aliases_injected_even_when_user_takes_the_name(
        self,
    ) -> None:
        """A user alias may take the unprefixed name; nothing follows.

        This is the injection-side half of the fix: the user's
        ``OptionMapFn`` is an ordinary alias of theirs, and
        ``option_map`` keeps a resolvable parameter type regardless.
        """
        prog = _make_program(
            "type OptionMapFn = Int;\n"
            "public fn main(@Unit -> @Int)\n"
            "  requires(true) ensures(true) effects(pure)\n"
            "{ 0 }\n"
        )
        inject_prelude(prog)
        aliases = {
            tld.decl.name: tld.decl
            for tld in prog.declarations
            if isinstance(tld.decl, ast.TypeAliasDecl)
        }
        assert "VeraOptionMapFn" in aliases
        assert "VeraOptionBindFn" in aliases
        assert "VeraResultMapFn" in aliases
        # The combinators spell the twins at arity 2, so the parsed
        # declarations must carry the derived parameter list (PR #1191
        # review): a twin arriving with type_params None would break
        # resolution while presence checks stay green.
        assert aliases["VeraOptionMapFn"].type_params == ("VeraA", "VeraB")
        assert aliases["VeraOptionBindFn"].type_params == ("VeraA", "VeraB")
        assert aliases["VeraResultMapFn"].type_params == ("VeraA", "VeraB")
        # The user's own declaration is the only OptionMapFn left.
        user_decls = [
            tld.decl
            for tld in prog.declarations
            if isinstance(tld.decl, ast.TypeAliasDecl)
            and tld.decl.name == "OptionMapFn"
        ]
        assert len(user_decls) == 1
        assert user_decls[0].type_params is None


class TestPreludeEndToEnd:
    """End-to-end tests verifying combinators compile and run."""

    def test_option_unwrap_or_some(self) -> None:
        """option_unwrap_or(Some(42), 0) returns 42."""
        from tests.test_codegen_closures import _run
        src = """\
public fn test(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  option_unwrap_or(Some(42), 0)
}
"""
        assert _run(src, "test") == 42

    def test_option_map_some(self) -> None:
        """option_map(Some(10), +1) returns Some(11)."""
        from tests.test_codegen_closures import _run
        src = """\
public fn test(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  option_unwrap_or(
    option_map(Some(10), fn(@Int -> @Int) effects(pure) { @Int.0 + 1 }),
    0
  )
}
"""
        assert _run(src, "test") == 11

    def test_option_and_then_some(self) -> None:
        """option_and_then(Some(5), *2) returns Some(10)."""
        from tests.test_codegen_closures import _run
        src = """\
public fn test(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  option_unwrap_or(
    option_and_then(Some(5), fn(@Int -> @Option<Int>) effects(pure) {
      Some(@Int.0 * 2)
    }),
    0
  )
}
"""
        assert _run(src, "test") == 10

    def test_result_unwrap_or_ok(self) -> None:
        """result_unwrap_or(Ok(77), 0) returns 77."""
        from tests.test_codegen_closures import _run
        src = """\
public fn test(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  result_unwrap_or(Ok(77), 0)
}
"""
        assert _run(src, "test") == 77

    def test_result_map_ok(self) -> None:
        """result_map(Ok(100), -1) returns Ok(99)."""
        from tests.test_codegen_closures import _run
        src = """\
public fn test(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  result_unwrap_or(
    result_map(Ok(100), fn(@Int -> @Int) effects(pure) { @Int.0 - 1 }),
    0
  )
}
"""
        assert _run(src, "test") == 99

    def test_no_boilerplate_option(self) -> None:
        """Option pattern matching works without local data definition."""
        from tests.test_codegen_closures import _run
        src = """\
public fn test(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  match Some(42) {
    Some(@Int) -> @Int.0,
    None -> 0
  }
}
"""
        assert _run(src, "test") == 42

    def test_no_boilerplate_result(self) -> None:
        """Result pattern matching works without local data definition."""
        from tests.test_codegen_closures import _run
        src = """\
public fn test(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  match Ok(99) {
    Ok(@Int) -> @Int.0,
    Err(@String) -> 0
  }
}
"""
        assert _run(src, "test") == 99

    def test_no_boilerplate_combinators(self) -> None:
        """Combinators work without local data definitions."""
        from tests.test_codegen_closures import _run
        src = """\
public fn test(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  option_unwrap_or(Some(7), 0) + result_unwrap_or(Ok(3), 0)
}
"""
        assert _run(src, "test") == 10
