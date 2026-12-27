"""Tests for #851 — prelude combinator skip-warnings (E602/E600).

Two defects pinned here:

1. **Noise** — every compile of a program that pulls in the prelude
   used to emit five `[E602]`/`[E604]` warnings about the generic
   Option/Result combinators (``option_unwrap_or``, ``option_map``,
   ``option_and_then``, ``result_unwrap_or``, ``result_map``) being
   skipped, even when the program never referenced them.  A library
   function the program does not reach is now not compiled at all
   (`TypedProgram.library`), so it has nothing to warn of.

2. **Misattribution** — prelude-injected declarations carry spans from
   the synthetic prelude source buffer, and the diagnostic renderer
   used to resolve those line numbers against the *user's* file
   (quoting unrelated user source under a caret, or nothing when out
   of range).  Post-fix, prelude-origin diagnostics carry the
   synthetic file ``<prelude>`` and quote the prelude buffer's own
   source line, so no diagnostic can ever render user source for
   prelude code.

User-origin unsupported functions keep warning exactly as before,
with correct user-file locations (negative control below).
"""

from __future__ import annotations

from tests import pipeline

import json
from pathlib import Path

import pytest

from vera import ast
from vera.cli import cmd_compile
from vera.prelude import PRELUDE_FILE, reserved_type_names

from tests.codegen_helpers import _compile, _compile_example, _compile_ok


# A minimal program that touches nothing from the prelude.
_MINIMAL_SRC = """\
public fn main(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  42
}
"""

# All five prelude Option/Result combinators that codegen skips at the
# template level (forall params / nested binding patterns).
_SKIPPED_PRELUDE_FNS = (
    "option_unwrap_or",
    "option_map",
    "option_and_then",
    "result_unwrap_or",
    "result_map",
)


def _warnings_for(result, fn_name: str):
    """Skip-warnings (E600/E601/E602) naming ``fn_name``."""
    return [
        d for d in result.diagnostics
        if d.severity == "warning"
        and d.error_code in {"E600", "E601", "E602"}
        and d.description.startswith(f"Function '{fn_name}' ")
    ]


class TestUnreferencedPreludeWarningsSuppressed:
    """#851 defect 1 — no skip-warning noise for prelude functions the
    program never references."""

    def test_minimal_program_compiles_with_zero_warnings(self) -> None:
        """The headline regression: a minimal program that never touches
        Option/Result compiles with ZERO warnings.

        Pre-#851 this emitted five E602/E604 warnings about the unused
        prelude combinators on every single compile.
        """
        result = _compile_ok(_MINIMAL_SRC)
        warnings = [d for d in result.diagnostics if d.severity == "warning"]
        assert not warnings, (
            f"Expected zero warnings compiling a minimal program; got: "
            f"{[(d.error_code, d.description) for d in warnings]}"
        )

    def test_cli_compile_json_zero_warnings(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """`vera compile --json` on a minimal program reports an empty
        warnings array (the machine-readable half of the headline)."""
        src_path = tmp_path / "minimal.vera"
        src_path.write_text(_MINIMAL_SRC, encoding="utf-8")
        rc = cmd_compile(str(src_path), as_json=True)
        assert rc == 0
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is True
        assert data["warnings"] == [], (
            f"Expected empty warnings in --json output; got: "
            f"{data['warnings']}"
        )

    def test_program_calling_option_map_compiles_clean(self) -> None:
        """A program that successfully calls ``option_map`` (mono clone
        compiles) sees no warnings at all: the called combinator's
        template warning is suppressed by the #604 mono-compiled pass,
        and the four uncalled combinators are not in the module."""
        result = _compile_example("closures.vera")
        warnings = [d for d in result.diagnostics if d.severity == "warning"]
        assert not warnings, (
            f"Expected zero warnings for closures.vera; got: "
            f"{[(d.error_code, d.description) for d in warnings]}"
        )


# A user forall-generic fn that references option_map but is never
# called: the mono collector only scans non-generic bodies, so
# option_map is referenced but never instantiated, and its template
# E602 skip-warning legitimately survives.  ``helper`` itself has a
# bare @T param, so it draws its own (user-origin) E600 warning.
_REFERENCED_NOT_INSTANTIATED_SRC = """\
private forall<T> fn helper(@T, @Option<Int> -> @Option<Int>)
  requires(true)
  ensures(true)
  effects(pure)
{
  option_map(@Option<Int>.0, fn(@Int -> @Int) effects(pure) { @Int.0 + 1 })
}

public fn main(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  42
}
"""


class TestReferencedPreludeWarningAttribution:
    """#851 defect 2 — a diagnostic about library code is attributed to
    the synthetic ``<prelude>`` origin, never to the user's file.

    A library function the program does not reach is not compiled at all
    (`TypedProgram.library`, spec section 9.1.2), so the old probe, a
    combinator referenced only from a generic nobody instantiates, now
    draws no warning; the attribution is probed on a reached library
    function's own nodes instead."""

    def test_referenced_but_not_instantiated_fn_is_not_compiled(self) -> None:
        """A combinator named only in a generic nobody instantiates has no
        instance, so the module holds no copy of it and it warns of
        nothing; the generic itself still draws its user-origin E600."""
        result = _compile(_REFERENCED_NOT_INSTANTIATED_SRC)
        for name in _SKIPPED_PRELUDE_FNS:
            assert not _warnings_for(result, name), name
        assert "$:option_map" not in result.wat
        assert _warnings_for(result, "helper")

    @staticmethod
    def _prelude_diagnostic(src: str, fn_name: str) -> object:
        """A warning raised on the first node of library function
        *fn_name*'s body, as code generation raises one while compiling it."""
        compiled = pipeline.compile(src, file="test.vera")
        gen = compiled.generator
        assert gen is not None
        typed = compiled.checked.typed
        [decl] = [tld.decl for tld in typed.prelude
                  if isinstance(tld.decl, ast.FnDecl)
                  and tld.decl.name == fn_name]
        gen._in_prelude_fn = True
        gen._compiling_fn_key = fn_name
        gen._warning(decl.body, f"Function '{fn_name}' probe",
                     error_code="E602")
        return gen.diagnostics[-1]

    def test_prelude_warning_carries_prelude_origin(self) -> None:
        """A warning on a library body cites ``<prelude>``, not the user's
        file, quotes the library's own line, and never a user line."""
        diag = self._prelude_diagnostic(_JSON_GET_STRING_SRC,
                                        "json_get_string")
        assert diag.location.file == PRELUDE_FILE
        user_lines = {ln for ln in _JSON_GET_STRING_SRC.splitlines() if ln}
        assert diag.source_line not in user_lines
        assert diag.source_line.strip() and diag.source_line.strip() in {
            ln.strip() for ln in typed_prelude_source(_JSON_GET_STRING_SRC)}

    def test_prelude_origin_in_json_dict(self) -> None:
        """The JSON path (`to_dict`) carries the synthetic file too."""
        diag = self._prelude_diagnostic(_JSON_GET_STRING_SRC,
                                        "json_get_string")
        location = diag.to_dict()["location"]
        assert isinstance(location, dict)
        assert location.get("file") == PRELUDE_FILE

    def test_reachability_is_transitive(self) -> None:
        """The module holds what the program reaches, through library
        bodies: a call to ``json_get_string`` holds its callees
        ``json_get`` and ``json_as_string`` too, and no Option or Result
        combinator, and no other Json function."""
        typed = pipeline.typed(_JSON_GET_STRING_SRC, file="test.vera")
        assert typed.library == {"json_get_string", "json_get",
                                 "json_as_string"}


def typed_prelude_source(src: str) -> list[str]:
    """The lines of the prelude buffer *src* is compiled with."""
    return pipeline.typed(src, file="test.vera").linked.prelude_source \
        .splitlines()


_JSON_GET_STRING_SRC = """\
private fn get_name(@Json -> @Option<String>)
  requires(true)
  ensures(true)
  effects(pure)
{
  json_get_string(@Json.0, "name")
}

public fn main(@Unit -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  42
}
"""


class TestUserFunctionWarnings:
    """Negative control: a user function keeps its user-origin warning."""

    def test_user_unsupported_fn_warns_with_user_location(self) -> None:
        """Negative control: a USER function skipped by codegen keeps
        warning exactly as before, attributed to the user's file with
        the user's own source line quoted."""
        result = _compile(_REFERENCED_NOT_INSTANTIATED_SRC)
        [diag] = _warnings_for(result, "helper")
        assert diag.location.file != PRELUDE_FILE
        assert diag.location.file and diag.location.file.endswith(".vera")
        assert diag.location.line == 1, (
            f"Expected the helper E600 to cite line 1 of the user "
            f"file; got line {diag.location.line}"
        )
        assert "fn helper" in diag.source_line, (
            f"Expected the user's own declaration line to be quoted; "
            f"got {diag.source_line!r}"
        )


def _arguments_refused(name: str, declaration: str = "") -> list[tuple[str, str]]:
    """The fix and the rationale of each E135 for ``@<name><Int>``."""
    checked = pipeline.check(
        f"{declaration}private fn f(@{name}<Int> -> @Int)\n"
        "  requires(true)\n  ensures(true)\n  effects(pure)\n{\n  1\n}\n")
    return [(d.fix, d.rationale) for d in checked.diagnostics
            if d.error_code == "E135"]


def test_repro_type_arguments_on_a_type_every_program_has() -> None:
    """`Decimal<Int>` was called the program's own declaration, with the
    advice to rename it: no declaration can take the name (E158), so the
    one thing to do is to write the type without arguments."""
    refused = {name: _arguments_refused(name)
               for name in sorted(reserved_type_names())}
    none_taken = {name for name, found in refused.items() if found}
    assert none_taken >= {"Decimal", "HtmlNode", "Json", "MdBlock",
                          "MdInline", "Ordering", "Request", "Response",
                          "UrlParts"}
    for name in none_taken:
        ((fix, rationale),) = refused[name]
        assert fix == f"Write '{name}' with no type arguments."
        assert rationale == (
            f"'{name}' is a type every program has, and it takes no type "
            f"arguments, so there is nothing for the type arguments written "
            f"here to stand for.")


def test_type_arguments_on_a_type_the_program_declares() -> None:
    ((fix, rationale),) = _arguments_refused(
        "Mine", "private data Mine {\n  MkMine(Int)\n}\n\n")
    assert fix == ("Write 'Mine' with no type arguments, or give its "
                   "declaration a type parameter for each.")
    assert rationale.startswith(
        "The declaration of 'Mine' writes no type parameters after its name")
