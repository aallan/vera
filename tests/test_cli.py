"""Tests for vera.cli — command-line interface."""

from __future__ import annotations

from tests import pipeline

import json
import subprocess
import sys
from pathlib import Path

import pytest

from vera.cli import _render_cell, cmd_ast, cmd_builtins, cmd_check, cmd_compile, cmd_effects, cmd_errors, cmd_fmt, cmd_parse, cmd_run, cmd_test, cmd_verify, cmd_version
from vera.environment import TypeEnv
from vera.errors import ERROR_CODES

EXAMPLES_DIR = Path(__file__).parent.parent / "examples"
INCREMENT = str(EXAMPLES_DIR / "increment.vera")
FACTORIAL = str(EXAMPLES_DIR / "factorial.vera")
MUTUAL_RECURSION = str(EXAMPLES_DIR / "mutual_recursion.vera")
CLOSURES = str(EXAMPLES_DIR / "closures.vera")
HELLO_WORLD = str(EXAMPLES_DIR / "hello_world.vera")
SAFE_DIVIDE = str(EXAMPLES_DIR / "safe_divide.vera")
ABS_VALUE = str(EXAMPLES_DIR / "absolute_value.vera")


# =====================================================================
# USAGE help text — completeness (drift guard)
# =====================================================================


def test_usage_lists_every_dispatched_command() -> None:
    """Every ``cmd_<name>`` handler must appear as a command row in ``USAGE``.

    #305 regression: ``vera serve`` (``cmd_serve``) shipped fully dispatched
    but absent from the ``USAGE`` constant, so ``vera`` with no args never
    listed it — the module header docstring had it, but ``USAGE`` (the text
    actually printed) had drifted.  This guards the class: a new
    ``cmd_<name>`` handler forces a matching ``Commands:`` row.

    Anchored on the command ROW (leading whitespace + the name as a word),
    NOT a bare substring: the ``--world server`` row's description contains
    "wasmtime serve", which a naive ``"serve" in USAGE`` would false-pass on.
    """
    import re

    import vera.cli as cli

    handlers = {
        name[len("cmd_"):]
        for name in dir(cli)
        if name.startswith("cmd_") and callable(getattr(cli, name))
    }
    # `typecheck` is a documented alias of `check` (no `cmd_typecheck`); it is
    # listed in USAGE directly and needs no handler of its own.
    usage_lines = cli.USAGE.splitlines()

    def _listed(cmd: str) -> bool:
        return any(re.match(rf"\s+{re.escape(cmd)}\b", ln) for ln in usage_lines)

    missing = sorted(c for c in handlers if not _listed(c))
    assert not missing, (
        f"commands dispatched but absent from the USAGE help text: {missing}. "
        "Add a Commands: row for each (and keep the module header docstring "
        "in sync)."
    )


# =====================================================================
# Helpers
# =====================================================================


# Shared by test_warning_only_source and test_json_with_warnings.
# A warnings-only program: an unreachable arm after a catch-all is E310, a
# warning whose program compiles and runs.  An unresolved call served here
# until #1513 made it the error it is (code generation has no body to call).
_WARNING_ONLY_SRC = """\
public fn main(@Unit -> @Int)
  requires(true) ensures(true) effects(pure)
{
  match 3 {
    _ -> 1,
    3 -> 2
  }
}
"""


def _bad_vera(tmp_path: Path, content: str) -> str:
    """Write a bad .vera file and return its path.

    Uses ``encoding="utf-8"`` explicitly so Windows runs don't fall
    back to cp1252.  CLAUDE.md (Cross-platform pitfalls) flags this
    as a required convention for test fixtures: Vera sources can
    contain UTF-8 sequences (string literals, conformance fixtures)
    and the default text-mode encoding on Windows would corrupt them.
    """
    p = tmp_path / "bad.vera"
    p.write_text(content, encoding="utf-8")
    return str(p)


def _type_error_source() -> str:
    """A .vera program that parses but fails type-checking."""
    return """\
private fn bad(@Int -> @Bool)
  requires(true) ensures(true) effects(pure)
{ @Int.0 }
"""


def _syntax_error_source() -> str:
    """A .vera program that fails to parse."""
    return "fn broken(@@@ -> ???) {{"


# =====================================================================
# cmd_errors / cmd_builtins / cmd_effects — introspection (#539)
# =====================================================================


class TestCmdErrors:
    def test_json_envelope(self, capsys: pytest.CaptureFixture[str]) -> None:
        rc = cmd_errors(as_json=True)
        assert rc == 0
        data = json.loads(capsys.readouterr().out)
        assert data["schema"] == "vera-errors/1"
        assert len(data["items"]) == len(ERROR_CODES)

    def test_text_default(self, capsys: pytest.CaptureFixture[str]) -> None:
        rc = cmd_errors()
        assert rc == 0
        out = capsys.readouterr().out
        assert "E001" in out
        assert "Missing contract block" in out
        # Structural: code, phase and title co-locate on the one E001 row.
        e001_line = next(line for line in out.splitlines() if line.startswith("E001"))
        assert "parse" in e001_line and "Missing contract block" in e001_line


class TestMainErrors:
    def test_dispatch_errors_json(self) -> None:
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "errors", "--json"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0
        data = json.loads(result.stdout)
        assert data["schema"] == "vera-errors/1"
        assert len(data["items"]) == len(ERROR_CODES)

    def test_dispatch_errors_text(self) -> None:
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "errors"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0
        assert "E526" in result.stdout


def _nameable_functions() -> set[str]:
    """The environment's functions a program can call by name: every one
    but those in the library's reserved namespace (#1731), which
    ``vera builtins`` does not list."""
    from vera.prelude import in_library_namespace
    return {name for name in TypeEnv().functions
            if not in_library_namespace(name)}


class TestCmdBuiltins:
    def test_json_envelope(self, capsys: pytest.CaptureFixture[str]) -> None:
        rc = cmd_builtins(as_json=True)
        assert rc == 0
        data = json.loads(capsys.readouterr().out)
        assert data["schema"] == "vera-builtins/1"
        assert len(data["items"]) == len(_nameable_functions())

    def test_text_default(self, capsys: pytest.CaptureFixture[str]) -> None:
        rc = cmd_builtins()
        assert rc == 0
        assert "string_length" in capsys.readouterr().out


class TestMainBuiltins:
    def test_dispatch_builtins_json(self) -> None:
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "builtins", "--json"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0
        data = json.loads(result.stdout)
        assert data["schema"] == "vera-builtins/1"
        assert len(data["items"]) == len(_nameable_functions())


class TestCmdEffects:
    def test_json_envelope(self, capsys: pytest.CaptureFixture[str]) -> None:
        rc = cmd_effects(as_json=True)
        assert rc == 0
        data = json.loads(capsys.readouterr().out)
        assert data["schema"] == "vera-effects/1"
        env = TypeEnv()
        # Identity, not just arity: pin the exact (name, kind) set against both
        # registries.  A count-only assertion stays green if an effect is
        # dropped and an ability added, or if a name is emitted under the wrong
        # `kind` — and `kind` is what a consumer discriminates on.
        expected = {(n, "effect") for n in env.effects} | {
            (n, "ability") for n in env.abilities
        }
        assert {(i["name"], i["kind"]) for i in data["items"]} == expected
        assert len(data["items"]) == len(expected)  # no duplicate rows

    def test_text_default(self, capsys: pytest.CaptureFixture[str]) -> None:
        rc = cmd_effects()
        assert rc == 0
        out = capsys.readouterr().out
        assert "IO" in out
        assert "print" in out  # ops are rendered, not just names
        # Structural: the IO row co-locates its kind and (comma-joined) ops.
        io_line = next(line for line in out.splitlines() if line.startswith("IO"))
        assert "effect" in io_line and "print" in io_line and ", " in io_line


class TestMainEffects:
    def test_dispatch_effects_json(self) -> None:
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "effects", "--json"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0
        data = json.loads(result.stdout)
        assert data["schema"] == "vera-effects/1"
        assert any(i["name"] == "IO" and i["kind"] == "effect" for i in data["items"])
        assert any(i["name"] == "Eq" and i["kind"] == "ability" for i in data["items"])


class TestRenderCell:
    def test_list_comma_joined(self) -> None:
        assert _render_cell(["get", "post"]) == "get, post"

    def test_empty_list(self) -> None:
        assert _render_cell([]) == ""

    def test_scalar_str(self) -> None:
        assert _render_cell("x") == "x"
        assert _render_cell(42) == "42"


# =====================================================================
# cmd_parse
# =====================================================================


class TestCmdParse:
    def test_valid_file(self, capsys: pytest.CaptureFixture[str]) -> None:
        rc = cmd_parse(INCREMENT)
        assert rc == 0
        out = capsys.readouterr().out
        assert len(out) > 0

    def test_missing_file(self, capsys: pytest.CaptureFixture[str]) -> None:
        rc = cmd_parse("/nonexistent/file.vera")
        assert rc == 1
        err = capsys.readouterr().err
        assert "file not found" in err

    def test_syntax_error(
        self,
        tmp_path: Path,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        path = _bad_vera(tmp_path, _syntax_error_source())
        rc = cmd_parse(path)
        assert rc == 1
        err = capsys.readouterr().err
        assert len(err) > 0


# =====================================================================
# cmd_check
# =====================================================================


class TestCmdCheck:
    _INVALID_ESCAPE_SRC = (
        "public fn main(-> @Int)\n"
        "  requires(true)\n"
        "  ensures(true)\n"
        "  effects(<IO>)\n"
        "{\n"
        '  IO.print("bad \\q escape");\n'
        "  0\n"
        "}\n"
    )

    def test_invalid_escape_is_a_diagnostic_not_a_traceback(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """An invalid string escape (E009) must surface as a diagnostic, not
        a raw lark.VisitError traceback: the E009 TransformError is raised
        inside a Lark token callback, which lark wraps in VisitError, so
        cmd_check's `except VeraError` never fired and the CLI crashed with
        empty stdout in both text and --json modes (#966)."""
        path = _bad_vera(tmp_path, self._INVALID_ESCAPE_SRC)
        rc = cmd_check(path)
        assert rc == 1
        err = capsys.readouterr().err
        assert "E009" in err
        assert "Invalid escape sequence" in err
        assert "Traceback" not in err

    def test_invalid_escape_json_envelope(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """--json mode: the E009 crash left ZERO bytes on stdout, so there
        was no `ok` field for CI to gate on (spec \u00a70.5.8) (#966)."""
        import json as _json
        path = _bad_vera(tmp_path, self._INVALID_ESCAPE_SRC)
        rc = cmd_check(path, as_json=True)
        assert rc == 1
        payload = _json.loads(capsys.readouterr().out)
        assert payload["ok"] is False
        assert payload["diagnostics"][0]["error_code"] == "E009"
        # Full instruction fields (spec \u00a70.5.1) — the E009 factory call
        # previously shipped description-only under a false grammar-prevents
        # waiver.
        d = payload["diagnostics"][0]
        assert d["rationale"] and d["fix"] and d["spec_ref"]

    def test_interp_statement_error_is_a_diagnostic(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """The interpolation E009 class (raised in _parse_interp_expr, inside
        the outer transformer's token callback) must unwrap the same way the
        escape class does (#966, PR #968 review)."""
        import json as _json
        src = (
            "public fn main(-> @Int)\n"
            "  requires(true)\n"
            "  ensures(true)\n"
            "  effects(<IO>)\n"
            "{\n"
            '  IO.print("x \\(let @Int = 1; 2)");\n'
            "  0\n"
            "}\n"
        )
        path = _bad_vera(tmp_path, src)
        rc = cmd_check(path, as_json=True)
        assert rc == 1
        payload = _json.loads(capsys.readouterr().out)
        assert payload["ok"] is False
        assert payload["diagnostics"][0]["error_code"] == "E009"

    def test_clean_example(self, capsys: pytest.CaptureFixture[str]) -> None:
        rc = cmd_check(INCREMENT)
        assert rc == 0
        out = capsys.readouterr().out
        assert "OK:" in out

    def test_warning_only_source(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """A warnings-only program exits 0 with the warning on stderr.

        Used closures.vera until #854 made its `apply_fn` call
        warning-free, then an unresolved call until #1513 made E200 an
        error; an unreachable arm (E310) keeps exercising the warning
        path."""
        path = _bad_vera(tmp_path, _WARNING_ONLY_SRC)
        rc = cmd_check(path)
        assert rc == 0
        captured = capsys.readouterr()
        assert "OK:" in captured.out
        assert "warning" in captured.err.lower()

    def test_closures_example_clean(
        self, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """closures.vera checks with no warnings — its apply_fn call
        drew a spurious E200 before #854."""
        rc = cmd_check(CLOSURES)
        assert rc == 0
        captured = capsys.readouterr()
        assert "OK:" in captured.out
        assert captured.err == ""

    def test_type_error(
        self,
        tmp_path: Path,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        path = _bad_vera(tmp_path, _type_error_source())
        rc = cmd_check(path)
        assert rc == 1
        err = capsys.readouterr().err
        assert len(err) > 0

    def test_missing_file(self, capsys: pytest.CaptureFixture[str]) -> None:
        rc = cmd_check("/nonexistent/file.vera")
        assert rc == 1
        err = capsys.readouterr().err
        assert "file not found" in err

    def test_syntax_error(
        self,
        tmp_path: Path,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        path = _bad_vera(tmp_path, _syntax_error_source())
        rc = cmd_check(path)
        assert rc == 1
        err = capsys.readouterr().err
        assert len(err) > 0

    # -- JSON mode --

    def test_json_ok(self, capsys: pytest.CaptureFixture[str]) -> None:
        """Clean file produces JSON with ok: true."""
        rc = cmd_check(INCREMENT, as_json=True)
        assert rc == 0
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is True
        assert data["diagnostics"] == []

    def test_json_with_warnings(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """Warnings-only file has ok: true with warnings in JSON.

        Used closures.vera until #854 made its `apply_fn` call
        warning-free, then an unresolved call until #1513 made E200 an
        error; an unreachable arm (E310) keeps exercising the warnings
        channel."""
        path = _bad_vera(tmp_path, _WARNING_ONLY_SRC)
        rc = cmd_check(path, as_json=True)
        assert rc == 0
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is True
        assert data["diagnostics"] == []
        assert len(data["warnings"]) > 0
        assert data["warnings"][0]["severity"] == "warning"

    def test_json_type_error(
        self,
        tmp_path: Path,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        """Type error produces JSON with ok: false and diagnostics."""
        path = _bad_vera(tmp_path, _type_error_source())
        rc = cmd_check(path, as_json=True)
        assert rc == 1
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is False
        assert len(data["diagnostics"]) > 0
        diag = data["diagnostics"][0]
        assert diag["severity"] == "error"
        assert "location" in diag
        assert "description" in diag

    def test_json_missing_file(
        self, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """Missing file in JSON mode still produces valid JSON."""
        rc = cmd_check("/nonexistent/file.vera", as_json=True)
        assert rc == 1
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is False
        assert len(data["diagnostics"]) > 0

    def test_json_syntax_error(
        self,
        tmp_path: Path,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        """Syntax error in JSON mode produces valid JSON diagnostic."""
        path = _bad_vera(tmp_path, _syntax_error_source())
        rc = cmd_check(path, as_json=True)
        assert rc == 1
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is False
        assert len(data["diagnostics"]) > 0


# =====================================================================
# cmd_verify
# =====================================================================


class TestCmdVerify:
    def test_tier1_example(
        self, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """increment.vera has Tier 1 verifiable contracts."""
        rc = cmd_verify(INCREMENT)
        assert rc == 0
        captured = capsys.readouterr()
        assert "OK:" in captured.out
        assert "Verification:" in captured.out
        assert "verified (Tier 1)" in captured.out

    def test_tier3_example(
        self, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """increment.vera has contracts that fall to Tier 3."""
        rc = cmd_verify(INCREMENT)
        assert rc == 0
        captured = capsys.readouterr()
        assert "OK:" in captured.out
        assert "runtime checks (Tier 3)" in captured.out

    def test_type_error_blocks_verify(
        self,
        tmp_path: Path,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        path = _bad_vera(tmp_path, _type_error_source())
        rc = cmd_verify(path)
        assert rc == 1
        err = capsys.readouterr().err
        assert len(err) > 0

    def test_missing_file(self, capsys: pytest.CaptureFixture[str]) -> None:
        rc = cmd_verify("/nonexistent/file.vera")
        assert rc == 1
        err = capsys.readouterr().err
        assert "file not found" in err

    def test_syntax_error(
        self,
        tmp_path: Path,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        path = _bad_vera(tmp_path, _syntax_error_source())
        rc = cmd_verify(path)
        assert rc == 1
        err = capsys.readouterr().err
        assert len(err) > 0

    # -- JSON mode --

    def test_json_tier1(self, capsys: pytest.CaptureFixture[str]) -> None:
        """Tier 1 verified file produces JSON with verification summary."""
        rc = cmd_verify(INCREMENT, as_json=True)
        assert rc == 0
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is True
        assert data["diagnostics"] == []
        assert "verification" in data
        v = data["verification"]
        assert v["tier1_verified"] > 0
        assert v["total"] > 0

    def test_json_tier3(self, capsys: pytest.CaptureFixture[str]) -> None:
        """Tier 3 file produces JSON with runtime check counts."""
        rc = cmd_verify(INCREMENT, as_json=True)
        assert rc == 0
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is True
        v = data["verification"]
        assert v["tier3_runtime"] > 0
        assert len(data["warnings"]) > 0

    def test_json_obligations_array(
        self, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """verify --json exposes the reified obligation stream, and the
        `verification` summary is reproducible from it (#967)."""
        rc = cmd_verify(INCREMENT, as_json=True)
        assert rc == 0
        data = json.loads(capsys.readouterr().out)
        obls = data["obligations"]
        assert obls, "expected a non-empty obligations array"
        for o in obls:
            assert set(o) >= {"kind", "status", "description", "location"}
            assert set(o["location"]) >= {"line", "column"}
        # The summary is derived from this stream: the tier counts a consumer
        # recomputes from `obligations` must equal the `verification` block.
        v = data["verification"]
        tier1 = sum(1 for o in obls if o["status"] == "verified")
        tier3 = sum(1 for o in obls if o["status"] in ("tier3", "timeout"))
        assert v["tier1_verified"] == tier1
        assert v["tier3_runtime"] == tier3
        assert v["total"] == tier1 + tier3

    def test_json_obligation_file_matches_diagnostics(
        self, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """An obligation's location.file must equal the NORMALIZED path
        diagnostics carry, so a consumer can join the two arrays on
        (file, line, column) — a raw dot-segment CLI argument must not
        leak through (PR #974 review)."""
        dotted = str(EXAMPLES_DIR) + "/./increment.vera"
        rc = cmd_verify(dotted, as_json=True)
        assert rc == 0
        data = json.loads(capsys.readouterr().out)
        obls = data["obligations"]
        assert obls, "expected a non-empty obligations array"
        normalized = str(Path(dotted))
        assert dotted != normalized  # the probe must exercise the divergence
        for o in obls:
            assert o["location"]["file"] == normalized
        # Diagnostics/warnings must carry the same normalized path — checked
        # per entry, not just via the join below, so a dotted path cannot
        # hide behind one other entry that happens to join.
        reported = data["diagnostics"] + data["warnings"]
        assert reported, "fixture must expose a diagnostic or warning"
        for entry in reported:
            assert entry["location"]["file"] == normalized
        # The join must actually work: at least one obligation shares its
        # full (file, line, column) key with a reported diagnostic
        # (increment.vera's W-diagnostic sits on an obligated contract).
        diag_keys = {
            (d["location"]["file"], d["location"]["line"],
             d["location"]["column"])
            for d in data["diagnostics"] + data["warnings"]
        }
        obl_keys = {
            (o["location"]["file"], o["location"]["line"],
             o["location"]["column"])
            for o in obls
        }
        assert diag_keys & obl_keys, (
            f"no (file, line, column) join between obligations {obl_keys} "
            f"and diagnostics {diag_keys}"
        )

    def test_json_obligation_file_follows_the_declaring_module(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """An obligation raised while an IMPORTED body verifies carries THAT
        module's file, not the entry program's.

        The join above assumed every obligation belonged to the entry file and
        stamped the CLI path on all of them.  Once the verifier began
        reporting an imported clone against its own module (#1220), that
        assumption broke the join outright — the E501 diagnostic said
        `hlib.vera:10` while its own obligation said `main.vera:10` — and made
        the obligation stream cite lines past the entry file's end (PR #1239
        review).
        """
        module = tmp_path / "hlib.vera"
        module.write_text(
            "module hlib;\n"
            "\n"
            "type Cnt = Bool;\n"
            "\n"
            "public forall<T> fn f(@Array<Bool>, @Array<Int>, @T -> @Nat)\n"
            "  requires(array_length(@Array<Bool>.0) == 3)\n"
            "  ensures(@Nat.result >= 0)\n"
            "  effects(pure)\n"
            "{\n"
            "  help(@Array<Bool>.0, @Array<Int>.0)\n"
            "}\n"
            "where {\n"
            "  fn help(@Array<Cnt>, @Array<Int> -> @Nat)\n"
            "    requires(array_length(@Array<Cnt>.0) == 2)\n"
            "    ensures(@Nat.result >= 0)\n"
            "    effects(pure)\n"
            "  {\n"
            "    array_length(@Array<Int>.0)\n"
            "  }\n"
            "}\n",
            encoding="utf-8",
        )
        main = tmp_path / "main.vera"
        main.write_text(
            "import hlib(f);\n"
            "\n"
            "public fn main(@Unit -> @Nat)\n"
            "  requires(true)\n"
            "  ensures(true)\n"
            "  effects(pure)\n"
            "{\n"
            "  f([true, false, true], array_range(0, 2), 9)\n"
            "}\n",
            encoding="utf-8",
        )

        rc = cmd_verify(str(main), as_json=True)
        data = json.loads(capsys.readouterr().out)
        # The fixture violates a precondition, so the verdict is part of what
        # this pins: an E501 reported with a success exit code would otherwise
        # keep it green.
        assert rc == 1, rc
        assert data["ok"] is False, data["ok"]
        obls, reported = data["obligations"], data["diagnostics"]
        assert obls and reported, (obls, reported)

        # Every obligation names a file that exists and a line that file has.
        lengths = {
            str(f): len(f.read_text(encoding="utf-8").splitlines())
            for f in (main, module)
        }
        for o in obls:
            where = o["location"]["file"]
            assert where in lengths, where
            assert o["location"]["line"] <= lengths[where], (
                f"obligation at {where}:{o['location']['line']} names a line "
                f"that file does not have ({lengths[where]} lines)"
            )

        # Both files are represented — the fixture would not measure the fix
        # if every obligation happened to belong to one of them.
        assert len({o["location"]["file"] for o in obls}) == 2, obls

        # And the E501 joins its obligation on the full key.
        e501 = [d for d in reported if d["error_code"] == "E501"]
        assert len(e501) == 1, reported
        key = (
            e501[0]["location"]["file"], e501[0]["location"]["line"],
            e501[0]["location"]["column"],
        )
        assert key in {
            (o["location"]["file"], o["location"]["line"],
             o["location"]["column"])
            for o in obls
        }, (key, obls)

    def test_json_summary_consistent_on_demotion_example(
        self, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """The #967 symptom at the layer it was reported: `verify --json`
        on a call-demotion example must emit a self-consistent summary
        that a consumer can reproduce from the obligations array.
        increment.vera has no demotions, so only a demotion program
        (http.vera: one call-pre demotion) pins the derivation here."""
        rc = cmd_verify(str(EXAMPLES_DIR / "http.vera"), as_json=True)
        assert rc == 0
        data = json.loads(capsys.readouterr().out)
        v = data["verification"]
        assert v["total"] == v["tier1_verified"] + v["tier3_runtime"]
        obls = data["obligations"]
        # Keep the fixture non-vacuous: the arithmetic above only pins the
        # bug while http.vera actually emits a demoted call-pre obligation.
        assert any(
            o["kind"] == "call_pre" and o["status"] in ("tier3", "timeout")
            for o in obls
        ), "http.vera must exercise the call-pre demotion"
        tier1 = sum(1 for o in obls if o["status"] == "verified")
        tier3 = sum(1 for o in obls if o["status"] in ("tier3", "timeout"))
        assert v["tier1_verified"] == tier1
        assert v["tier3_runtime"] == tier3

    def test_json_obligations_array_is_the_whole_stream(
        self, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """The array is emitted UNFILTERED, and the summary is a partition of
        it rather than a count of it (#1242).

        ``ch08_transitive_module_import_base`` emits three obligations against
        ``total = 2``, which reads as the summary disagreeing with the stream
        until the third is named: a REFUTED obligation discharges to no tier,
        so it is counted by no summary field and surfaced as the E500 error
        instead.  Both halves are pinned here — the entry is present in the
        array (a `cmd_verify` that filtered it out would satisfy the naive
        ``len == total`` reading and lose the join to its diagnostic), and the
        counts account for it exactly once.
        """
        path = str(
            Path(__file__).parent / "conformance"
            / "ch08_transitive_module_import_base.vera"
        )
        rc = cmd_verify(path, as_json=True)
        assert rc == 1, rc
        data = json.loads(capsys.readouterr().out)
        obls, v = data["obligations"], data["verification"]
        uncounted = [
            o for o in obls
            if o["status"] in ("violated", "tier3_unguarded")
        ]
        assert len(uncounted) == 1, obls
        assert uncounted[0]["status"] == "violated", uncounted
        assert uncounted[0]["kind"] == "ensures", uncounted
        # The counts partition the array: nothing double-counted, nothing
        # unexplained.
        assert v["total"] == v["tier1_verified"] + v["tier3_runtime"]
        assert len(obls) == v["total"] + len(uncounted), (obls, v)
        assert len(obls) > v["total"], (
            "the fixture must actually exercise an uncounted entry"
        )
        # And the uncounted entry joins the error it was surfaced as.
        e500 = [d for d in data["diagnostics"] if d["error_code"] == "E500"]
        assert len(e500) == 1, data["diagnostics"]
        assert (
            e500[0]["location"]["line"],
            e500[0]["location"]["column"],
        ) == (
            uncounted[0]["location"]["line"],
            uncounted[0]["location"]["column"],
        ), (e500, uncounted)

    def test_json_type_error(
        self,
        tmp_path: Path,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        """Type error blocks verification and produces JSON diagnostic."""
        path = _bad_vera(tmp_path, _type_error_source())
        rc = cmd_verify(path, as_json=True)
        assert rc == 1
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is False
        assert len(data["diagnostics"]) > 0

    def test_json_missing_file(
        self, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """Missing file in JSON verify mode produces valid JSON."""
        rc = cmd_verify("/nonexistent/file.vera", as_json=True)
        assert rc == 1
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is False

    def test_json_syntax_error(
        self,
        tmp_path: Path,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        """Syntax error in JSON verify mode produces valid JSON diagnostic."""
        path = _bad_vera(tmp_path, _syntax_error_source())
        rc = cmd_verify(path, as_json=True)
        assert rc == 1
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is False
        assert len(data["diagnostics"]) > 0


# =====================================================================
# cmd_compile
# =====================================================================


class TestCmdCompile:
    def test_compile_wat(
        self, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """--wat prints WAT text to stdout."""
        rc = cmd_compile(HELLO_WORLD, wat=True)
        assert rc == 0
        out = capsys.readouterr().out
        assert "(module" in out
        assert "vera.print" in out

    def test_compile_binary(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """Writes a .wasm binary to the specified output path."""
        out_path = str(tmp_path / "test.wasm")
        rc = cmd_compile(HELLO_WORLD, output=out_path)
        assert rc == 0
        captured = capsys.readouterr()
        assert "Compiled:" in captured.out
        assert Path(out_path).exists()
        assert len(Path(out_path).read_bytes()) > 0

    def test_compile_default_output(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """Without -o, writes .wasm next to the .vera file."""
        # Copy hello_world.vera to tmp_path
        src = Path(HELLO_WORLD)
        dest = tmp_path / "hello_world.vera"
        dest.write_bytes(src.read_bytes())
        rc = cmd_compile(str(dest))
        assert rc == 0
        wasm = tmp_path / "hello_world.wasm"
        assert wasm.exists()

    def test_compile_json(
        self, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """JSON mode returns exports list."""
        rc = cmd_compile(HELLO_WORLD, as_json=True)
        assert rc == 0
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is True
        assert "main" in data["exports"]

    def test_compile_missing_file(
        self, capsys: pytest.CaptureFixture[str]
    ) -> None:
        rc = cmd_compile("/nonexistent/file.vera")
        assert rc == 1
        err = capsys.readouterr().err
        assert "file not found" in err

    def test_compile_type_error(
        self,
        tmp_path: Path,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        path = _bad_vera(tmp_path, _type_error_source())
        rc = cmd_compile(path)
        assert rc == 1
        err = capsys.readouterr().err
        assert len(err) > 0

    # A CodegenSkip drops a function with an explanatory E602 warning; its
    # CALLER is then dropped too, with an [E620] naming the root cause
    # (#1100 — pre-fix the caller's dangling `call $:f` failed WAT assembly
    # with an opaque `unknown func` error).  `h` skips (`hash(@Decimal)` is
    # unsupported in codegen), `main` calls it.  The program is check-green.
    _SKIP_WITH_CALLER = (
        "private fn h(@Decimal -> @Int) "
        "requires(true) ensures(hash(@Decimal.0) == 0) effects(pure) { 0 }\n"
        "public fn main(@Unit -> @Int) "
        "requires(true) ensures(true) effects(pure) { h(decimal_from_int(1)) }\n"
    )

    def test_compile_skip_with_caller_clean_drop_1100(
        self,
        tmp_path: Path,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        """#1100: a skipped callee drops its caller cleanly at the CLI.

        No raw wasmtime ``unknown func`` text ever reaches the user, and
        both the root [E602] skip and the caller's [E620] drop are
        printed, so the user can jump from the dropped caller to the
        unsupported construct.

        #1183 changed the EXIT CODE only: `main` was the file's only
        public function, so dropping it leaves a module with no entry
        point at all, and reporting that as a successful compile was a
        green light over an unusable artifact.  The diagnostics — the
        actual subject of this test — are unchanged.
        """
        path = _bad_vera(tmp_path, self._SKIP_WITH_CALLER)
        rc = cmd_compile(path, output=str(tmp_path / "out.wasm"))
        assert rc == 1
        err = capsys.readouterr().err
        assert "unknown func" not in err
        assert "WAT compilation failed" not in err
        assert "[E602]" in err  # the root skip
        assert "[E620]" in err  # the caller drop, naming the root
        assert "no entry points" in err

    def test_compile_skip_with_caller_json_warnings_1100(
        self,
        tmp_path: Path,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        """#1100 JSON leg: the envelope carries E602 + E620.

        #1183: `ok` is now False because the drop left the module with no
        exported entry point (see the text-mode sibling above); the
        warnings the test exists to pin are unaffected.
        """
        path = _bad_vera(tmp_path, self._SKIP_WITH_CALLER)
        rc = cmd_compile(
            path, as_json=True, output=str(tmp_path / "out.wasm"),
        )
        assert rc == 1
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is False
        codes = {w.get("error_code") for w in data["warnings"]}
        assert {"E602", "E620"} <= codes

    def test_compile_codegen_error_path_prints_warnings_1004(
        self,
        tmp_path: Path,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        """#1004: the codegen-error text path flushes warnings too.

        A typed hole passes `check` with a [W001] warning and is rejected
        by codegen with an [E614] error, so the codegen-error branch must
        print the accumulated warning before the error.  (The original
        #1004 fixture — a skipped callee dangling its caller's call —
        now takes the #1100 clean-drop path and never reaches this
        branch, so the hole fixture carries the coverage.)
        """
        source = (
            "public fn main(@Unit -> @Int) "
            "requires(true) ensures(true) effects(pure) { ? }\n"
        )
        path = _bad_vera(tmp_path, source)
        rc = cmd_compile(path)
        assert rc == 1
        err = capsys.readouterr().err
        assert "[E614]" in err  # the codegen error still shows
        assert "[W001]" in err  # the check warning flushed on the error path
        # Ordering is the contract: warnings are flushed BEFORE the error.
        assert err.index("[W001]") < err.index("[E614]")

    _TYPE_ERROR_WITH_WARNING = (
        "public fn bad(@Int -> @Int) "
        "requires(true) ensures(true) effects(pure) { true }\n"
        "public fn main(@Unit -> @Int) "
        "requires(true) ensures(true) effects(pure) "
        "{ match 3 { _ -> 1, 3 -> 2 } }\n"
    )

    def test_compile_type_warnings_shown_on_error_path_1004(
        self,
        tmp_path: Path,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        """#1004 review: type_warnings print on the text type-error path.

        ``bad`` has a type error (E121, Bool body vs Int return); ``main`` has
        an unreachable arm (E310, a warning).  The text error path prints the
        warning too, not just the error — the sibling of the codegen-error
        branch the #1004 fix corrected.  (The JSON envelope already carried it.)
        """
        path = _bad_vera(tmp_path, self._TYPE_ERROR_WITH_WARNING)
        rc = cmd_compile(path)
        assert rc == 1
        err = capsys.readouterr().err
        assert "[E121]" in err  # the type error still shows
        assert "[E310]" in err  # the type warning previously dropped in text mode

    # `main` uses `<Http>` (unsupported by wasi-p2), so `emit_wasi_component`
    # raises AFTER a successful compile; `unused` is dropped with an E602 skip
    # warning but is uncalled, so codegen still succeeds and the warning
    # survives into `all_warnings`.
    _WASI_P2_UNSUPPORTED_WITH_WARNING = (
        "private fn unused(@Decimal -> @Int) "
        "requires(true) ensures(hash(@Decimal.0) == 0) effects(pure) { 0 }\n"
        "public fn main(@Unit -> @Int) "
        "requires(true) ensures(true) effects(<Http>) "
        '{ let @Result<String, String> = Http.get("http://example.com"); 0 }\n'
    )

    def test_compile_wasi_p2_warnings_shown_on_error_path_1004(
        self,
        tmp_path: Path,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        """#1004 review: the ``--target wasi-p2`` family-gate error prints warnings.

        The family gate rejects ``<Http>`` *after* a successful compile, so its
        text error path must print accumulated warnings too — the third sibling
        of the type-error and codegen-error paths.  (The JSON envelope already
        carried them.)
        """
        path = _bad_vera(tmp_path, self._WASI_P2_UNSUPPORTED_WITH_WARNING)
        rc = cmd_compile(path, target="wasi-p2")
        assert rc == 1
        err = capsys.readouterr().err
        assert "does not support" in err  # the family-gate error still shows
        assert "[E602]" in err  # the skip warning previously dropped in text mode
        # Ordering is the contract: warnings are flushed BEFORE the error,
        # the family gate's E908 (#1490).
        assert err.index("[E602]") < err.index("[E908] Error at")

    def test_compile_syntax_error(
        self,
        tmp_path: Path,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        path = _bad_vera(tmp_path, _syntax_error_source())
        rc = cmd_compile(path)
        assert rc == 1
        err = capsys.readouterr().err
        assert len(err) > 0

    def test_compile_syntax_error_json(
        self,
        tmp_path: Path,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        path = _bad_vera(tmp_path, _syntax_error_source())
        rc = cmd_compile(path, as_json=True)
        assert rc == 1
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is False
        assert len(data["diagnostics"]) > 0

    def test_compile_type_error_json(
        self,
        tmp_path: Path,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        path = _bad_vera(tmp_path, _type_error_source())
        rc = cmd_compile(path, as_json=True)
        assert rc == 1
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is False
        assert len(data["diagnostics"]) > 0

    def test_compile_missing_file_json(
        self, capsys: pytest.CaptureFixture[str]
    ) -> None:
        rc = cmd_compile("/nonexistent/file.vera", as_json=True)
        assert rc == 1
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is False


# =====================================================================
# cmd_run
# =====================================================================


class TestCmdRun:
    def test_run_hello_world(
        self, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """vera run hello_world.vera prints Hello, World!"""
        rc = cmd_run(HELLO_WORLD)
        assert rc == 0
        out = capsys.readouterr().out
        assert "Hello, World!" in out

    def test_run_factorial(
        self, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """vera run factorial.vera --fn factorial -- 5 returns 120."""
        rc = cmd_run(FACTORIAL, fn_name="factorial", fn_args=[5])
        assert rc == 0
        out = capsys.readouterr().out
        assert "120" in out

    def test_run_json(
        self, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """JSON mode returns structured result."""
        rc = cmd_run(HELLO_WORLD, as_json=True)
        assert rc == 0
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is True
        assert data["stdout"] == "Hello, World!"

    def test_run_json_with_value(
        self, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """JSON mode returns function return value."""
        rc = cmd_run(FACTORIAL, as_json=True, fn_name="factorial", fn_args=[5])
        assert rc == 0
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is True
        assert data["value"] == 120

    def test_run_missing_file(
        self, capsys: pytest.CaptureFixture[str]
    ) -> None:
        rc = cmd_run("/nonexistent/file.vera")
        assert rc == 1
        err = capsys.readouterr().err
        assert "file not found" in err

    def test_run_type_error(
        self,
        tmp_path: Path,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        path = _bad_vera(tmp_path, _type_error_source())
        rc = cmd_run(path)
        assert rc == 1
        err = capsys.readouterr().err
        assert len(err) > 0

    def test_run_syntax_error(
        self,
        tmp_path: Path,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        path = _bad_vera(tmp_path, _syntax_error_source())
        rc = cmd_run(path)
        assert rc == 1
        err = capsys.readouterr().err
        assert len(err) > 0

    def test_run_syntax_error_json(
        self,
        tmp_path: Path,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        path = _bad_vera(tmp_path, _syntax_error_source())
        rc = cmd_run(path, as_json=True)
        assert rc == 1
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is False
        assert len(data["diagnostics"]) > 0

    def test_run_type_error_json(
        self,
        tmp_path: Path,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        path = _bad_vera(tmp_path, _type_error_source())
        rc = cmd_run(path, as_json=True)
        assert rc == 1
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is False
        assert len(data["diagnostics"]) > 0

    def test_run_missing_file_json(
        self, capsys: pytest.CaptureFixture[str]
    ) -> None:
        rc = cmd_run("/nonexistent/file.vera", as_json=True)
        assert rc == 1
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is False


# =====================================================================
# cmd_ast
# =====================================================================


class TestCmdAst:
    def test_text_output(self, capsys: pytest.CaptureFixture[str]) -> None:
        rc = cmd_ast(INCREMENT)
        assert rc == 0
        out = capsys.readouterr().out
        assert len(out) > 0

    def test_json_output(self, capsys: pytest.CaptureFixture[str]) -> None:
        rc = cmd_ast(INCREMENT, as_json=True)
        assert rc == 0
        out = capsys.readouterr().out
        parsed = json.loads(out)
        assert isinstance(parsed, dict)

    def test_missing_file(self, capsys: pytest.CaptureFixture[str]) -> None:
        rc = cmd_ast("/nonexistent/file.vera")
        assert rc == 1
        err = capsys.readouterr().err
        assert "file not found" in err

    def test_syntax_error(
        self,
        tmp_path: Path,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        path = _bad_vera(tmp_path, _syntax_error_source())
        rc = cmd_ast(path)
        assert rc == 1
        err = capsys.readouterr().err
        assert len(err) > 0


# =====================================================================
# main() — subprocess integration tests
# =====================================================================


class TestMain:
    def test_no_args(self) -> None:
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli"],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 1
        assert "Usage:" in result.stderr

    def test_one_arg_only(self) -> None:
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "check"],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 1
        assert "Usage:" in result.stderr

    def test_unknown_command(self) -> None:
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "bogus", "file.vera"],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 1
        assert "Unknown command" in result.stderr

    def test_dispatch_parse(self) -> None:
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "parse", INCREMENT],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0
        assert len(result.stdout) > 0

    def test_dispatch_check(self) -> None:
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "check", INCREMENT],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0
        assert "OK:" in result.stdout

    def test_dispatch_typecheck_alias(self) -> None:
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "typecheck", INCREMENT],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0
        assert "OK:" in result.stdout

    def test_dispatch_verify(self) -> None:
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "verify", INCREMENT],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0
        assert "OK:" in result.stdout
        assert "Verification:" in result.stdout

    def test_dispatch_ast(self) -> None:
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "ast", INCREMENT],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0

    def test_dispatch_ast_json(self) -> None:
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "ast", "--json", INCREMENT],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0
        parsed = json.loads(result.stdout)
        assert isinstance(parsed, dict)

    def test_dispatch_check_json(self) -> None:
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "check", "--json", INCREMENT],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0
        parsed = json.loads(result.stdout)
        assert parsed["ok"] is True

    def test_dispatch_verify_json(self) -> None:
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "verify", "--json", INCREMENT],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0
        parsed = json.loads(result.stdout)
        assert parsed["ok"] is True
        assert "verification" in parsed

    def test_dispatch_compile_wat(self) -> None:
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "compile", "--wat", HELLO_WORLD],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0
        assert "(module" in result.stdout
        assert "vera.print" in result.stdout

    def test_dispatch_compile_json(self) -> None:
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "compile", "--json", HELLO_WORLD],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0
        parsed = json.loads(result.stdout)
        assert parsed["ok"] is True
        assert "main" in parsed["exports"]

    def test_dispatch_run(self) -> None:
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "run", HELLO_WORLD],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0
        assert "Hello, World!" in result.stdout

    def test_dispatch_run_with_fn_and_args(self) -> None:
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "run", FACTORIAL,
             "--fn", "factorial", "--", "5"],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0
        assert "120" in result.stdout

    def test_dispatch_run_json(self) -> None:
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "run", "--json", HELLO_WORLD],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0
        parsed = json.loads(result.stdout)
        assert parsed["ok"] is True
        assert parsed["stdout"] == "Hello, World!"

    def test_dispatch_run_json_with_value(self) -> None:
        """Subprocess: vera run --json --fn factorial -- 5 returns value."""
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "run", "--json", FACTORIAL,
             "--fn", "factorial", "--", "5"],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0
        parsed = json.loads(result.stdout)
        assert parsed["ok"] is True
        assert parsed["value"] == 120

    def test_dispatch_compile_binary(self, tmp_path: Path) -> None:
        """Subprocess: vera compile -o <path> produces a .wasm binary."""
        out_path = tmp_path / "output.wasm"
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "compile",
             "-o", str(out_path), HELLO_WORLD],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0
        assert out_path.exists()
        assert len(out_path.read_bytes()) > 0
        assert "Compiled:" in result.stdout

    def test_dispatch_compile_missing_file(self) -> None:
        """Subprocess: vera compile on missing file returns error."""
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "compile",
             "--wat", "/nonexistent/file.vera"],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 1
        assert "file not found" in result.stderr

    def test_dispatch_run_missing_file(self) -> None:
        """Subprocess: vera run on missing file returns error."""
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "run", "/nonexistent/file.vera"],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 1
        assert "file not found" in result.stderr

    def test_dispatch_compile_json_missing_file(self) -> None:
        """Subprocess: vera compile --json on missing file returns JSON error."""
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "compile",
             "--json", "/nonexistent/file.vera"],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 1
        parsed = json.loads(result.stdout)
        assert parsed["ok"] is False

    def test_dispatch_run_json_missing_file(self) -> None:
        """Subprocess: vera run --json on missing file returns JSON error."""
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "run",
             "--json", "/nonexistent/file.vera"],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 1
        parsed = json.loads(result.stdout)
        assert parsed["ok"] is False


# =====================================================================
# cmd_run — additional edge cases
# =====================================================================


class TestCmdRunEdgeCases:
    def test_run_with_multiple_args(
        self, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """Run a function with multiple integer arguments."""
        # Create a temp file with a two-arg function
        import tempfile
        source = """\
public fn add(@Int, @Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.1 + @Int.0 }
"""
        with tempfile.NamedTemporaryFile(
            mode="w", suffix=".vera", delete=False, encoding="utf-8"
        ) as f:
            f.write(source)
            path = f.name
        rc = cmd_run(path, fn_name="add", fn_args=[3, 4])
        assert rc == 0
        out = capsys.readouterr().out
        assert "7" in out

    def test_run_with_negative_args(
        self, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """Run a function with negative integer arguments."""
        import tempfile
        source = """\
public fn magnitude(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ if @Int.0 >= 0 then { @Int.0 } else { -@Int.0 } }
"""
        with tempfile.NamedTemporaryFile(
            mode="w", suffix=".vera", delete=False, encoding="utf-8"
        ) as f:
            f.write(source)
            path = f.name
        rc = cmd_run(path, fn_name="magnitude", fn_args=[-42])
        assert rc == 0
        out = capsys.readouterr().out
        assert "42" in out

    def test_run_runtime_trap(
        self, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """Run a function that triggers a runtime precondition trap."""
        import tempfile
        source = """\
public fn positive(@Int -> @Int)
  requires(@Int.0 > 0) ensures(true) effects(pure)
{ @Int.0 }
"""
        with tempfile.NamedTemporaryFile(
            mode="w", suffix=".vera", delete=False, encoding="utf-8"
        ) as f:
            f.write(source)
            path = f.name
        # Runtime error → caught by cmd_run's RuntimeError handler
        rc = cmd_run(path, fn_name="positive", fn_args=[0])
        assert rc == 1

    def test_run_compile_json_with_warnings(
        self, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """Compile JSON mode includes warnings from compilation."""
        import tempfile
        # A closure-typed parameter applied where the program writes no
        # closure literal is a compilation warning (E620, spec §11.4.1).
        source = """\
type F = fn(Int -> Int) effects(pure);

private fn app(@F -> @Int)
  requires(true) ensures(true) effects(pure)
{ apply_fn(@F.0, 1) }

private fn simple(-> @Int)
  requires(true) ensures(true) effects(pure)
{ 42 }
"""
        with tempfile.NamedTemporaryFile(
            mode="w", suffix=".vera", delete=False, encoding="utf-8"
        ) as f:
            f.write(source)
            path = f.name
        rc = cmd_compile(path, as_json=True)
        assert rc == 0
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is True
        # The closure application produces a compilation warning
        assert [w["error_code"] for w in data["warnings"]] == ["E620"]

    def test_run_invalid_int_arg(self) -> None:
        """Non-parseable arguments after -- produce a clean type error."""
        import tempfile
        source = """\
public fn id(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.0 }
"""
        with tempfile.NamedTemporaryFile(
            mode="w", suffix=".vera", delete=False, encoding="utf-8"
        ) as f:
            f.write(source)
            path = f.name
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli",
             "run", path, "--fn", "id", "--", "abc"],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 1
        assert "not valid for parameter type" in result.stderr

    def test_run_float_arg(self) -> None:
        """Float arguments work for Float64 parameters."""
        import tempfile
        source = """\
public fn double(@Float64 -> @Float64)
  requires(true) ensures(true) effects(pure)
{ @Float64.0 + @Float64.0 }
"""
        with tempfile.NamedTemporaryFile(
            mode="w", suffix=".vera", delete=False, encoding="utf-8"
        ) as f:
            f.write(source)
            path = f.name
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli",
             "run", path, "--fn", "double", "--", "3.5"],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0, result.stderr
        assert "7.0" in result.stdout

    def test_run_string_arg(self) -> None:
        """String arguments work for String parameters."""
        import tempfile
        source = """\
public fn greet(@String -> @Unit)
  requires(true) ensures(true) effects(<IO>)
{ IO.print(@String.0) }
"""
        with tempfile.NamedTemporaryFile(
            mode="w", suffix=".vera", delete=False, encoding="utf-8"
        ) as f:
            f.write(source)
            path = f.name
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli",
             "run", path, "--fn", "greet", "--", "Hello"],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0, result.stderr
        assert "Hello" in result.stdout

    def test_run_bool_arg(self) -> None:
        """Bool arguments work using true/false strings."""
        import tempfile
        source = """\
public fn identity(@Bool -> @Bool)
  requires(true) ensures(true) effects(pure)
{ @Bool.0 }
"""
        with tempfile.NamedTemporaryFile(
            mode="w", suffix=".vera", delete=False, encoding="utf-8"
        ) as f:
            f.write(source)
            path = f.name
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli",
             "run", path, "--fn", "identity", "--", "true"],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0, result.stderr
        assert "1" in result.stdout or "true" in result.stdout.lower()

    def test_run_invalid_arg_json(self) -> None:
        """Invalid args with --json produce JSON error."""
        import tempfile
        source = """\
public fn id(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.0 }
"""
        with tempfile.NamedTemporaryFile(
            mode="w", suffix=".vera", delete=False, encoding="utf-8"
        ) as f:
            f.write(source)
            path = f.name
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli",
             "run", "--json", path, "--fn", "id", "--", "xyz"],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 1
        data = json.loads(result.stdout)
        assert data["ok"] is False
        assert "not valid for parameter type" in data["diagnostics"][0]["description"]

    def test_run_no_main_no_args(
        self, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """vera run on file without main and no args gives helpful error."""
        import tempfile
        source = """\
public fn add(@Int, @Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.0 + @Int.1 }
"""
        with tempfile.NamedTemporaryFile(
            mode="w", suffix=".vera", delete=False, encoding="utf-8"
        ) as f:
            f.write(source)
            path = f.name
        rc = cmd_run(path)
        assert rc == 1
        err = capsys.readouterr().err
        assert "expects 2 parameters but 0 were provided" in err
        assert "No 'main' function found" in err
        assert "--fn add" in err

    def test_run_no_main_no_args_json(
        self, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """JSON mode returns structured error for missing args."""
        import tempfile
        source = """\
public fn add(@Int, @Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.0 + @Int.1 }
"""
        with tempfile.NamedTemporaryFile(
            mode="w", suffix=".vera", delete=False, encoding="utf-8"
        ) as f:
            f.write(source)
            path = f.name
        rc = cmd_run(path, as_json=True)
        assert rc == 1
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is False
        assert "expects 2 parameters" in data["diagnostics"][0]["description"]

    def test_run_no_exports(
        self, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """vera run with only private functions gives helpful no-exports error."""
        import tempfile
        source = """\
private fn helper(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.0 + 1 }
"""
        with tempfile.NamedTemporaryFile(
            mode="w", suffix=".vera", delete=False, encoding="utf-8"
        ) as f:
            f.write(source)
            path = f.name
        rc = cmd_run(path)
        assert rc == 1
        err = capsys.readouterr().err
        assert "No exported functions to call" in err
        assert "private fn helper" in err
        assert "public fn main" in err

    def test_run_no_exports_json(
        self, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """JSON mode returns structured error for no exports."""
        import tempfile
        source = """\
private fn helper(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.0 + 1 }
"""
        with tempfile.NamedTemporaryFile(
            mode="w", suffix=".vera", delete=False, encoding="utf-8"
        ) as f:
            f.write(source)
            path = f.name
        rc = cmd_run(path, as_json=True)
        assert rc == 1
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is False
        assert "No exported functions" in data["diagnostics"][0]["description"]

    def test_run_private_fn_targeted(
        self, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """vera run --fn targeting a private function gives helpful error."""
        import tempfile
        source = """\
private fn secret(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.0 }

public fn main(-> @Int)
  requires(true) ensures(true) effects(pure)
{ 42 }
"""
        with tempfile.NamedTemporaryFile(
            mode="w", suffix=".vera", delete=False, encoding="utf-8"
        ) as f:
            f.write(source)
            path = f.name
        rc = cmd_run(path, fn_name="secret", fn_args=[1])
        assert rc == 1
        err = capsys.readouterr().err
        assert "declared private" in err
        assert "public fn secret" in err


# =====================================================================
# Multi-file resolution (C7a)
# =====================================================================

class TestMultiFileResolution:
    """Test CLI commands with import resolution."""

    def test_check_with_resolved_import(self, tmp_path: Path) -> None:
        """vera check resolves imports from sibling files."""
        main_src = """\
import lib;

private fn main(-> @Unit) requires(true) ensures(true) effects(pure) { () }
"""
        lib_src = """\
private fn helper(-> @Unit) requires(true) ensures(true) effects(pure) { () }
"""
        main_file = tmp_path / "main.vera"
        lib_file = tmp_path / "lib.vera"
        main_file.write_text(main_src, encoding="utf-8")
        lib_file.write_text(lib_src, encoding="utf-8")

        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "check", str(main_file)],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0
        assert "OK:" in result.stdout

    def test_check_unresolved_import_error(self, tmp_path: Path) -> None:
        """vera check reports error for unresolved imports."""
        main_src = """\
import missing;

private fn main(-> @Unit) requires(true) ensures(true) effects(pure) { () }
"""
        main_file = tmp_path / "main.vera"
        main_file.write_text(main_src, encoding="utf-8")

        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "check", str(main_file)],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 1
        assert "Cannot resolve import" in result.stderr

    def test_check_json_with_unresolved_import(self, tmp_path: Path) -> None:
        """vera check --json includes resolver diagnostics."""
        main_src = """\
import missing;

private fn main(-> @Unit) requires(true) ensures(true) effects(pure) { () }
"""
        main_file = tmp_path / "main.vera"
        main_file.write_text(main_src, encoding="utf-8")

        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "check", "--json",
             str(main_file)],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 1
        data = json.loads(result.stdout)
        assert data["ok"] is False
        assert any(
            "Cannot resolve import" in d["description"]
            for d in data["diagnostics"]
        )

    def test_check_with_bare_imported_call(self, tmp_path: Path) -> None:
        """vera check passes when main.vera calls an imported function."""
        lib_src = """\
public fn double(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.0 + @Int.0 }
"""
        main_src = """\
import lib(double);
private fn main(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ double(@Int.0) }
"""
        lib_dir = tmp_path / "lib.vera"
        lib_dir.write_text(lib_src, encoding="utf-8")
        main_file = tmp_path / "main.vera"
        main_file.write_text(main_src, encoding="utf-8")

        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "check", str(main_file)],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0, result.stderr
        assert "OK" in result.stdout


# =====================================================================
# cmd_fmt
# =====================================================================


def _canonical_source() -> str:
    """A .vera program already in canonical form."""
    return """\
public fn id(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  @Int.0
}
"""


def _non_canonical_source() -> str:
    """A .vera program NOT in canonical form (extra blank lines, spacing)."""
    return """\
public fn id(  @Int   ->   @Int  )
  requires(true)
  ensures(true)
  effects(pure)
{
  @Int.0
}
"""


class TestCmdFmt:
    def test_stdout_output(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """Default mode prints formatted source to stdout."""
        path = tmp_path / "test.vera"
        path.write_bytes(_non_canonical_source().encode("utf-8"))
        rc = cmd_fmt(str(path))
        assert rc == 0
        out = capsys.readouterr().out
        assert "public fn id(@Int -> @Int)" in out

    def test_check_canonical(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """--check returns 0 for already-canonical source."""
        path = tmp_path / "test.vera"
        path.write_bytes(_canonical_source().encode("utf-8"))
        rc = cmd_fmt(str(path), check=True)
        assert rc == 0
        out = capsys.readouterr().out
        assert "OK:" in out

    def test_check_non_canonical(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """--check returns 1 for non-canonical source."""
        path = tmp_path / "test.vera"
        path.write_bytes(_non_canonical_source().encode("utf-8"))
        rc = cmd_fmt(str(path), check=True)
        assert rc == 1
        err = capsys.readouterr().err
        assert "Would reformat" in err

    def test_write_in_place(self, tmp_path: Path) -> None:
        """--write overwrites the file with canonical form."""
        path = tmp_path / "test.vera"
        path.write_bytes(_non_canonical_source().encode("utf-8"))
        rc = cmd_fmt(str(path), write=True)
        assert rc == 0
        result = path.read_text(encoding="utf-8")
        assert result == _canonical_source()

    def test_write_idempotent(self, tmp_path: Path) -> None:
        """--write on already-canonical file leaves it unchanged."""
        path = tmp_path / "test.vera"
        path.write_bytes(_canonical_source().encode("utf-8"))
        rc = cmd_fmt(str(path), write=True)
        assert rc == 0
        assert path.read_text(encoding="utf-8") == _canonical_source()

    def test_missing_file(
        self, capsys: pytest.CaptureFixture[str]
    ) -> None:
        rc = cmd_fmt("/nonexistent/file.vera")
        assert rc == 1
        err = capsys.readouterr().err
        assert "file not found" in err

    def test_syntax_error(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str]
    ) -> None:
        path = _bad_vera(tmp_path, _syntax_error_source())
        rc = cmd_fmt(path)
        assert rc == 1
        err = capsys.readouterr().err
        assert len(err) > 0

    def test_example_file(
        self, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """Formatting increment.vera produces valid output."""
        rc = cmd_fmt(INCREMENT)
        assert rc == 0
        out = capsys.readouterr().out
        assert "fn increment" in out
        assert out.endswith("\n")


class TestCmdFmtMain:
    """Subprocess integration tests for vera fmt."""

    def test_dispatch_fmt(self) -> None:
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "fmt", INCREMENT],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0
        assert "fn increment" in result.stdout

    def test_dispatch_fmt_check_canonical(self, tmp_path: Path) -> None:
        path = tmp_path / "test.vera"
        path.write_bytes(_canonical_source().encode("utf-8"))
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "fmt", "--check", str(path)],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0
        assert "OK:" in result.stdout

    def test_dispatch_fmt_check_non_canonical(self, tmp_path: Path) -> None:
        path = tmp_path / "test.vera"
        path.write_bytes(_non_canonical_source().encode("utf-8"))
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "fmt", "--check", str(path)],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 1
        assert "Would reformat" in result.stderr

    def test_dispatch_fmt_write(self, tmp_path: Path) -> None:
        path = tmp_path / "test.vera"
        path.write_bytes(_non_canonical_source().encode("utf-8"))
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "fmt", "--write", str(path)],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0
        assert "Formatted:" in result.stdout
        assert path.read_text(encoding="utf-8") == _canonical_source()

    def test_dispatch_fmt_missing_file(self) -> None:
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "fmt", "/nonexistent/file.vera"],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 1
        assert "file not found" in result.stderr


# =====================================================================
# cmd_test
# =====================================================================


class TestCmdTest:
    """Tests for vera test command."""

    def test_verified_example(self, capsys: pytest.CaptureFixture[str]) -> None:
        """safe_divide should report all functions as verified."""
        rc = cmd_test(SAFE_DIVIDE)
        assert rc == 0
        out = capsys.readouterr().out
        assert "VERIFIED" in out

    def test_tier1_example(self, capsys: pytest.CaptureFixture[str]) -> None:
        """absolute_value should be verified (Tier 1)."""
        rc = cmd_test(ABS_VALUE)
        assert rc == 0
        out = capsys.readouterr().out
        assert "VERIFIED" in out or "TESTED" in out or "SKIPPED" in out

    def test_json_output(self, capsys: pytest.CaptureFixture[str]) -> None:
        """--json should produce valid JSON."""
        rc = cmd_test(SAFE_DIVIDE, as_json=True)
        assert rc == 0
        out = capsys.readouterr().out
        data = json.loads(out)
        assert data["ok"] is True
        assert "functions" in data
        assert "summary" in data

    def test_json_verifier_error_is_failed(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """--json must not report verifier-refuted contracts as verified."""
        path = Path(_bad_vera(tmp_path, """\
public fn double(@Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.0 + @Int.0)
  effects(pure)
{
  @Int.0 + @Int.0 + 1
}

public fn main(@Unit -> @Int)
  requires(true)
  ensures(@Int.result == 42)
  effects(pure)
{
  double(21)
}
"""))
        rc = cmd_test(str(path), as_json=True)
        assert rc == 1
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is False
        assert data["summary"]["failed"] == 1
        double = next(f for f in data["functions"] if f["name"] == "double")
        assert double["category"] == "failed"
        assert double["reason"] == "verification error (E500)"
        assert any(d["error_code"] == "E500" for d in data["diagnostics"])

    def test_human_verifier_error_is_failed(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """Human output must also fail when verifier diagnostics contain errors."""
        path = Path(_bad_vera(tmp_path, """\
public fn double(@Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.0 + @Int.0)
  effects(pure)
{
  @Int.0 + @Int.0 + 1
}

public fn main(@Unit -> @Int)
  requires(true)
  ensures(@Int.result == 42)
  effects(pure)
{
  double(21)
}
"""))
        rc = cmd_test(str(path))
        assert rc == 1
        out = capsys.readouterr().out
        assert "FAILED" in out
        assert "verification error (E500)" in out
        assert "Results: 1 failed" in out

    def test_private_verifier_error_is_reported(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """Private verifier failures must not disappear from vera test."""
        path = Path(_bad_vera(tmp_path, """\
private fn bad(@Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.0 + @Int.0)
  effects(pure)
{
  @Int.0 + @Int.0 + 1
}

public fn expose(@Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  bad(@Int.0)
}
"""))
        rc = cmd_test(str(path), as_json=True)
        assert rc == 1
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is False
        assert any(d["error_code"] == "E500" for d in data["diagnostics"])

        rc = cmd_test(str(path))
        assert rc == 1
        out = capsys.readouterr().out
        assert "Diagnostics:" in out
        assert "E500" in out
        assert "1 verifier error" in out

    def test_fn_filter_surfaces_unselected_verifier_error(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """--fn still fails closed when the whole-file verifier reports errors."""
        path = Path(_bad_vera(tmp_path, """\
public fn broken(@Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.0 + @Int.0)
  effects(pure)
{
  @Int.0 + @Int.0 + 1
}

public fn identity(@Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.0)
  effects(pure)
{
  @Int.0
}
"""))
        rc = cmd_test(str(path), as_json=True, fn_name="identity")
        assert rc == 1
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is False
        assert data["summary"]["failed"] == 0
        # `broken` is filtered out of the displayed list but its
        # verifier error still surfaces here.  Pinning the
        # structured field (rather than re-running attribution
        # in the test) keeps the test aligned with how downstream
        # CI consumers should read the JSON.
        assert data["summary"]["unlisted_errors"] == 1
        assert any(d["error_code"] == "E500" for d in data["diagnostics"])
        assert [f["name"] for f in data["functions"]] == ["identity"]
        assert data["functions"][0]["category"] == "verified"

    def test_fn_filter_surfaces_unselected_verifier_error_text(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """Text-output sibling of test_fn_filter_surfaces_unselected_verifier_error.

        Pins the same fail-closed invariant against the human output
        path: the displayed function list stays filtered to
        ``identity`` (per ``--fn``), but the whole-file verifier
        error on ``broken`` must still appear in the Diagnostics
        section, drive the exit code to 1, and surface as an
        unlisted verifier error in the summary (since ``broken``
        isn't in the displayed list).
        """
        path = Path(_bad_vera(tmp_path, """\
public fn broken(@Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.0 + @Int.0)
  effects(pure)
{
  @Int.0 + @Int.0 + 1
}

public fn identity(@Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.0)
  effects(pure)
{
  @Int.0
}
"""))
        rc = cmd_test(str(path), fn_name="identity")
        assert rc == 1
        out = capsys.readouterr().out
        # Only the selected function appears in the displayed list.
        assert "identity" in out
        assert "VERIFIED (Tier 1)" in out
        assert "broken" not in out.split("Diagnostics:")[0]
        # Diagnostics section surfaces the unselected E500.
        assert "Diagnostics:" in out
        assert "E500" in out
        # Summary names the unlisted verifier error so the user
        # sees that the exit-code-1 isn't from the displayed function.
        assert "verifier error" in out

    def test_mixed_static_failure_and_tier3_summary(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """Static failures are summarized separately from Tier 3 runtime trials."""
        path = Path(_bad_vera(tmp_path, """\
public fn broken(@Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.0 + @Int.0)
  effects(pure)
{
  @Int.0 + @Int.0 + 1
}

public fn tier3_ok(@Nat -> @Nat)
  requires(true)
  ensures(true)
  decreases(0)
  effects(pure)
{
  @Nat.0
}
"""))
        rc = cmd_test(str(path), trials=5)
        assert rc == 1
        out = capsys.readouterr().out
        assert "Results: 1 tested (1 passed), 1 failed" in out
        assert "Trials:" in out
        assert "0 failed" in out

    def test_tier3_runtime_failures_are_not_verifier_errors(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """E700 runtime contract failures are not summarized as verifier errors."""
        path = Path(_bad_vera(tmp_path, """\
public fn tricky(@Int -> @Int)
  requires(true)
  ensures(exists(@Int, 1, fn(@Int -> @Bool) effects(pure) { false }))
  effects(pure)
{
  @Int.0
}
"""))
        rc = cmd_test(str(path), trials=3)
        assert rc == 1
        out = capsys.readouterr().out
        assert "Results: 1 tested (0 passed, 1 failed)" in out
        assert "verifier error" not in out
        assert "E700" in out

    def test_displayed_failed_function_does_not_double_count_verifier_errors(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """Multiple verifier diagnostics on a displayed failed function are not extra errors."""
        path = Path(_bad_vera(tmp_path, """\
public fn multi(@Nat, @Nat -> @Nat)
  requires(true)
  ensures(false)
  ensures(@Nat.result == @Nat.0)
  effects(pure)
{
  @Nat.1 - @Nat.0
}
"""))
        rc = cmd_test(str(path))
        assert rc == 1
        out = capsys.readouterr().out
        assert "Results: 1 failed" in out
        assert "verifier error" not in out
        assert "E502" in out
        assert "E500" in out

    def test_trials_flag(self, capsys: pytest.CaptureFixture[str]) -> None:
        """--trials should limit trial count."""
        rc = cmd_test(SAFE_DIVIDE, trials=5)
        assert rc == 0

    def test_file_not_found(self, capsys: pytest.CaptureFixture[str]) -> None:
        rc = cmd_test("/nonexistent/file.vera")
        assert rc == 1
        err = capsys.readouterr().err
        assert "file not found" in err

    def test_file_not_found_json(self, capsys: pytest.CaptureFixture[str]) -> None:
        rc = cmd_test("/nonexistent/file.vera", as_json=True)
        assert rc == 1
        out = capsys.readouterr().out
        data = json.loads(out)
        assert data["ok"] is False

    def test_type_errors_abort(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """Type errors should abort before testing."""
        bad = tmp_path / "bad.vera"
        bad.write_text("""\
private fn bad(@Int -> @Bool)
  requires(true) ensures(true) effects(pure)
{ @Int.0 }
""", encoding="utf-8")
        rc = cmd_test(str(bad))
        assert rc == 1


class TestCmdTestMain:
    """Subprocess integration tests for vera test."""

    def test_dispatch_test(self) -> None:
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "test", SAFE_DIVIDE],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0
        assert "Testing:" in result.stdout

    def test_dispatch_test_json(self) -> None:
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "test", "--json", SAFE_DIVIDE],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0
        data = json.loads(result.stdout)
        assert data["ok"] is True

    def test_dispatch_test_json_verifier_error_nonzero(self, tmp_path: Path) -> None:
        prog = tmp_path / "wrong_double.vera"
        prog.write_text("""\
public fn double(@Int -> @Int)
  requires(true)
  ensures(@Int.result == @Int.0 + @Int.0)
  effects(pure)
{
  @Int.0 + @Int.0 + 1
}

public fn main(@Unit -> @Int)
  requires(true)
  ensures(@Int.result == 42)
  effects(pure)
{
  double(21)
}
""", encoding="utf-8")
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "test", "--json", str(prog)],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 1
        data = json.loads(result.stdout)
        assert data["ok"] is False
        assert data["summary"]["failed"] == 1

    def test_dispatch_test_trials(self) -> None:
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "test", "--trials", "5", SAFE_DIVIDE],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0

    def test_dispatch_test_fn(self) -> None:
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "test", "--fn", "safe_divide", SAFE_DIVIDE],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0


class TestIOOperations:
    """Tests for IO operations via the CLI."""

    def test_run_io_exit_code(self, tmp_path: Path) -> None:
        """vera run returns the exit code from IO.exit."""
        prog = tmp_path / "exit_test.vera"
        prog.write_text("""\
public fn main(-> @Unit)
  requires(true) ensures(true) effects(<IO>)
{
  IO.exit(42)
}
""", encoding="utf-8")
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "run", str(prog)],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 42

    def test_run_io_read_line(self, tmp_path: Path) -> None:
        """vera run with stdin passes input to IO.read_line: each line an
        `Ok` without its newline, then `Err("EOF")`."""
        prog = tmp_path / "read_line_test.vera"
        prog.write_text("""\
private fn shown(@Result<String, String> -> @String)
  requires(true) ensures(true) effects(pure)
{
  match @Result<String, String>.0 {
    Ok(@String) -> string_concat(string_concat("[", @String.0), "]"),
    Err(@String) -> string_concat(string_concat("<", @String.0), ">")
  }
}

public fn main(-> @Unit)
  requires(true) ensures(true) effects(<IO>)
{
  IO.print(shown(IO.read_line(())));
  IO.print(shown(IO.read_line(())))
}
""", encoding="utf-8")
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "run", str(prog)],
            capture_output=True,
            input=b"hello from stdin\n",
            check=False,
        )
        assert result.returncode == 0
        # `vera run` ends the output of a `Unit` main with a newline, which
        # its text-mode stdout writes as the platform's line separator.
        assert pipeline.written_text(result.stdout) == "[hello from stdin]<EOF>\n"

    def test_run_io_read_char_piped_input(self, tmp_path: Path) -> None:
        """vera run with piped stdin returns one character on IO.read_char.

        Pipes the string ``X`` into the program; the program reads one
        char and prints ``got: X``.  Pins that the piped-input path
        (no termios needed) returns the first character cleanly.
        """
        prog = tmp_path / "read_char_test.vera"
        prog.write_text("""\
public fn main(@Unit -> @Unit)
  requires(true) ensures(true) effects(<IO>)
{
  match IO.read_char(()) {
    Ok(@String) -> IO.print(string_concat("got: ", @String.0)),
    Err(@String) -> IO.stderr(string_concat("err: ", @String.0))
  }
}
""", encoding="utf-8")
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "run", str(prog)],
            capture_output=True, text=True, encoding="utf-8",
            input="X",
            check=False,
        )
        assert result.returncode == 0
        assert result.stdout.rstrip() == "got: X"
        assert result.stderr == ""

    def test_run_io_read_char_eof(self, tmp_path: Path) -> None:
        """Empty stdin produces Err("EOF") rather than blocking.

        Pre-#618 there was no IO.read_char.  This test pins that with
        the feature in, an empty-stdin program reads cleanly and
        reports EOF as a Result.Err, not as a crash or hang.
        """
        prog = tmp_path / "read_char_eof_test.vera"
        prog.write_text("""\
public fn main(@Unit -> @Unit)
  requires(true) ensures(true) effects(<IO>)
{
  match IO.read_char(()) {
    Ok(@String) -> IO.print("got input"),
    Err(@String) -> IO.print(@String.0)
  }
}
""", encoding="utf-8")
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "run", str(prog)],
            capture_output=True, text=True, encoding="utf-8",
            input="",
            check=False,
        )
        assert result.returncode == 0
        assert result.stdout.rstrip() == "EOF"
        assert result.stderr == ""

    def test_run_io_read_char_utf8(self, tmp_path: Path) -> None:
        """Multi-byte UTF-8 sequences read as a single char, not a byte.

        The module reads the lead byte, which says how many bytes the
        character takes, and reads those: a piped accented character
        returns intact as a one-character Vera String.
        """
        prog = tmp_path / "read_char_utf8_test.vera"
        prog.write_text("""\
public fn main(@Unit -> @Unit)
  requires(true) ensures(true) effects(<IO>)
{
  match IO.read_char(()) {
    Ok(@String) -> IO.print(@String.0),
    Err(@String) -> IO.stderr(@String.0)
  }
}
""", encoding="utf-8")
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "run", str(prog)],
            capture_output=True, text=True, encoding="utf-8",
            input="é",  # 2-byte UTF-8 sequence
            check=False,
        )
        assert result.returncode == 0
        assert result.stdout.rstrip() == "é"
        assert result.stderr == ""


# =====================================================================
# _is_int_str helper
# =====================================================================


class TestIsIntStr:
    def test_positive_int(self) -> None:
        from vera.cli import _is_int_str
        assert _is_int_str("42") is True

    def test_negative_int(self) -> None:
        from vera.cli import _is_int_str
        assert _is_int_str("-7") is True

    def test_zero(self) -> None:
        from vera.cli import _is_int_str
        assert _is_int_str("0") is True

    def test_not_int_alpha(self) -> None:
        from vera.cli import _is_int_str
        assert _is_int_str("abc") is False

    def test_not_int_float(self) -> None:
        from vera.cli import _is_int_str
        assert _is_int_str("1.5") is False

    def test_not_int_empty(self) -> None:
        from vera.cli import _is_int_str
        assert _is_int_str("") is False


# =====================================================================
# cmd_verify — verification error paths
# =====================================================================


class TestCmdVerifyErrors:
    """Cover verification-error display (non-JSON) in cmd_verify."""

    def _verify_fail_source(self) -> str:
        """A program that passes type-check but fails verification."""
        return """\
private fn bad(@Int -> @Int)
  requires(true)
  ensures(@Int.result > @Int.0)
  effects(pure)
{ @Int.0 }
"""

    def test_verification_failure(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """Postcondition failure prints errors to stderr."""
        path = tmp_path / "vfail.vera"
        path.write_text(self._verify_fail_source(), encoding="utf-8")
        rc = cmd_verify(str(path))
        assert rc == 1
        err = capsys.readouterr().err
        assert "postcondition" in err.lower() or len(err) > 0

    def test_verification_failure_json(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """Postcondition failure in JSON mode returns structured error."""
        path = tmp_path / "vfail.vera"
        path.write_text(self._verify_fail_source(), encoding="utf-8")
        rc = cmd_verify(str(path), as_json=True)
        assert rc == 1
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is False
        assert len(data["diagnostics"]) > 0


# =====================================================================
# cmd_compile — browser target and error paths
# =====================================================================


class TestCmdCompileBrowser:
    """Cover --target browser path in cmd_compile."""

    def test_browser_target(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """--target browser emits a browser bundle directory."""
        out_dir = tmp_path / "browser_out"
        rc = cmd_compile(
            HELLO_WORLD, target="browser", output=str(out_dir),
        )
        assert rc == 0
        captured = capsys.readouterr()
        assert "Browser bundle:" in captured.out
        assert out_dir.exists()

    def test_browser_target_default_dir(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """Without -o, browser target creates <stem>_browser/ next to source."""
        src = Path(HELLO_WORLD)
        dest = tmp_path / "hello_world.vera"
        dest.write_bytes(src.read_bytes())
        rc = cmd_compile(str(dest), target="browser")
        assert rc == 0
        captured = capsys.readouterr()
        assert "Browser bundle:" in captured.out
        expected_dir = tmp_path / "hello_world_browser"
        assert expected_dir.exists()


class TestCmdCompileErrors:
    """Cover codegen error paths in cmd_compile."""

    def test_compile_type_error_non_json(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """Type error in non-JSON mode prints to stderr."""
        path = _bad_vera(tmp_path, _type_error_source())
        rc = cmd_compile(path)
        assert rc == 1
        err = capsys.readouterr().err
        assert len(err) > 0


# =====================================================================
# cmd_run — additional uncovered paths
# =====================================================================


class TestCmdRunUncoveredPaths:
    """Cover uncovered branches in cmd_run."""

    def test_run_fn_not_found_not_private(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """Targeting a non-existent function shows available exports."""
        source = """\
public fn main(-> @Int)
  requires(true) ensures(true) effects(pure)
{ 42 }
"""
        path = tmp_path / "test.vera"
        path.write_text(source, encoding="utf-8")
        rc = cmd_run(str(path), fn_name="nonexistent")
        assert rc == 1
        err = capsys.readouterr().err
        assert "not found in exports" in err
        assert "main" in err

    def test_run_fn_not_found_not_private_json(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """Targeting a non-existent function in JSON mode."""
        source = """\
public fn main(-> @Int)
  requires(true) ensures(true) effects(pure)
{ 42 }
"""
        path = tmp_path / "test.vera"
        path.write_text(source, encoding="utf-8")
        rc = cmd_run(str(path), fn_name="nonexistent", as_json=True)
        assert rc == 1
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is False
        assert "not found in exports" in data["diagnostics"][0]["description"]

    def test_run_private_fn_json(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """Targeting a private function in JSON mode."""
        source = """\
private fn secret(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.0 }

public fn main(-> @Int)
  requires(true) ensures(true) effects(pure)
{ 42 }
"""
        path = tmp_path / "test.vera"
        path.write_text(source, encoding="utf-8")
        rc = cmd_run(str(path), fn_name="secret", fn_args=[1], as_json=True)
        assert rc == 1
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is False
        assert "private" in data["diagnostics"][0]["description"].lower()

    def test_run_io_exit_code_json(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """JSON mode includes exit_code field when IO.exit is used."""
        source = """\
public fn main(-> @Unit)
  requires(true) ensures(true) effects(<IO>)
{
  IO.exit(42)
}
"""
        path = tmp_path / "exit_test.vera"
        path.write_text(source, encoding="utf-8")
        rc = cmd_run(str(path), as_json=True)
        assert rc == 42
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is True
        assert data["exit_code"] == 42

    def test_run_io_exit_code_non_json(
        self, tmp_path: Path,
    ) -> None:
        """Non-JSON mode returns exit code from IO.exit."""
        source = """\
public fn main(-> @Unit)
  requires(true) ensures(true) effects(<IO>)
{
  IO.exit(7)
}
"""
        path = tmp_path / "exit_test.vera"
        path.write_text(source, encoding="utf-8")
        rc = cmd_run(str(path))
        assert rc == 7

    def test_run_runtime_trap_json(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """Runtime contract violation in JSON mode."""
        source = """\
public fn positive(@Int -> @Int)
  requires(@Int.0 > 0) ensures(true) effects(pure)
{ @Int.0 }
"""
        path = tmp_path / "trap.vera"
        path.write_text(source, encoding="utf-8")
        rc = cmd_run(str(path), fn_name="positive", fn_args=[0], as_json=True)
        assert rc == 1
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is False
        # Pin the specific runtime contract violation diagnostic
        diag_text = json.dumps(data).lower()
        assert "trap" in diag_text or "contract" in diag_text or "unreachable" in diag_text

    def test_run_no_exports_json(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """No exports in JSON mode produces structured error."""
        source = """\
private fn helper(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.0 + 1 }
"""
        path = tmp_path / "priv.vera"
        path.write_text(source, encoding="utf-8")
        rc = cmd_run(str(path), as_json=True)
        assert rc == 1
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is False
        assert "No exported functions" in data["diagnostics"][0]["description"]


# =====================================================================
# cmd_test — uncovered output paths
# =====================================================================


class TestCmdTestUncoveredPaths:
    """Cover human-readable output paths and JSON type-error path."""

    def test_type_error_json(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """Type error in JSON test mode returns structured diagnostic."""
        path = _bad_vera(tmp_path, _type_error_source())
        rc = cmd_test(path, as_json=True)
        assert rc == 1
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is False
        assert len(data["diagnostics"]) > 0

    def test_syntax_error(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """Syntax error in test mode prints to stderr."""
        path = _bad_vera(tmp_path, _syntax_error_source())
        rc = cmd_test(path)
        assert rc == 1
        err = capsys.readouterr().err
        assert len(err) > 0

    def test_syntax_error_json(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """Syntax error in JSON test mode produces valid JSON."""
        path = _bad_vera(tmp_path, _syntax_error_source())
        rc = cmd_test(path, as_json=True)
        assert rc == 1
        data = json.loads(capsys.readouterr().out)
        assert data["ok"] is False

    def test_tested_output(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """Human-readable output for tested (Tier 3) functions."""
        source = """\
public fn clamp_to_range(@Int -> @Int)
  requires(true)
  ensures(@Int.result >= 0)
  ensures(@Int.result <= 100)
  effects(pure)
{
  if @Int.0 < 0 then { 0 }
  else { if @Int.0 > 100 then { 100 } else { @Int.0 } }
}
"""
        path = tmp_path / "clamp_to_range.vera"
        path.write_text(source, encoding="utf-8")
        rc = cmd_test(str(path), trials=10)
        assert rc == 0
        out = capsys.readouterr().out
        assert "Testing:" in out
        assert "Results:" in out
        # Should show TESTED or VERIFIED
        assert "TESTED" in out or "VERIFIED" in out

    def test_fn_name_filter(
        self, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """--fn filters to a specific function."""
        rc = cmd_test(SAFE_DIVIDE, fn_name="safe_divide")
        assert rc == 0
        out = capsys.readouterr().out
        # Must mention the filtered function by name
        assert "safe_divide" in out

    def test_trials_display(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """Human-readable output shows trial counts."""
        source = """\
public fn clamp_to_range(@Int -> @Int)
  requires(true)
  ensures(@Int.result >= 0)
  ensures(@Int.result <= 100)
  effects(pure)
{
  if @Int.0 < 0 then { 0 }
  else { if @Int.0 > 100 then { 100 } else { @Int.0 } }
}
"""
        path = tmp_path / "clamp_to_range.vera"
        path.write_text(source, encoding="utf-8")
        rc = cmd_test(str(path), trials=5)
        assert rc == 0
        out = capsys.readouterr().out
        assert "Results:" in out
        # Must show the function was actually processed
        assert "clamp_to_range" in out


# =====================================================================
# cmd_ast — JSON output path
# =====================================================================


class TestCmdAstJson:
    def test_json_has_declarations(
        self, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """JSON AST output contains declarations."""
        rc = cmd_ast(INCREMENT, as_json=True)
        assert rc == 0
        data = json.loads(capsys.readouterr().out)
        assert "declarations" in data


# =====================================================================
# cmd_fmt — additional paths via subprocess
# =====================================================================


class TestCmdFmtSubprocess:
    """Cover fmt dispatch through main()."""

    def test_dispatch_fmt_syntax_error(self, tmp_path: Path) -> None:
        path = tmp_path / "bad.vera"
        path.write_text(_syntax_error_source(), encoding="utf-8")
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "fmt", str(path)],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 1
        assert len(result.stderr) > 0


# =====================================================================
# main() — additional argument parsing paths
# =====================================================================


class TestMainArgParsing:
    """Cover main() argument parsing edge cases."""

    def test_invalid_trials_value(self) -> None:
        """--trials with non-integer value prints error."""
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "test",
             "--trials", "abc", SAFE_DIVIDE],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 1
        assert "Invalid --trials value" in result.stderr

    def test_invalid_trials_value_json(self) -> None:
        """--trials with non-integer value in JSON mode."""
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "test",
             "--json", "--trials", "abc", SAFE_DIVIDE],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 1
        data = json.loads(result.stdout)
        assert data["ok"] is False
        assert "Invalid --trials" in data["diagnostics"][0]["description"]

    def test_invalid_target_value(self) -> None:
        """--target with invalid value prints error."""
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "compile",
             "--target", "invalid", HELLO_WORLD],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 1
        assert "Invalid --target value" in result.stderr

    def test_invalid_target_value_json(self) -> None:
        """--target with invalid value in JSON mode."""
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "compile",
             "--json", "--target", "invalid", HELLO_WORLD],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 1
        data = json.loads(result.stdout)
        assert data["ok"] is False
        assert "Invalid --target" in data["diagnostics"][0]["description"]

    def test_browser_target_via_main(self, tmp_path: Path) -> None:
        """--target browser dispatches correctly via main()."""
        out_dir = tmp_path / "browser_out"
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "compile",
             "--target", "browser", "-o", str(out_dir), HELLO_WORLD],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0
        assert "Browser bundle:" in result.stdout
        assert out_dir.exists()

    def test_invalid_args_after_dashdash(self) -> None:
        """Extra arguments after -- for a no-arg function produce error."""
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "run",
             HELLO_WORLD, "--", "notanarg"],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 1
        # Argument count mismatch: main takes 0 args
        assert "expects 0 arguments" in result.stderr

    def test_invalid_args_after_dashdash_json(self) -> None:
        """Extra arguments after -- in JSON mode produce structured error."""
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "run",
             "--json", HELLO_WORLD, "--", "notanarg"],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 1
        data = json.loads(result.stdout)
        assert data["ok"] is False
        assert "expects 0 arguments" in data["diagnostics"][0]["description"]

    def test_dispatch_test_command(self) -> None:
        """test command dispatches correctly."""
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "test",
             "--trials", "5", SAFE_DIVIDE],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0

    def test_dispatch_test_with_fn(self) -> None:
        """test command with --fn dispatches correctly."""
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "test",
             "--fn", "safe_divide", SAFE_DIVIDE],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0

    def test_no_filepath_after_flags(self) -> None:
        """Flags without filepath prints usage."""
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "compile", "--wat"],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 1
        assert "Usage:" in result.stderr

    def test_output_path_flag(self, tmp_path: Path) -> None:
        """-o flag sets output path via main()."""
        out_path = tmp_path / "out.wasm"
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "compile",
             "-o", str(out_path), HELLO_WORLD],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0
        assert out_path.exists()


# =====================================================================
# main() — in-process tests (for coverage)
# =====================================================================


class TestMainInProcess:
    """Test main() in-process via sys.argv patching for coverage."""

    def test_no_args(self, capsys: pytest.CaptureFixture[str]) -> None:
        """No args prints usage and exits 1."""
        from unittest.mock import patch
        with patch("sys.argv", ["vera"]):
            with pytest.raises(SystemExit) as exc_info:
                from vera.cli import main
                main()
            assert exc_info.value.code == 1
        assert "Usage:" in capsys.readouterr().err

    def test_unknown_command(self, capsys: pytest.CaptureFixture[str]) -> None:
        """Unknown command prints error and usage."""
        from unittest.mock import patch
        with patch("sys.argv", ["vera", "bogus", HELLO_WORLD]):
            with pytest.raises(SystemExit) as exc_info:
                from vera.cli import main
                main()
            assert exc_info.value.code == 1
        err = capsys.readouterr().err
        assert "Unknown command: bogus" in err

    def test_parse_dispatch(self, capsys: pytest.CaptureFixture[str]) -> None:
        """parse command dispatches to cmd_parse."""
        from unittest.mock import patch
        with patch("sys.argv", ["vera", "parse", INCREMENT]):
            with pytest.raises(SystemExit) as exc_info:
                from vera.cli import main
                main()
            assert exc_info.value.code == 0

    def test_check_dispatch(self, capsys: pytest.CaptureFixture[str]) -> None:
        """check command dispatches to cmd_check."""
        from unittest.mock import patch
        with patch("sys.argv", ["vera", "check", INCREMENT]):
            with pytest.raises(SystemExit) as exc_info:
                from vera.cli import main
                main()
            assert exc_info.value.code == 0

    def test_typecheck_alias(self, capsys: pytest.CaptureFixture[str]) -> None:
        """typecheck alias dispatches to cmd_check."""
        from unittest.mock import patch
        with patch("sys.argv", ["vera", "typecheck", INCREMENT]):
            with pytest.raises(SystemExit) as exc_info:
                from vera.cli import main
                main()
            assert exc_info.value.code == 0

    def test_verify_dispatch(self, capsys: pytest.CaptureFixture[str]) -> None:
        """verify command dispatches."""
        from unittest.mock import patch
        with patch("sys.argv", ["vera", "verify", SAFE_DIVIDE]):
            with pytest.raises(SystemExit) as exc_info:
                from vera.cli import main
                main()
            assert exc_info.value.code == 0

    def test_compile_dispatch(self, capsys: pytest.CaptureFixture[str]) -> None:
        """compile command dispatches."""
        from unittest.mock import patch
        with patch("sys.argv", ["vera", "compile", "--wat", HELLO_WORLD]):
            with pytest.raises(SystemExit) as exc_info:
                from vera.cli import main
                main()
            assert exc_info.value.code == 0

    def test_run_dispatch(self, capsys: pytest.CaptureFixture[str]) -> None:
        """run command dispatches."""
        from unittest.mock import patch
        with patch("sys.argv", ["vera", "run", HELLO_WORLD]):
            with pytest.raises(SystemExit) as exc_info:
                from vera.cli import main
                main()
            assert exc_info.value.code == 0

    def test_ast_dispatch(self, capsys: pytest.CaptureFixture[str]) -> None:
        """ast command dispatches."""
        from unittest.mock import patch
        with patch("sys.argv", ["vera", "ast", INCREMENT]):
            with pytest.raises(SystemExit) as exc_info:
                from vera.cli import main
                main()
            assert exc_info.value.code == 0

    def test_fmt_check_rejects_crlf(self, tmp_path: Path) -> None:
        """--check must agree with the corpus gate: CRLF is not canonical.

        read_text's universal-newline translation used to erase the CR
        before the comparison, so a CRLF file compared equal to its LF
        formatting and --check reported OK — while the corpus gate reads
        bytes and rejects it. Two surfaces judging one file differently.
        """
        f = tmp_path / "crlf.vera"
        f.write_bytes(
            b"public fn f(@Int -> @Int)\r\n  requires(true)\r\n"
            b"  ensures(true)\r\n  effects(pure)\r\n{\r\n  @Int.0\r\n}\r\n"
        )
        rc = cmd_fmt(str(f), check=True)
        assert rc == 1, "a CRLF file must not be reported canonical"

    def test_fmt_dispatch(self, capsys: pytest.CaptureFixture[str]) -> None:
        """fmt command dispatches."""
        from unittest.mock import patch
        with patch("sys.argv", ["vera", "fmt", INCREMENT]):
            with pytest.raises(SystemExit) as exc_info:
                from vera.cli import main
                main()
            assert exc_info.value.code == 0

    def test_invalid_trials_inprocess(
        self, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """--trials with non-int value, in-process."""
        from unittest.mock import patch
        with patch("sys.argv", ["vera", "test", "--trials", "abc", SAFE_DIVIDE]):
            with pytest.raises(SystemExit) as exc_info:
                from vera.cli import main
                main()
            assert exc_info.value.code == 1
        assert "Invalid --trials" in capsys.readouterr().err

    def test_invalid_trials_json_inprocess(
        self, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """--trials with non-int value in JSON mode, in-process."""
        from unittest.mock import patch
        with patch("sys.argv", ["vera", "test", "--json", "--trials", "abc",
                                SAFE_DIVIDE]):
            with pytest.raises(SystemExit) as exc_info:
                from vera.cli import main
                main()
            assert exc_info.value.code == 1
        out = capsys.readouterr().out
        import json as _json
        data = _json.loads(out)
        assert data["ok"] is False

    def test_invalid_target_inprocess(
        self, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """--target with invalid value, in-process."""
        from unittest.mock import patch
        with patch("sys.argv", ["vera", "compile", "--target", "invalid",
                                HELLO_WORLD]):
            with pytest.raises(SystemExit) as exc_info:
                from vera.cli import main
                main()
            assert exc_info.value.code == 1
        assert "Invalid --target" in capsys.readouterr().err

    def test_invalid_target_json_inprocess(
        self, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """--target with invalid value in JSON mode, in-process."""
        from unittest.mock import patch
        with patch("sys.argv", ["vera", "compile", "--json", "--target",
                                "invalid", HELLO_WORLD]):
            with pytest.raises(SystemExit) as exc_info:
                from vera.cli import main
                main()
            assert exc_info.value.code == 1
        out = capsys.readouterr().out
        import json as _json
        data = _json.loads(out)
        assert data["ok"] is False

    def test_invalid_fn_args_inprocess(
        self, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """Extra args after -- for no-arg function, in-process."""
        from unittest.mock import patch
        from vera.cli import main
        with patch("sys.argv", ["vera", "run", HELLO_WORLD, "--", "abc"]):
            with pytest.raises(SystemExit) as exc_info:
                main()
            assert exc_info.value.code == 1
        assert "expects 0 arguments" in capsys.readouterr().err

    def test_invalid_fn_args_json_inprocess(
        self, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """Non-integer args after -- in JSON mode, in-process."""
        from unittest.mock import patch
        with patch("sys.argv", ["vera", "run", "--json", HELLO_WORLD, "--",
                                "abc"]):
            with pytest.raises(SystemExit) as exc_info:
                from vera.cli import main
                main()
            assert exc_info.value.code == 1
        out = capsys.readouterr().out
        import json as _json
        data = _json.loads(out)
        assert data["ok"] is False

    def test_no_filepath_inprocess(
        self, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """Flags but no filepath prints usage."""
        from unittest.mock import patch
        with patch("sys.argv", ["vera", "compile", "--wat"]):
            with pytest.raises(SystemExit) as exc_info:
                from vera.cli import main
                main()
            assert exc_info.value.code == 1
        assert "Usage:" in capsys.readouterr().err

    def test_fn_name_parsing(self, capsys: pytest.CaptureFixture[str]) -> None:
        """--fn flag is parsed correctly."""
        from unittest.mock import patch
        with patch("sys.argv", ["vera", "run", "--fn", "main", HELLO_WORLD]):
            with pytest.raises(SystemExit) as exc_info:
                from vera.cli import main
                main()
            assert exc_info.value.code == 0

    def test_output_path_parsing(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """-o flag is parsed correctly."""
        from unittest.mock import patch
        out = tmp_path / "out.wasm"
        with patch("sys.argv", ["vera", "compile", "-o", str(out),
                                HELLO_WORLD]):
            with pytest.raises(SystemExit) as exc_info:
                from vera.cli import main
                main()
            assert exc_info.value.code == 0
        assert out.exists()

    def test_run_with_fn_args(self, capsys: pytest.CaptureFixture[str]) -> None:
        """run with -- args parses integer arguments."""
        from unittest.mock import patch
        with patch("sys.argv", ["vera", "run", "--fn", "main",
                                HELLO_WORLD, "--", "42"]):
            with pytest.raises(SystemExit) as exc_info:
                from vera.cli import main
                main()
            # main() doesn't take args, but dispatch should work
            assert exc_info.value.code in (0, 1)

    def test_test_with_trials_and_fn(
        self, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """test with --trials and --fn."""
        from unittest.mock import patch
        with patch("sys.argv", ["vera", "test", "--trials", "5", "--fn",
                                "safe_divide", SAFE_DIVIDE]):
            with pytest.raises(SystemExit) as exc_info:
                from vera.cli import main
                main()
            assert exc_info.value.code == 0

    def test_compile_browser_inprocess(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """--target browser in-process."""
        from unittest.mock import patch
        out_dir = tmp_path / "browser"
        with patch("sys.argv", ["vera", "compile", "--target", "browser",
                                "-o", str(out_dir), HELLO_WORLD]):
            with pytest.raises(SystemExit) as exc_info:
                from vera.cli import main
                main()
            assert exc_info.value.code == 0
        assert out_dir.exists()

    def test_check_json_inprocess(
        self, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """check --json in-process."""
        from unittest.mock import patch
        with patch("sys.argv", ["vera", "check", "--json", INCREMENT]):
            with pytest.raises(SystemExit) as exc_info:
                from vera.cli import main
                main()
            assert exc_info.value.code == 0

    def test_fmt_write_inprocess(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """fmt --write in-process."""
        from unittest.mock import patch
        src = Path(INCREMENT)
        dest = tmp_path / "test.vera"
        dest.write_bytes(src.read_bytes())
        with patch("sys.argv", ["vera", "fmt", "--write", str(dest)]):
            with pytest.raises(SystemExit) as exc_info:
                from vera.cli import main
                main()
            assert exc_info.value.code == 0

    def test_fmt_check_inprocess(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """fmt --check in-process."""
        from unittest.mock import patch
        src = Path(INCREMENT)
        dest = tmp_path / "test.vera"
        dest.write_bytes(src.read_bytes())
        with patch("sys.argv", ["vera", "fmt", "--check", str(dest)]):
            with pytest.raises(SystemExit) as exc_info:
                from vera.cli import main
                main()
            # May pass or fail depending on formatting
            assert exc_info.value.code in (0, 1)


# =====================================================================
# cmd_test — test failure output paths
# =====================================================================


class TestCmdTestFailureOutput:
    """Cover the FAILED output path and trial failure details."""

    def test_test_failure_output(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """A function with a violated postcondition shows testing output.

        Use a complex enough function that Z3 can't verify it (Tier 3)
        but the postcondition is violated on some inputs.
        """
        source = """\
public fn buggy_hash(@Int -> @Int)
  requires(true)
  ensures(@Int.result >= 0)
  effects(pure)
{
  let @Int = @Int.0 * 31 + 17;
  let @Int = @Int.0 * @Int.1;
  let @Int = @Int.0 + @Int.1 * 7;
  @Int.0
}
"""
        path = tmp_path / "fail.vera"
        path.write_text(source, encoding="utf-8")
        cmd_test(str(path), trials=50)
        out = capsys.readouterr().out
        assert "Testing:" in out
        assert "Results:" in out
        # Must show either TESTED or FAILED for a Tier 3 function
        assert "TESTED" in out or "FAILED" in out or "VERIFIED" in out

    def test_test_failure_json(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """JSON output for tested function includes function status."""
        source = """\
public fn buggy_hash(@Int -> @Int)
  requires(true)
  ensures(@Int.result >= 0)
  effects(pure)
{
  let @Int = @Int.0 * 31 + 17;
  let @Int = @Int.0 * @Int.1;
  let @Int = @Int.0 + @Int.1 * 7;
  @Int.0
}
"""
        path = tmp_path / "fail.vera"
        path.write_text(source, encoding="utf-8")
        cmd_test(str(path), as_json=True, trials=50)
        out = capsys.readouterr().out
        data = json.loads(out)
        assert "functions" in data
        # The function must appear with a concrete category
        assert len(data["functions"]) > 0
        categories = {f["category"] for f in data["functions"]}
        assert categories & {"tested", "verified", "failed"}

    def test_skipped_function_output(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """Functions with IO effects are skipped in test output."""
        source = """\
public fn hello(-> @Unit)
  requires(true) ensures(true) effects(<IO>)
{
  IO.print("hello")
}
"""
        path = tmp_path / "io.vera"
        path.write_text(source, encoding="utf-8")
        rc = cmd_test(str(path))
        assert rc == 0
        out = capsys.readouterr().out
        # IO-effectful function must be skipped — assert the specific status
        assert "SKIPPED" in out


class TestCmdRunRuntimeTrap:
    """Cover the runtime trap exception handler in cmd_run."""

    def test_runtime_precondition_trap_non_json(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """A precondition violation produces a trap in non-JSON mode."""
        source = """\
public fn positive(@Int -> @Int)
  requires(@Int.0 > 0) ensures(true) effects(pure)
{ @Int.0 }
"""
        path = tmp_path / "trap.vera"
        path.write_text(source, encoding="utf-8")
        rc = cmd_run(str(path), fn_name="positive", fn_args=[0])
        assert rc == 1
        captured = capsys.readouterr()
        # Pin: must mention the precondition violation specifically
        combined = (captured.err + captured.out).lower()
        assert "precondition violation" in combined or "trap" in combined


# =====================================================================
# TestStdinInput — /dev/stdin regression (#335)
# =====================================================================


class TestStdinInput:
    """/dev/stdin works for all pipeline commands. Regression for #335.

    Before the fix, each cmd_* function called p.read_text() to capture
    the source and then called parse_file(path) which re-opened the path
    a second time.  For /dev/stdin the second open returns empty content,
    causing the parse tree to be empty and producing 'No exported functions
    to call'.  The fix reads source once and passes it to parse() directly.
    """

    SIMPLE_PROGRAM = """\
public fn main(-> @Int)
  requires(true)
  ensures(@Int.result == 42)
  effects(pure)
{ 42 }
"""

    def test_run_file(self, tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
        """cmd_run executes a regular .vera file correctly."""
        path = tmp_path / "input.vera"
        path.write_text(self.SIMPLE_PROGRAM, encoding="utf-8")
        rc = cmd_run(str(path))
        assert rc == 0
        captured = capsys.readouterr()
        assert "42" in captured.out

    def test_check_reads_source_once(self) -> None:
        """cmd_check parses from the already-read source, not by re-opening."""
        # If check re-opened the file it would still work for a normal file,
        # so we verify the behaviour via subprocess on /dev/stdin instead.
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "check", "/dev/stdin"],
            input=self.SIMPLE_PROGRAM,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0, result.stderr
        assert "OK" in result.stdout

    def test_run_dev_stdin_subprocess(self) -> None:
        """vera run /dev/stdin produces correct output end-to-end. (#335)"""
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "run", "/dev/stdin"],
            input=self.SIMPLE_PROGRAM,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0, result.stderr
        assert "42" in result.stdout

    def test_verify_dev_stdin_subprocess(self) -> None:
        """vera verify /dev/stdin works end-to-end."""
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "verify", "/dev/stdin"],
            input=self.SIMPLE_PROGRAM,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0, result.stderr
        assert "verified" in result.stdout.lower(), result.stdout

    def test_compile_dev_stdin_wat(self) -> None:
        """vera compile --wat /dev/stdin prints WAT to stdout."""
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "compile", "--wat", "/dev/stdin"],
            input=self.SIMPLE_PROGRAM,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0, result.stderr
        assert "(module" in result.stdout

    def test_compile_dev_stdin_default_output(self, tmp_path: Path) -> None:
        """vera compile /dev/stdin writes stdin.wasm in CWD, not /dev/stdin.wasm."""
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "compile", "/dev/stdin"],
            input=self.SIMPLE_PROGRAM,
            capture_output=True,
            text=True,
            encoding="utf-8",
            cwd=tmp_path,
            check=False,
        )
        assert result.returncode == 0, result.stderr
        out_path = tmp_path / "stdin.wasm"
        assert out_path.exists(), f"Expected {out_path} to be created"
        assert out_path.stat().st_size > 0

    def test_check_dev_stdin_module_resolution(self, tmp_path: Path) -> None:
        """vera check /dev/stdin resolves imports from CWD, not /dev/.

        The _load_and_parse normalization returns Path.cwd()/"stdin.vera" for
        stdin, so ModuleResolver uses the subprocess CWD (tmp_path) as the
        import root.  Without the fix, ModuleResolver would look in /dev/ and
        the import would fail to resolve.
        """
        lib_source = """\
public fn helper(-> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{ 1 }
"""
        main_source = """\
import lib(helper);

public fn main(-> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{ helper() }
"""
        (tmp_path / "lib.vera").write_text(lib_source, encoding="utf-8")
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "check", "/dev/stdin"],
            input=main_source,
            capture_output=True,
            text=True,
            encoding="utf-8",
            cwd=tmp_path,
            check=False,
        )
        assert result.returncode == 0, result.stderr


class TestTypedArgParsingDirect:
    """In-process tests for execute(raw_args=...) typed CLI argument parsing.

    Subprocess tests in TestCmdRunEdgeCases exercise the same paths end-to-end
    but do not contribute to coverage measurement.  These direct tests call
    compile() + execute() without spawning a subprocess so that the new code
    in vera/codegen/api.py is traced by the coverage tool.
    """

    @staticmethod
    def _compile(source: str) -> object:
        """Compile a Vera source string and return the CompileResult."""
        import tempfile
        from vera.codegen import compile as codegen_compile
        with tempfile.NamedTemporaryFile(
            mode="w", suffix=".vera", delete=False, encoding="utf-8"
        ) as f:
            f.write(source)
            f.flush()
            path = f.name
        return codegen_compile(
            pipeline.typed(source, file=path), source=source, file=path)

    def test_string_arg_direct(self) -> None:
        """execute(raw_args=["hello"]) correctly allocates a String into WASM memory."""
        from vera.codegen import execute
        # Use IO.print so we can verify the string bytes were written correctly:
        # if _alloc_string_arg wrote the wrong bytes, IO.print would output
        # garbage rather than the original text.
        source = """\
public fn greet(@String -> @Unit)
  requires(true) ensures(true) effects(<IO>)
{ IO.print(@String.0) }
"""
        result = self._compile(source)
        exec_result = execute(result, fn_name="greet", raw_args=["hello"])  # type: ignore[arg-type]
        assert exec_result.stdout.strip() == "hello"

    def test_float_arg_direct(self) -> None:
        """execute(raw_args=["3.5"]) parses as f64 for Float64 parameters."""
        from vera.codegen import execute
        source = """\
public fn double(@Float64 -> @Float64)
  requires(true) ensures(true) effects(pure)
{ @Float64.0 + @Float64.0 }
"""
        result = self._compile(source)
        exec_result = execute(result, fn_name="double", raw_args=["3.5"])  # type: ignore[arg-type]
        assert exec_result.value == pytest.approx(7.0)

    def test_bool_arg_true_direct(self) -> None:
        """execute(raw_args=["true"]) parses as i32 1 for Bool parameters."""
        from vera.codegen import execute
        source = """\
public fn identity(@Bool -> @Bool)
  requires(true) ensures(true) effects(pure)
{ @Bool.0 }
"""
        result = self._compile(source)
        exec_result = execute(result, fn_name="identity", raw_args=["true"])  # type: ignore[arg-type]
        assert exec_result.value == 1

    def test_bool_arg_false_direct(self) -> None:
        """execute(raw_args=["false"]) parses as i32 0 for Bool parameters."""
        from vera.codegen import execute
        source = """\
public fn identity(@Bool -> @Bool)
  requires(true) ensures(true) effects(pure)
{ @Bool.0 }
"""
        result = self._compile(source)
        exec_result = execute(result, fn_name="identity", raw_args=["false"])  # type: ignore[arg-type]
        assert exec_result.value == 0

    def test_byte_arg_direct(self) -> None:
        """execute(raw_args=["65"]) parses as i32 for Byte parameters."""
        from vera.codegen import execute
        source = """\
public fn identity(@Byte -> @Byte)
  requires(true) ensures(true) effects(pure)
{ @Byte.0 }
"""
        result = self._compile(source)
        exec_result = execute(result, fn_name="identity", raw_args=["65"])  # type: ignore[arg-type]
        assert exec_result.value == 65

    def test_empty_raw_args_arity_error(self) -> None:
        """execute(raw_args=[]) with a function expecting 1 arg raises RuntimeError."""
        from vera.codegen import execute
        source = """\
public fn id(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.0 }
"""
        result = self._compile(source)
        with pytest.raises(RuntimeError, match="expects 1 argument"):
            execute(result, fn_name="id", raw_args=[])  # type: ignore[arg-type]

    def test_type_mismatch_error(self) -> None:
        """execute(raw_args=["abc"]) for an Int param raises RuntimeError."""
        from vera.codegen import execute
        source = """\
public fn id(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.0 }
"""
        result = self._compile(source)
        with pytest.raises(RuntimeError, match="not valid for parameter type"):
            execute(result, fn_name="id", raw_args=["abc"])  # type: ignore[arg-type]

    def test_fallback_wasm_type_direct(self) -> None:
        """execute(raw_args=...) with an unsupported wasm_type falls back to int()."""
        from vera.codegen import execute
        source = """\
public fn id(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.0 }
"""
        result = self._compile(source)
        # Spoof an unrecognised wasm_type tag to exercise the else-branch fallback
        # in execute() (raw_args parsing falls back to int()).  The underlying WASM
        # function still expects i64, and Python int maps to i64, so the call
        # remains valid and exec_result.value reflects the actual return.
        result.fn_param_types["id"] = ["unsupported_wasm_tag"]  # type: ignore[index]
        exec_result = execute(result, fn_name="id", raw_args=["42"])  # type: ignore[arg-type]
        assert exec_result.value == 42


class TestCmdVersion:
    """Tests for the vera version command."""

    def test_version_output(self, capsys: pytest.CaptureFixture[str]) -> None:
        """vera version prints 'vera X.Y.Z' on stdout."""
        import vera
        rc = cmd_version()
        assert rc == 0
        out = capsys.readouterr().out.strip()
        assert out == f"vera {vera.__version__}"

    def test_version_format(self, capsys: pytest.CaptureFixture[str]) -> None:
        """Output starts with 'vera ' followed by a semver-shaped string."""
        import re
        cmd_version()
        out = capsys.readouterr().out.strip()
        assert re.match(r"^vera \d+\.\d+\.\d+", out)

    def test_version_subprocess(self) -> None:
        """vera version works as a subprocess (covers --version and -V aliases)."""
        for flag in ("version", "--version", "-V"):
            result = subprocess.run(
                [sys.executable, "-m", "vera.cli", flag],
                capture_output=True, text=True,
                encoding="utf-8",
                check=False,
            )
            assert result.returncode == 0
            assert result.stdout.startswith("vera ")


class TestCmdQuiet:
    """Tests for the --quiet flag on vera check and vera verify."""

    def test_check_quiet_suppresses_ok(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """vera check --quiet suppresses the 'OK: ...' success line."""
        f = tmp_path / "quiet_check.vera"
        f.write_text(
            "public fn add(@Int, @Int -> @Int)\n"
            "  requires(true)\n"
            "  ensures(true)\n"
            "  effects(pure)\n"
            "{\n"
            "  @Int.0 + @Int.1\n"
            "}\n",
            encoding="utf-8",
        )
        rc = cmd_check(str(f), quiet=True)
        captured = capsys.readouterr()
        assert rc == 0
        assert "OK:" not in captured.out
        assert captured.out == ""

    def test_check_quiet_still_prints_errors(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """vera check --quiet still prints errors on failure."""
        f = tmp_path / "bad.vera"
        f.write_text("public fn bad(@Int -> @Int) { @Int.0 }\n", encoding="utf-8")
        rc = cmd_check(str(f), quiet=True)
        assert rc == 1
        captured = capsys.readouterr()
        assert captured.err != ""

    def test_verify_quiet_suppresses_ok(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """vera verify --quiet suppresses 'OK: ...' and 'Verification: ...' lines."""
        f = tmp_path / "quiet_verify.vera"
        f.write_text(
            "public fn add(@Int, @Int -> @Int)\n"
            "  requires(true)\n"
            "  ensures(true)\n"
            "  effects(pure)\n"
            "{\n"
            "  @Int.0 + @Int.1\n"
            "}\n",
            encoding="utf-8",
        )
        rc = cmd_verify(str(f), quiet=True)
        captured = capsys.readouterr()
        assert rc == 0
        assert "OK:" not in captured.out
        assert "Verification:" not in captured.out
        assert captured.out == ""

    def test_verify_quiet_still_prints_errors(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str]
    ) -> None:
        """vera verify --quiet still emits errors on stderr when file is invalid."""
        f = tmp_path / "bad_verify.vera"
        f.write_text("public fn bad(@Int -> @Int) { @Int.0 }\n", encoding="utf-8")
        rc = cmd_verify(str(f), quiet=True)
        assert rc == 1
        captured = capsys.readouterr()
        assert captured.out == ""
        assert captured.err != ""


class TestMainQuiet:
    """Dispatch-level tests for --quiet flag exercising the CLI entry point."""

    _GOOD_VERA = (
        "public fn add(@Int, @Int -> @Int)\n"
        "  requires(true)\n"
        "  ensures(true)\n"
        "  effects(pure)\n"
        "{\n"
        "  @Int.0 + @Int.1\n"
        "}\n"
    )
    _BAD_VERA = "public fn bad(@Int -> @Int) { @Int.0 }\n"

    def test_check_quiet_suppresses_ok(self, tmp_path: Path) -> None:
        """vera check --quiet produces no stdout on success."""
        f = tmp_path / "quiet.vera"
        f.write_text(self._GOOD_VERA, encoding="utf-8")
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "check", "--quiet", str(f)],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0
        assert result.stdout == ""

    def test_check_quiet_still_prints_errors(self, tmp_path: Path) -> None:
        """vera check --quiet still emits errors on stderr when the file is invalid."""
        f = tmp_path / "bad.vera"
        f.write_text(self._BAD_VERA, encoding="utf-8")
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "check", "--quiet", str(f)],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 1
        assert result.stderr != ""

    def test_verify_quiet_suppresses_ok(self, tmp_path: Path) -> None:
        """vera verify --quiet produces no stdout on success."""
        f = tmp_path / "quiet_verify.vera"
        f.write_text(self._GOOD_VERA, encoding="utf-8")
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "verify", "--quiet", str(f)],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0
        assert result.stdout == ""


class TestExplainSlots:
    """Tests for vera check --explain-slots."""

    _TWO_INT = (
        "public fn divide(@Int, @Int -> @Int)\n"
        "  requires(@Int.1 != 0)\n"
        "  ensures(true)\n"
        "  effects(pure)\n"
        "{\n"
        "  @Int.0 / @Int.1\n"
        "}\n"
    )
    _MIXED = (
        "public fn greet(@String, @Int -> @String)\n"
        "  requires(true)\n"
        "  ensures(true)\n"
        "  effects(pure)\n"
        "{\n"
        "  string_concat(@String.0, int_to_string(@Int.0))\n"
        "}\n"
    )
    _BAD = "public fn bad(@Int -> @Int) { @Int.0 }\n"
    _SINGLE = (
        "public fn negate(@Int -> @Int)\n"
        "  requires(true)\n"
        "  ensures(true)\n"
        "  effects(pure)\n"
        "{\n"
        "  -@Int.0\n"
        "}\n"
    )

    def test_two_same_type_params(self, tmp_path: Path) -> None:
        """Two @Int params: @Int.0 = param 2, @Int.1 = param 1."""
        f = tmp_path / "two_int.vera"
        f.write_text(self._TWO_INT, encoding="utf-8")
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "check", "--explain-slots", str(f)],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0
        out = result.stdout
        assert "Slot environments" in out
        assert "@Int.0  parameter 2 (last @Int)" in out
        assert "@Int.1  parameter 1 (first @Int)" in out

    def test_single_param_per_type(self, tmp_path: Path) -> None:
        """Single param: shown with 'only @T' label."""
        f = tmp_path / "single.vera"
        f.write_text(self._SINGLE, encoding="utf-8")
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "check", "--explain-slots", str(f)],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0
        out = result.stdout
        assert "Slot environments" in out
        assert "@Int.0  parameter 1 (only @Int)" in out

    def test_mixed_types(self, tmp_path: Path) -> None:
        """@String and @Int each appear once: independent slot counters."""
        f = tmp_path / "mixed.vera"
        f.write_text(self._MIXED, encoding="utf-8")
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "check", "--explain-slots", str(f)],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0
        out = result.stdout
        assert "@Int.0  parameter 2 (only @Int)" in out
        assert "@String.0  parameter 1 (only @String)" in out

    def test_json_output(self, tmp_path: Path) -> None:
        """--explain-slots --json includes slot_environments key."""
        f = tmp_path / "two_int.vera"
        f.write_text(self._TWO_INT, encoding="utf-8")
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "check", "--explain-slots", "--json", str(f)],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0
        parsed = json.loads(result.stdout)
        assert parsed["ok"] is True
        assert "slot_environments" in parsed
        envs = parsed["slot_environments"]
        assert len(envs) == 1
        slots = envs[0]["slots"]
        assert {"slot": "@Int.0", "type": "Int", "parameter": 2} in slots
        assert {"slot": "@Int.1", "type": "Int", "parameter": 1} in slots

    def test_no_output_on_error(self, tmp_path: Path) -> None:
        """Type error → no slot environments emitted."""
        f = tmp_path / "bad.vera"
        f.write_text(self._BAD, encoding="utf-8")
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "check", "--explain-slots", str(f)],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 1
        assert "Slot environments" not in result.stdout

    def test_no_output_on_error_json(self, tmp_path: Path) -> None:
        """Type error with --json → ok is False, no slot data emitted."""
        f = tmp_path / "bad.vera"
        f.write_text(self._BAD, encoding="utf-8")
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "check", "--explain-slots", "--json", str(f)],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 1
        parsed = json.loads(result.stdout)
        assert parsed["ok"] is False
        assert parsed["slot_environments"] == []

    def test_missing_file_json_explain_slots(self, tmp_path: Path) -> None:
        """Missing file with --explain-slots --json → slot_environments: [] in output."""
        missing = tmp_path / "does_not_exist.vera"
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "check", "--explain-slots", "--json", str(missing)],
            capture_output=True, text=True,
            encoding="utf-8",
            check=False,
        )
        assert result.returncode == 1
        parsed = json.loads(result.stdout)
        assert parsed["ok"] is False
        assert parsed["slot_environments"] == []

    def test_inprocess_two_int(self, tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
        """In-process: cmd_check with explain_slots=True produces slot table."""
        f = tmp_path / "two_int.vera"
        f.write_text(self._TWO_INT, encoding="utf-8")
        rc = cmd_check(str(f), explain_slots=True)
        assert rc == 0
        captured = capsys.readouterr()
        assert "@Int.0  parameter 2 (last @Int)" in captured.out
        assert "@Int.1  parameter 1 (first @Int)" in captured.out

    def test_inprocess_single_param(self, tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
        """In-process: single param per type shows 'only @T' label."""
        f = tmp_path / "single.vera"
        f.write_text(self._SINGLE, encoding="utf-8")
        rc = cmd_check(str(f), explain_slots=True)
        assert rc == 0
        captured = capsys.readouterr()
        assert "only @Int" in captured.out

    def test_inprocess_mixed_types(self, tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
        """In-process: mixed types each show 'only @T' label."""
        f = tmp_path / "mixed.vera"
        f.write_text(self._MIXED, encoding="utf-8")
        rc = cmd_check(str(f), explain_slots=True)
        assert rc == 0
        captured = capsys.readouterr()
        assert "only @String" in captured.out
        assert "only @Int" in captured.out

    def test_inprocess_json(self, tmp_path: Path) -> None:
        """In-process: as_json=True includes slot_environments in result dict."""
        import io
        from contextlib import redirect_stdout
        f = tmp_path / "two_int.vera"
        f.write_text(self._TWO_INT, encoding="utf-8")
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = cmd_check(str(f), as_json=True, explain_slots=True)
        assert rc == 0
        parsed = json.loads(buf.getvalue())
        assert "slot_environments" in parsed
        assert len(parsed["slot_environments"]) == 1
        slots = parsed["slot_environments"][0]["slots"]
        assert any(s["slot"] == "@Int.0" and s["parameter"] == 2 for s in slots)

    def test_inprocess_generic_param(self, tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
        """In-process: generic type param like @Option<Int> gets correct slot name."""
        src = (
            "public fn unwrap_or(@Option<Int>, @Int -> @Int)\n"
            "  requires(true)\n"
            "  ensures(true)\n"
            "  effects(pure)\n"
            "{\n"
            "  match @Option<Int>.0 {\n"
            "    Some(@Int) -> @Int.0,\n"
            "    None -> @Int.0\n"
            "  }\n"
            "}\n"
        )
        f = tmp_path / "generic.vera"
        f.write_text(src, encoding="utf-8")
        rc = cmd_check(str(f), explain_slots=True)
        assert rc == 0
        captured = capsys.readouterr()
        assert "@Option<Int>.0" in captured.out

    def test_inprocess_three_same_type(self, tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
        """In-process: three params of same type produces 'N from last' label."""
        src = (
            "public fn triple(@Int, @Int, @Int -> @Int)\n"
            "  requires(true)\n"
            "  ensures(true)\n"
            "  effects(pure)\n"
            "{\n"
            "  @Int.0 + @Int.1 + @Int.2\n"
            "}\n"
        )
        f = tmp_path / "triple.vera"
        f.write_text(src, encoding="utf-8")
        rc = cmd_check(str(f), explain_slots=True)
        assert rc == 0
        captured = capsys.readouterr()
        assert "last @Int" in captured.out
        assert "2 from last @Int" in captured.out
        assert "first @Int" in captured.out

    def test_inprocess_alias_argument_is_resolved(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """A parameter written `@Option<Cnt>` is tabled as `Option<Int>`.

        The table is a NAMING answer, so it reports what the CHECKER bound
        (#1208): THE renderer keeps the head syntactic and RESOLVES the type
        arguments, so an alias in argument position collapses.  A table that
        still said `Option<Cnt>` would be naming a stack no other subsystem
        agrees with — the body's `@Option<Int>.0` resolves against
        `Option<Int>`, and that is what the user has to be told.
        """
        src = (
            "type Cnt = Int;\n"
            "\n"
            "public fn f(@Option<Cnt> -> @Int)\n"
            "  requires(true)\n"
            "  ensures(true)\n"
            "  effects(pure)\n"
            "{\n"
            "  match @Option<Int>.0 {\n"
            "    Some(@Int) -> @Int.0,\n"
            "    None -> 0 - 1\n"
            "  }\n"
            "}\n"
        )
        f = tmp_path / "alias_arg.vera"
        f.write_text(src, encoding="utf-8")
        rc = cmd_check(str(f), explain_slots=True)
        assert rc == 0
        out = capsys.readouterr().out
        assert "@Option<Int>.0  parameter 1 (only @Option<Int>)" in out
        # The signature line echoes the SOURCE spelling (what was written);
        # the slot lines must not offer it as a key, because it is not one.
        assert "@Option<Cnt>.0" not in out

    def test_inprocess_forall_var_shadows_a_module_alias(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """A `forall<T>` parameter is named in the FUNCTION's scope (#1208).

        `T` here is both a module alias (`= Int`) and the function's own type
        parameter, and the type parameter SHADOWS the alias — that is the
        checker's branch order, so the checker binds two distinct stacks,
        `Option<Int>` (parameter 1) and `Option<T>` (parameter 2).  Named
        against the bare module environment the shadow is invisible: `T`
        resolves to `Int`, the two parameters merge into one `Option<Int>`
        stack, and the table tells the user `@Option<Int>.0` is parameter 2
        when the checker resolves it to parameter 1.  Wrong, not merely
        vague — which is why the function's own type parameters have to
        enter the environment the table is rendered against.
        """
        src = (
            "type T = Int;\n"
            "\n"
            "public forall<T> fn g(@Option<Int>, @Option<T> -> @Int)\n"
            "  requires(true)\n"
            "  ensures(true)\n"
            "  effects(pure)\n"
            "{\n"
            "  match @Option<Int>.0 {\n"
            "    Some(@Int) -> @Int.0,\n"
            "    None -> 0 - 1\n"
            "  }\n"
            "}\n"
        )
        f = tmp_path / "shadow.vera"
        f.write_text(src, encoding="utf-8")
        rc = cmd_check(str(f), explain_slots=True)
        assert rc == 0
        out = capsys.readouterr().out
        assert "@Option<Int>.0  parameter 1 (only @Option<Int>)" in out
        assert "@Option<T>.0  parameter 2 (only @Option<T>)" in out

    _WHERE_HELPER = (
        "public fn outer(@Int -> @Int)\n"
        "  requires(true)\n"
        "  ensures(true)\n"
        "  effects(pure)\n"
        "{\n"
        "  helper(@Int.0, 2)\n"
        "}\n"
        "where {\n"
        "  fn helper(@Int, @Int -> @Int)\n"
        "    requires(true)\n"
        "    ensures(true)\n"
        "    effects(pure)\n"
        "  {\n"
        "    @Int.1 - @Int.0\n"
        "  }\n"
        "}\n"
    )

    def test_inprocess_where_helper_gets_its_own_table(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """A `where`-block helper is tabled too (#1217).

        A helper resets the slot namespace, so its De Bruijn ordering is a
        separate question from its parent's — and the parent's table answers
        nothing about it.  Printing only top-level functions left the shape
        where De Bruijn confusion is MOST likely (two same-typed helper
        parameters, read in the parent's mental model) with no table at all.
        """
        f = tmp_path / "where_helper.vera"
        f.write_text(self._WHERE_HELPER, encoding="utf-8")
        rc = cmd_check(str(f), explain_slots=True)
        assert rc == 0
        out = capsys.readouterr().out
        assert "fn outer(@Int -> @Int)" in out
        assert "where fn helper(@Int, @Int -> @Int)" in out
        # The helper's OWN stack: two @Int parameters, De Bruijn ordered.
        assert "@Int.0  parameter 2 (last @Int)" in out
        assert "@Int.1  parameter 1 (first @Int)" in out

    def test_where_helper_table_is_in_the_json_too(
        self, tmp_path: Path,
    ) -> None:
        """The JSON surface gains the helper, qualified by its parent."""
        import io
        from contextlib import redirect_stdout

        f = tmp_path / "where_helper.vera"
        f.write_text(self._WHERE_HELPER, encoding="utf-8")
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = cmd_check(str(f), as_json=True, explain_slots=True)
        assert rc == 0
        envs = json.loads(buf.getvalue())["slot_environments"]
        by_name = {e["function"]: e for e in envs}
        assert set(by_name) == {"outer", "outer.helper"}
        assert {"slot": "@Int.0", "type": "Int", "parameter": 2} in (
            by_name["outer.helper"]["slots"])

    def test_where_helper_inherits_the_parents_forall_vars(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str],
    ) -> None:
        """The helper's table is narrowed by the ENCLOSING `forall` (#1217).

        `T` is both a module alias (`= Int`) and the parent's type parameter,
        and a helper sees its parent's type variables — the checker saves and
        restores ONE type-parameter map rather than replacing it.  Rendered
        against the bare module environment, `T` in the helper resolves to
        `Int`, the helper's two parameters merge into one `Option<Int>` stack,
        and neither `@Option<T>` row exists at all.

        The helper declares its two parameters in the OPPOSITE order from its
        parent (PR #1224 review), so its table is DISTINGUISHABLE from the
        parent's: a printer that echoed the enclosing function's table under
        the helper's heading would satisfy assertions written against the same
        order, and fails these.
        """
        src = (
            "type T = Int;\n"
            "\n"
            "public forall<T> fn outer(@Option<Int>, @Option<T> -> @Int)\n"
            "  requires(true)\n"
            "  ensures(true)\n"
            "  effects(pure)\n"
            "{\n"
            "  helper(@Option<T>.0, @Option<Int>.0)\n"
            "}\n"
            "where {\n"
            "  fn helper(@Option<T>, @Option<Int> -> @Int)\n"
            "    requires(true)\n"
            "    ensures(true)\n"
            "    effects(pure)\n"
            "  {\n"
            "    0\n"
            "  }\n"
            "}\n"
        )
        f = tmp_path / "where_shadow.vera"
        f.write_text(src, encoding="utf-8")
        rc = cmd_check(str(f), explain_slots=True)
        assert rc == 0
        out = capsys.readouterr().out
        parent_block, helper_block = out.split("where fn helper")
        # The parent's own order, as the control the helper must differ from.
        assert "@Option<Int>.0  parameter 1 (only @Option<Int>)" in parent_block
        assert "@Option<T>.0  parameter 2 (only @Option<T>)" in parent_block
        # The helper's, reversed.
        assert "@Option<T>.0  parameter 1 (only @Option<T>)" in helper_block
        assert "@Option<Int>.0  parameter 2 (only @Option<Int>)" in helper_block


class TestCmdServe:
    """#305: `vera serve file.vera [--port N]` — validation-error paths.

    The running-server behaviour (round-trips, contract-violation → 500,
    isolation) is covered end-to-end in tests/test_serve.py against
    make_server; these tests pin the CLI surface: compile-pipeline
    errors and handler validation exit 1 with a clean message before
    any socket is bound.
    """

    def test_serve_missing_file(self, capsys) -> None:
        from vera.cli import cmd_serve

        code = cmd_serve("/nonexistent/prog.vera")
        assert code == 1
        assert "not found" in capsys.readouterr().err.lower()

    def test_serve_type_error_exits_before_binding(
        self, tmp_path, capsys,
    ) -> None:
        from vera.cli import cmd_serve

        bad = tmp_path / "bad.vera"
        bad.write_text(
            'public fn handle(@Request -> @Response)\n'
            '  requires(true) ensures(true) effects(<HttpServer>)\n'
            '{ "not a response" }\n',
            encoding="utf-8",
        )
        code = cmd_serve(str(bad))
        assert code == 1

    def test_serve_missing_handler_message(self, tmp_path, capsys) -> None:
        from vera.cli import cmd_serve

        prog = tmp_path / "nohandle.vera"
        prog.write_text(
            "public fn main(-> @Int)\n"
            "  requires(true) ensures(true) effects(pure)\n"
            "{ 0 }\n",
            encoding="utf-8",
        )
        code = cmd_serve(str(prog))
        assert code == 1
        err = capsys.readouterr().err
        assert "handle" in err


class TestVisitErrorUnwrapChain:
    """The transform() boundary must unwrap ARBITRARILY nested VisitError
    chains (PR #968 review): a VeraError raised inside a nested transformer
    (e.g. _parse_interp_expr's inner VeraTransformer running within the outer
    transformer's token callback) gets wrapped once per boundary crossed."""

    def test_double_wrapped_vera_error_unwraps(self) -> None:
        from lark.exceptions import VisitError
        from vera.errors import Diagnostic, SourceLocation, TransformError
        from vera.transform import _unwrap_visit_error

        inner = TransformError(Diagnostic(
            description="x", location=SourceLocation(),
            error_code="E009"))
        once = VisitError("STRING_LIT", None, inner)
        twice = VisitError("STRING_LIT", None, once)
        assert _unwrap_visit_error(twice) is inner
        assert _unwrap_visit_error(once) is inner

    def test_non_vera_error_returns_none(self) -> None:
        from lark.exceptions import VisitError
        from vera.transform import _unwrap_visit_error

        assert _unwrap_visit_error(
            VisitError("RULE", None, ValueError("not ours"))) is None


class TestNatNarrowingCliThreading820:
    """#820 CLI threading: ``cmd_compile`` / ``cmd_run`` pass the checker's
    ``expr_target_types`` side-table into codegen, so an @Int -> @Nat narrowing
    at a per-component target site (here an ``@Array<Nat>`` element) is
    runtime-guarded.  Codegen does NOT recompute that table, so nulling either
    kwarg drops the guard: ``vera run`` of an element narrowing at -1 silently
    stores the negative (exit 0) instead of trapping — a soundness hole
    invisible to a lower-level compile helper, so these drive the real CLI
    entry points end-to-end.  (On the u64 `Nat` the exemplar was the widening
    dual, a `@Nat` above i64.MAX into an ``@Array<Int>`` element; a widening
    checks nothing now.)

    Two of the four cli.py threading sites cannot be killed by a behavioural
    test, and their tests below are honest *surface* pins rather than
    mutation-killers:

    * ``cmd_verify`` (its ``expr_target_types`` kwarg): ``verify()`` has a #747
      fallback (``verifier.py``: ``if expr_target_types is None: ... =
      _arts.expr_target_types``) that recomputes the identical table from its own
      typecheck when the caller passes ``None`` — deliberately, so a bare
      ``verify()`` matches the CLI path.  Nulling cmd_verify's kwarg is therefore
      behaviourally inert; ``test_verify_json_array_elem_records_the_narrowing``
      pins the ``verify --json`` #820 surface but does not distinguish that
      mutation.

    * ``cmd_serve`` (its ``expr_target_types`` kwarg): a request-driven widening
      trap is not feasible cheaply — (1) the only serve harness compiles via
      ``_compile_ok`` (plain ``_compile``, which does not thread the table) so it
      cannot distinguish the mutation; (2) ``cmd_serve`` blocks in
      ``serve_forever`` with no in-process stop hook a test can reach; and (3)
      ``handle(Request -> Response)`` has no @Int parameter, so routing a
      negative value to a #820 site from an HTTP request has no cheap
      plumbing.  No test
      here covers it — the honest residual, reported rather than faked.
    """

    # Array-element @Int -> @Nat narrowing (a #820 target-type-guarded site):
    # the element store is guarded only when codegen receives
    # ``expr_target_types`` (which recovers the ``Array<Nat>`` element type).
    # Store-only: nothing reads the element back, so no read-side guard can
    # stand in for the store's.
    _NARROW = (
        "public fn ae(@Int -> @Int)\n"
        "  requires(true) ensures(true) effects(pure)\n"
        "{ let @Array<Nat> = [@Int.0]; 1 }\n"
    )
    # Control: a @Nat-source element is no narrowing — no guard, no nat_bind
    # obligation — so a guard assertion cannot pass via unrelated codegen.
    _CONTROL = (
        "public fn ae(@Nat -> @Int)\n"
        "  requires(true) ensures(true) effects(pure)\n"
        "{ let @Array<Nat> = [@Nat.0]; 1 }\n"
    )

    @staticmethod
    def _write(tmp_path: Path, source: str) -> str:
        p = tmp_path / "widen.vera"
        p.write_text(source, encoding="utf-8")
        return str(p)

    @staticmethod
    def _wat_function(wat: str, name: str) -> str:
        """Slice the ``(func $:name ...)`` s-expression out of a WAT module by
        paren-matching, so a guard assertion is scoped to that function rather
        than the runtime prelude (which has its own unrelated traps)."""
        start = wat.index(f"(func $:{name} ")
        depth = 0
        for i in range(start, len(wat)):
            if wat[i] == "(":
                depth += 1
            elif wat[i] == ")":
                depth -= 1
                if depth == 0:
                    return wat[start:i + 1]
        raise AssertionError(f"unbalanced WAT for ${name}")

    # ---- cmd_run: nulling its expr_target_types silently stores -1 ----

    def test_run_array_elem_narrowing_traps_at_minus_one(self, tmp_path) -> None:
        path = self._write(tmp_path, self._NARROW)
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "run", path,
             "--fn", "ae", "--", "-1"],
            capture_output=True, text=True, encoding="utf-8",
            check=False,
        )
        # Nulling cmd_run's expr_target_types drops the element guard: this run
        # returns 1 with exit 0 instead of trapping.
        assert result.returncode != 0, result.stdout
        # Assert the guard's own message so a run that traps for some OTHER
        # reason (and so would not prove the element guard is threaded) fails
        # here.
        combined = result.stdout + result.stderr
        assert "Negative value bound into a @Nat slot" in combined, combined

    def test_run_array_elem_narrowing_in_range_exact(self, tmp_path) -> None:
        # In-range control (42 -> exit 0, prints 1) so the trap test above
        # cannot pass via an unrelated failure to run the program at all.
        path = self._write(tmp_path, self._NARROW)
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "run", path,
             "--fn", "ae", "--", "42"],
            capture_output=True, text=True, encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0, result.stderr
        assert result.stdout.strip() == "1", result.stdout

    # ---- cmd_compile: nulling its expr_target_types drops the WAT guard ----

    def test_compile_wat_array_elem_emits_narrowing_guard(self, tmp_path) -> None:
        # The narrowing guard is a negative-i64 sign-bit check (`i64.lt_s`)
        # whose taken branch signals `nat_guard` through `vera.trap` and then
        # falls into a trapping `unreachable`; it appears in the emitted `$ae`
        # function only when cmd_compile threads expr_target_types.  Pin both
        # halves: `i64.lt_s` alone would stay green if the signal were
        # dropped.
        path = self._write(tmp_path, self._NARROW)
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "compile", "--wat", path],
            capture_output=True, text=True, encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0, result.stderr
        body = self._wat_function(result.stdout, "ae")
        assert "i64.lt_s" in body, body
        # The signal carrying THIS kind's code, not merely some `vera.trap`
        # call — the overflow guard's signal would match a bare substring.
        from vera.trap_registry import signal_call_pattern
        assert signal_call_pattern("nat_guard").search(body), body

    def test_compile_wat_no_narrowing_control_lacks_guard(self, tmp_path) -> None:
        # Control: a @Nat-source array carries no `i64.lt_s` sign-bit guard in
        # `$ae`, pinning the guard above to the narrowing rather than to array
        # codegen in general.
        path = self._write(tmp_path, self._CONTROL)
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "compile", "--wat", path],
            capture_output=True, text=True, encoding="utf-8",
            check=False,
        )
        assert result.returncode == 0, result.stderr
        assert "i64.lt_s" not in self._wat_function(result.stdout, "ae")

    # ---- cmd_verify: surface pin (the :270 kwarg is inert — see docstring) ----

    def test_verify_json_array_elem_records_the_narrowing(self, tmp_path) -> None:
        # Pins the `vera verify --json` #820 surface: the array-element
        # narrowing of an unconstrained `@Int` is reported as exactly one
        # `nat_bind` obligation, refuted (E503).  This does NOT kill the
        # cmd_verify threading mutation — verify()'s #747 fallback recomputes the
        # table from None — but guards the reported obligation stream.
        path = self._write(tmp_path, self._NARROW)
        result = subprocess.run(
            [sys.executable, "-m", "vera.cli", "verify", "--json", path],
            capture_output=True, text=True, encoding="utf-8",
            check=False,
        )
        parsed = json.loads(result.stdout)
        binds = [(o["status"], o.get("error_code")) for o in parsed["obligations"]
                 if o["kind"] == "nat_bind"]
        assert binds == [("violated", "E503")], parsed["obligations"]
