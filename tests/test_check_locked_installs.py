"""The workflows take their tools from ``uv.lock`` (scripts/check_locked_installs.py).

On 10 December 2026 ruff 0.17.7 failed every open pull request's lint job on
code none of them touched: CI installed with ``pip install -e ".[dev]"``,
which took the newest ruff the dev extra's range allowed, not the lock's
0.17.6.  CI now takes its tools from the lock, and the gate refuses an
install that resolves a version at run time unless its step carries a
``# lock-exempt: <reason>`` comment.

The gate reads a workflow as the runner does (PyYAML, then a shell's
splitting, then ``shlex``) and decides by an allow-list, so a spelling it
does not recognise is refused.  The table below holds one row per spelling,
by verdict: the next spelling found is a row, not a fix.
"""

from __future__ import annotations

import importlib.util
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest

ROOT = Path(__file__).resolve().parent.parent
SCRIPT = ROOT / "scripts" / "check_locked_installs.py"
WORKFLOWS = ROOT / ".github" / "workflows"


def _load() -> Any:
    spec = importlib.util.spec_from_file_location("check_locked_installs", SCRIPT)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


cli = _load()

HEAD = "on: push\njobs:\n  job:\n    runs-on: ubuntu-24.04\n    steps:\n"


def _workflow(steps: str) -> str:
    """A workflow whose one job runs ``steps``, YAML at the steps' indent."""
    return HEAD + steps


def _run(value: str) -> str:
    """A workflow with one step whose ``run:`` key is followed by ``value``
    exactly as written, so the table can spell it in any YAML form."""
    return _workflow(f"      - name: step\n        run: {value}\n")


def _refusals(text: str) -> list[Any]:
    return cli.check_text(text, "wf.yml")[0]


# ---------------------------------------------------------------------------
# The instances: the install that let ruff 0.17.7 in, and the three spellings
# the first review found passing
# ---------------------------------------------------------------------------


def test_repro_the_dev_extra_installed_by_pip_is_refused() -> None:
    """The install every gating job ran on 10 December 2026."""
    (refusal,) = _refusals(_run('pip install -e ".[dev]"'))
    assert refusal.line == 7
    assert "-e" in refusal.reason


def test_repro_a_quoted_yaml_scalar_is_read_as_the_runner_reads_it() -> None:
    """Review 4879353516: ``run: 'pip install ruff'`` was one word to the
    gate's own lexer, and passed."""
    assert len(_refusals(_run("'pip install ruff'"))) == 1
    assert len(_refusals(_run('"pip install ruff"'))) == 1


@pytest.mark.parametrize("spelling", ["pip install --requirement=requirements.txt",
                                      "pip install -rrequirements.txt"])
def test_repro_an_attached_requirements_file_is_refused(spelling: str) -> None:
    """Review 4879353535: the attached spellings of ``-r`` passed."""
    assert len(_refusals(_run(spelling))) == 1


def test_repro_uv_run_with_an_extra_requirement_is_refused() -> None:
    """Review 4879353546: ``--with`` resolves outside the lock, and
    ``--locked`` passed it."""
    assert len(_refusals(_run("uv run --locked --with \"ruff>0.17.6\" ruff check ."))) == 1
    assert len(_refusals(_run("uv run --no-sync --with ruff==0.17.6 ruff check ."))) == 1


def test_repro_the_lock_install_passes() -> None:
    text = _workflow(
        "      - name: Install dependencies\n"
        "        shell: bash\n"
        "        run: |\n"
        "          pip install \"uv==0.13.13\"\n"
        "          uv sync --locked --extra dev --python \"$(python -c 'import sys; print(sys.executable)')\"\n"
        "          uv pip install --upgrade -e .\n"
        "          uv run --no-sync python -c \"import sysconfig; print(sysconfig.get_path('scripts'))\" >> \"$GITHUB_PATH\"\n"
    )
    assert _refusals(text) == []


# ---------------------------------------------------------------------------
# The table: one spelling a row, by verdict
# ---------------------------------------------------------------------------

#: (the text after ``run: ``, refused?).  YAML spellings first, then each
#: installer's forms.
SPELLINGS = [
    # YAML: the runner's string, however it is spelled
    pytest.param("pip install ruff", True, id="yaml-plain"),
    pytest.param("'pip install ruff'", True, id="yaml-single-quoted"),
    pytest.param('"pip install ruff"', True, id="yaml-double-quoted"),
    pytest.param('"pip install \\"ruff\\""', True, id="yaml-double-quoted-escapes"),
    pytest.param("|\n          echo hi\n          pip install ruff", True, id="yaml-block-literal"),
    pytest.param(">\n          pip install\n          ruff", True, id="yaml-folded"),
    pytest.param("|-\n          pip install \\\n            ruff", True, id="shell-line-continuation"),
    pytest.param("'pip install ruff==0.17.6'", False, id="yaml-quoted-pinned"),
    # the shell's splitting
    pytest.param("echo ok && pip install ruff", True, id="after-and"),
    pytest.param("echo ok; pip install ruff", True, id="after-semicolon"),
    pytest.param("false || pip install ruff", True, id="after-or"),
    pytest.param("(cd x && pip install ruff)", True, id="in-a-subshell"),
    pytest.param('echo "$(pip install ruff)"', True, id="in-a-substitution"),
    pytest.param("bash -c 'pip install ruff'", True, id="in-bash-c"),
    pytest.param("FOO=1 pip install ruff", True, id="after-an-assignment"),
    pytest.param("env FOO=1 pip install ruff", True, id="after-env"),
    pytest.param("if true; then pip install ruff; fi", True, id="in-an-if"),
    pytest.param("pip install ruff 2>&1 | tee log", True, id="with-a-redirect"),
    pytest.param('echo "pip install x"', False, id="echoed-not-run"),
    pytest.param("|\n          # pip install ruff\n          echo ok", False, id="a-comment-line"),
    pytest.param("echo ok  # pip install ruff", False, id="a-trailing-comment"),
    pytest.param('|\n          echo "a # b" && pip install ruff==0.17.6', False, id="a-hash-in-quotes"),
    pytest.param("|\n          echo 'a # b' && pip install ruff", True, id="an-install-after-a-hash-in-quotes"),
    pytest.param('echo "a # b"', True, id="yaml-plain-comment-cuts-the-command-unreadable"),
    pytest.param("|\n          cat <<EOF\n          pip install ruff\n          EOF", True,
                 id="a-here-document-is-unreadable"),
    # pip, by every path to it
    pytest.param('pip install -e ".[dev]"', True, id="pip-editable-extra"),
    pytest.param("pip install -e .", True, id="pip-editable"),
    pytest.param("pip install -e.", True, id="pip-editable-attached"),
    pytest.param("pip install --editable=.", True, id="pip-editable-long-attached"),
    pytest.param("pip install .", True, id="pip-path"),
    pytest.param("pip install -r requirements.txt", True, id="pip-requirements-apart"),
    pytest.param("pip install -rrequirements.txt", True, id="pip-requirements-attached"),
    pytest.param("pip install --requirement=requirements.txt", True, id="pip-requirements-long-attached"),
    pytest.param("pip install --requirement requirements.txt", True, id="pip-requirements-long-apart"),
    pytest.param("pip install -c constraints.txt ruff==0.17.6", True, id="pip-constraints"),
    pytest.param("pip install --index-url=https://example.invalid/simple ruff==0.17.6", True,
                 id="pip-unrecognised-option"),
    pytest.param("pip install ruff", True, id="pip-bare-name"),
    pytest.param('pip install "uv>=0.5,<2"', True, id="pip-range"),
    pytest.param("pip install ruff~=0.17.6", True, id="pip-compatible-release"),
    pytest.param("pip install ruff==0.17.*", True, id="pip-wildcard"),
    pytest.param('pip install "veralang[lsp]>=0.2"', True, id="pip-extra-with-a-range"),
    pytest.param("pip install https://example.invalid/ruff-0.17.6.tar.gz", True, id="pip-url"),
    pytest.param("pip install ruff@https://example.invalid/r.whl", True, id="pip-direct-reference"),
    pytest.param("pip install dist/*.whl", True, id="pip-built-wheel"),
    pytest.param("pip install", True, id="pip-nothing"),
    pytest.param("pip frobnicate", True, id="pip-unknown-subcommand"),
    pytest.param("pip download ruff", True, id="pip-download-unpinned"),
    pytest.param("pip3 install ruff", True, id="pip3"),
    pytest.param("python -m pip install build twine", True, id="python-m-pip-unpinned"),
    pytest.param("python3 -m pip install ruff", True, id="python3-m-pip"),
    pytest.param('"$RUNNER_TEMP/v/bin/python" -m pip install x', True, id="a-venv-python-m-pip"),
    pytest.param("C:/py/python.exe -m pip install x", True, id="python-exe-m-pip"),
    pytest.param("pip install -e . && pip install pip-audit==2.10.1", True, id="the-first-of-two"),
    pytest.param('pip install "uv==0.13.13"', False, id="pip-exact"),
    pytest.param("pip install build==1.6.1 twine==7.0.0", False, id="pip-two-exact"),
    pytest.param('pip install "veralang[lsp]==0.2.11"', False, id="pip-extra-exact"),
    pytest.param("python -m pip install build==1.6.1", False, id="python-m-pip-exact"),
    pytest.param("pip install --upgrade --no-cache-dir pip==25.3", False, id="pip-known-options"),
    pytest.param("pip list", False, id="pip-list"),
    pytest.param("python -m pip --version", False, id="pip-version"),
    # uv
    pytest.param("uv sync --extra dev", True, id="uv-sync-unlocked"),
    pytest.param("uv sync --locked --upgrade", True, id="uv-sync-upgrade"),
    pytest.param("uv sync --locked --upgrade-package ruff", True, id="uv-sync-upgrade-package"),
    pytest.param("uv sync --locked --extra dev", False, id="uv-sync-locked"),
    pytest.param("uv sync --frozen --extra=dev", False, id="uv-sync-frozen-attached"),
    pytest.param("uv sync --locked --extra mutation --python 3.12", False, id="uv-sync-mutation"),
    pytest.param("uv run pytest", True, id="uv-run-unlocked"),
    pytest.param('uv run --locked --with "ruff>0.17.6" ruff check .', True, id="uv-run-with"),
    pytest.param("uv run --locked --with=ruff ruff check .", True, id="uv-run-with-attached"),
    pytest.param("uv run --locked --with-requirements r.txt pytest", True, id="uv-run-with-requirements"),
    pytest.param("uv run --no-sync --with ruff==0.17.6 ruff", True, id="uv-run-no-sync-with"),
    pytest.param("uv run --locked --upgrade pytest", True, id="uv-run-upgrade"),
    pytest.param("uv run --no-sync pip install ruff", True, id="uv-run-runs-an-install"),
    pytest.param("uv run --locked pytest", False, id="uv-run-locked"),
    pytest.param("uv run --no-sync python -V", False, id="uv-run-no-sync"),
    pytest.param("uv pip install --upgrade -e .", False, id="uv-pip-the-runtime-line"),
    pytest.param("uv pip install -U -e .", False, id="uv-pip-the-runtime-line-short"),
    pytest.param("uv pip install -e . --upgrade", False, id="uv-pip-the-runtime-line-reordered"),
    pytest.param('uv pip install --upgrade -e ".[dev]"', True, id="uv-pip-runtime-line-with-an-extra"),
    pytest.param("uv pip install -e .", True, id="uv-pip-project-without-upgrade"),
    pytest.param("uv pip install --upgrade -e . ruff", True, id="uv-pip-runtime-line-plus-a-tool"),
    pytest.param("pip install --upgrade -e .", True, id="pip-not-uv-pip-the-runtime-line"),
    pytest.param("uv pip install ruff", True, id="uv-pip-unpinned"),
    pytest.param("uv pip install ruff==0.17.6", False, id="uv-pip-exact"),
    pytest.param("uv lock --check", False, id="uv-lock-check"),
    pytest.param("uv lock", False, id="uv-lock"),
    pytest.param("uv lock --upgrade", True, id="uv-lock-upgrade"),
    pytest.param("uv tool install ruff", True, id="uv-tool-install-unpinned"),
    pytest.param("uv tool install ruff==0.17.6", False, id="uv-tool-install-exact"),
    pytest.param("uv tool run ruff check .", True, id="uv-tool-run-unpinned"),
    pytest.param("uvx ruff check .", True, id="uvx-unpinned"),
    pytest.param("uvx --with x ruff@0.17.6 check .", True, id="uvx-with"),
    pytest.param("uvx ruff@0.17.6 check .", False, id="uvx-exact"),
    pytest.param("uv python install 3.12", True, id="uv-unknown-subcommand"),
    pytest.param("uv --version", False, id="uv-version"),
    pytest.param("uv venv", False, id="uv-venv"),
    # pipx
    pytest.param("pipx install ruff", True, id="pipx-unpinned"),
    pytest.param("pipx run ruff", True, id="pipx-run"),
    pytest.param("pipx install ruff==0.17.6", False, id="pipx-exact"),
    # npm and npx
    pytest.param("npx c8 report", True, id="npx-unpinned"),
    pytest.param("npx c8@^12 report", True, id="npx-range"),
    pytest.param("npx --yes c8 report", True, id="npx-option-then-unpinned"),
    pytest.param("npx -p c8 c8 report", True, id="npx-package-unpinned"),
    pytest.param("npx c8@12.0.0 report", False, id="npx-exact"),
    pytest.param("npx --yes c8@12.0.0 report", False, id="npx-option-then-exact"),
    pytest.param("npx -p c8@12.0.0 c8 report", False, id="npx-package-exact"),
    pytest.param("npx @scope/tool@1.2.3", False, id="npx-scoped-exact"),
    pytest.param("npm install", True, id="npm-install"),
    pytest.param("npm i c8", True, id="npm-i"),
    pytest.param("npm exec c8 report", True, id="npm-exec-unpinned"),
    pytest.param("npm frobnicate", True, id="npm-unknown-subcommand"),
    pytest.param("npm ci", False, id="npm-ci"),
    pytest.param("npm run check", False, id="npm-run"),
    pytest.param("npm audit --omit=dev", False, id="npm-audit"),
    # other installers
    pytest.param("yarn install", True, id="yarn"),
    pytest.param("poetry install", True, id="poetry"),
    pytest.param("conda install ruff", True, id="conda"),
    pytest.param("sudo apt-get install -y jq", True, id="apt-get-install"),
    pytest.param("apt-get update", False, id="apt-get-update"),
    # not installers
    pytest.param("pytest -v", False, id="not-an-install"),
    pytest.param("python -m build", False, id="python-m-build"),
    pytest.param("pip-audit --skip-editable", False, id="a-program-named-like-pip"),
]


@pytest.mark.parametrize(("value", "refused"), SPELLINGS)
def test_each_spelling_by_verdict(value: str, refused: bool) -> None:
    assert bool(_refusals(_run(value))) is refused, [str(r) for r in _refusals(_run(value))]


# ---------------------------------------------------------------------------
# The repository's workflows
# ---------------------------------------------------------------------------


def test_the_repositorys_workflows_pass() -> None:
    assert cli.check() == []


def test_the_script_exits_zero_on_the_repository() -> None:
    result = subprocess.run(
        [sys.executable, str(SCRIPT)], capture_output=True, text=True, encoding="utf-8", check=False,
    )
    assert result.returncode == 0, result.stderr


def test_every_lock_install_resolves_the_runtime_dependencies_as_a_user_does() -> None:
    """The maintainer's rule: the tools come from the lock, the runtime
    dependencies (z3-solver, wasmtime, lark) as a user's ``pip install
    veralang`` resolves them.  So every step that syncs the dev extra from
    the lock re-resolves the project's own dependencies on the next line,
    before anything puts the environment on PATH."""
    import yaml

    seen = 0
    for path in sorted(WORKFLOWS.glob("*.yml")):
        workflow = yaml.safe_load(path.read_text(encoding="utf-8"))
        for job in workflow["jobs"].values():
            for step in job.get("steps", []):
                lines = [line.strip() for line in str(step.get("run", "")).splitlines()]
                synced = [i for i, line in enumerate(lines) if line.startswith("uv sync --locked --extra dev")]
                for i in synced:
                    seen += 1
                    assert lines[i + 1] == "uv pip install --upgrade -e .", (path.name, step.get("name"))
    assert seen >= 10


def _mutants() -> list[Any]:
    """Each workflow with one thing that holds it taken away: an exemption
    comment, an exact pin, an npx version, a ``--locked``, the runtime
    line's ``--upgrade``.  Each is a copy the gate must refuse."""
    out: list[Any] = []
    pin = re.compile(r"\b([A-Za-z0-9][A-Za-z0-9._-]*)==[0-9][0-9A-Za-z.]*")
    for path in sorted(WORKFLOWS.glob("*.yml")):
        lines = path.read_text(encoding="utf-8").splitlines(keepends=True)
        for i, line in enumerate(lines):
            if line.lstrip().startswith("#") and "lock-exempt:" not in line:
                continue
            changes: list[tuple[str, str]] = []
            if "lock-exempt:" in line:
                changes.append(("exemption", ""))
            else:
                changes += [("pin " + m.group(0), line.replace(m.group(0), m.group(1), 1))
                            for m in pin.finditer(line) if "install" in line]
                changes += [("npx version", re.sub(r"(npx \S+?)@[0-9.]+", r"\1", line))
                            for _ in [0] if re.search(r"npx \S+@[0-9.]+", line)]
                changes += [("--locked", line.replace("--locked", "", 1)) for _ in [0]
                            if re.search(r"uv (sync|run) .*--locked", line)]
                changes += [("--upgrade", line.replace("--upgrade ", "", 1)) for _ in [0]
                            if "uv pip install --upgrade -e ." in line]
            for what, new in changes:
                text = "".join(lines[:i] + [new] + lines[i + 1:])
                out.append(pytest.param(path.name, text, id=f"{path.name}:{i + 1}:{what}"))
    return out


MUTANTS = _mutants()


def test_the_mutants_cover_every_kind() -> None:
    kinds = {str(p.id).split(":", 2)[2].split(" ")[0] for p in MUTANTS}
    assert {"exemption", "pin", "npx", "--locked", "--upgrade"} <= kinds
    assert len(MUTANTS) >= 40


@pytest.mark.parametrize(("name", "text"), MUTANTS)
def test_taking_away_any_exemption_or_pin_is_refused(name: str, text: str) -> None:
    refusals, pins = cli.check_text(text, name)
    assert refusals, "the gate still passes the copy"


# ---------------------------------------------------------------------------
# Exemptions
# ---------------------------------------------------------------------------


def test_an_exemption_above_the_step_passes() -> None:
    text = _workflow(
        "      # lock-exempt: audits what a user's install resolves today\n"
        "      - name: Audit\n"
        "        run: pip install -e .\n"
    )
    assert _refusals(text) == []


def test_an_exemption_inside_the_step_passes() -> None:
    text = _workflow(
        "      - name: Smoke\n"
        "        run: |\n"
        "          # lock-exempt: a clean install of the built wheel\n"
        "          python -m pip install dist/*.whl\n"
    )
    assert _refusals(text) == []


def test_an_exemption_on_the_line_passes() -> None:
    assert _refusals(_run("pip install -e .  # lock-exempt: a user's install")) == []


def test_an_exemption_with_no_reason_is_refused() -> None:
    text = _workflow("      # lock-exempt:\n      - name: x\n        run: pip install -e .\n")
    (refusal,) = _refusals(text)
    assert "gives no reason" in refusal.reason


def test_an_exemption_does_not_lift_an_unpinned_tool() -> None:
    """The step installs the project as a user does; the tool it installs
    beside it is still pinned."""
    text = _workflow(
        "      # lock-exempt: audits what a user's install resolves today\n"
        "      - name: Audit\n"
        "        run: pip install -e . && pip install pip-audit\n"
    )
    (refusal,) = _refusals(text)
    assert "pip-audit" in refusal.reason


def test_an_exemption_covers_its_own_step_alone() -> None:
    text = _workflow(
        "      # lock-exempt: a user's install\n"
        "      - name: first\n"
        "        run: pip install -e .\n"
        "      - name: second\n"
        "        run: pip install -e .\n"
    )
    (refusal,) = _refusals(text)
    assert refusal.line == 10


def test_an_exemption_above_the_next_step_does_not_reach_back() -> None:
    text = _workflow(
        "      - name: first\n"
        "        run: |\n"
        "          pip install -e .\n"
        "      # lock-exempt: a user's install\n"
        "      - name: second\n"
        "        run: pip install -e .\n"
    )
    (refusal,) = _refusals(text)
    assert refusal.line == 7


def test_an_exemption_above_a_gap_does_not_reach_the_step() -> None:
    text = _workflow(
        "      # lock-exempt: a user's install\n"
        "\n"
        "      - name: x\n"
        "        run: pip install -e .\n"
    )
    assert len(_refusals(text)) == 1


# ---------------------------------------------------------------------------
# One uv everywhere
# ---------------------------------------------------------------------------


def _workflows(tmp_path: Path, **files: str) -> Path:
    root = tmp_path / ".github" / "workflows"
    root.mkdir(parents=True)
    for name, text in files.items():
        (root / f"{name}.yml").write_text(text, encoding="utf-8")
    return root


def test_two_uv_pins_are_refused(tmp_path: Path) -> None:
    root = _workflows(tmp_path, a=_run('pip install "uv==0.13.13"'), b=_run("pip install 'uv==0.13.12'"))
    (problem,) = cli.check(root)
    assert "more than one uv" in problem
    assert "uv==0.13.12" in problem and "uv==0.13.13" in problem


def test_one_uv_pin_in_many_places_passes(tmp_path: Path) -> None:
    root = _workflows(tmp_path, a=_run('pip install "uv==0.13.13"'), b=_run("pip install 'uv==0.13.13'"))
    assert cli.check(root) == []


def test_a_workflow_that_does_not_load_is_refused() -> None:
    (refusal,) = _refusals("jobs: [\n")
    assert "YAML" in refusal.reason
