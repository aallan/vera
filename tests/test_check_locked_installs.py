"""The workflows install their tools from ``uv.lock`` (scripts/check_locked_installs.py).

On 10 December 2026 ruff 0.17.7 failed every open pull request's lint job on
code none of them touched: CI installed with ``pip install -e ".[dev]"``,
which took the newest ruff the dev extra's range allowed, not the lock's
0.17.6.  CI now installs from the lock, and the gate refuses an install
step that resolves a version at run time unless it carries a
``# lock-exempt: <reason>`` comment.
"""

from __future__ import annotations

import importlib.util
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest

ROOT = Path(__file__).resolve().parent.parent
SCRIPT = ROOT / "scripts" / "check_locked_installs.py"


def _load() -> Any:
    spec = importlib.util.spec_from_file_location("check_locked_installs", SCRIPT)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


cli = _load()


def _refusals(text: str) -> list[Any]:
    return cli.check_text(text, "wf.yml")[0]


# ---------------------------------------------------------------------------
# The instance: the install that let ruff 0.17.7 in
# ---------------------------------------------------------------------------


def test_repro_the_dev_extra_installed_by_pip_is_refused() -> None:
    """The install every gating job ran on 10 December 2026."""
    text = (
        "      - name: Install dependencies\n"
        "        run: pip install -e \".[dev]\"\n"
    )
    (refusal,) = _refusals(text)
    assert refusal.line == 2
    assert "-e .[dev]" in refusal.reason


def test_repro_the_lock_install_passes() -> None:
    text = (
        "      - name: Install dependencies\n"
        "        shell: bash\n"
        "        run: |\n"
        "          pip install \"uv==0.13.13\"\n"
        "          uv sync --locked --extra dev --python \"$(python -c 'import sys; print(sys.executable)')\"\n"
        "          uv pip install --upgrade -e .\n"
        "          uv run --no-sync python -c \"import sysconfig; print(sysconfig.get_path('scripts'))\" >> \"$GITHUB_PATH\"\n"
    )
    assert _refusals(text) == []


def test_the_repositorys_workflows_pass() -> None:
    assert cli.check() == []


def test_every_lock_install_resolves_the_runtime_dependencies_as_a_user_does() -> None:
    """The maintainer's rule: the tools come from the lock, the runtime
    dependencies (z3-solver, wasmtime, lark) as a user's ``pip install
    veralang`` resolves them.  So every step that syncs the dev extra from
    the lock re-resolves the project's own dependencies on the next line,
    before anything puts the environment on PATH."""
    import yaml

    seen = 0
    for path in sorted((ROOT / ".github" / "workflows").glob("*.yml")):
        workflow = yaml.safe_load(path.read_text(encoding="utf-8"))
        for job in workflow["jobs"].values():
            for step in job.get("steps", []):
                lines = [line.strip() for line in str(step.get("run", "")).splitlines()]
                synced = [i for i, line in enumerate(lines) if line.startswith("uv sync --locked --extra dev")]
                for i in synced:
                    seen += 1
                    assert lines[i + 1] == "uv pip install --upgrade -e .", (path.name, step.get("name"))
    assert seen >= 10


# ---------------------------------------------------------------------------
# Which commands resolve at run time
# ---------------------------------------------------------------------------


@pytest.mark.parametrize(
    ("command", "refused"),
    [
        pytest.param('pip install -e ".[dev]"', True, id="editable dev extra"),
        pytest.param("pip install -e .", True, id="editable project"),
        pytest.param("pip install .", True, id="the project by path"),
        pytest.param("pip install -r requirements.txt", True, id="a requirements file"),
        pytest.param("pip install ruff", True, id="a bare name"),
        pytest.param('pip install "uv>=0.5,<2"', True, id="a range"),
        pytest.param("pip install ruff~=0.17.6", True, id="a compatible-release range"),
        pytest.param("pip install ruff==0.17.*", True, id="a wildcard"),
        pytest.param("pip install dist/*.whl", True, id="a built wheel resolves its dependencies"),
        pytest.param("python -m pip install build twine", True, id="python -m pip, unpinned"),
        pytest.param('"$RUNNER_TEMP/v/bin/python" -m pip install x', True, id="a venv's python -m pip"),
        pytest.param("pip3 install ruff", True, id="pip3"),
        pytest.param("uv pip install ruff", True, id="uv pip"),
        pytest.param("pipx install ruff", True, id="pipx"),
        pytest.param("uv tool install ruff", True, id="uv tool"),
        pytest.param("uv sync --extra dev", True, id="uv sync unlocked"),
        pytest.param("uv run pytest", True, id="uv run unlocked"),
        pytest.param("npx c8 report", True, id="npx unpinned"),
        pytest.param("npx c8@^12 report", True, id="npx with a range"),
        pytest.param("npm install", True, id="npm install"),
        pytest.param("npm i c8", True, id="npm i"),
        pytest.param("pip install -e . && pip install pip-audit==2.10.1", True,
                     id="the first of two commands"),
        pytest.param("uv pip install --upgrade -e .", False, id="the runtime line"),
        pytest.param("uv pip install -U -e .", False, id="the runtime line, short flag"),
        pytest.param('uv pip install --upgrade -e ".[dev]"', True, id="the runtime line with the dev extra"),
        pytest.param("uv pip install -e .", True, id="the project without --upgrade"),
        pytest.param("pip install --upgrade -e .", True, id="pip, not uv pip, upgrading the project"),
        pytest.param('pip install "uv==0.13.13"', False, id="an exact pin"),
        pytest.param("pip install build==1.6.1 twine==7.0.0", False, id="two exact pins"),
        pytest.param("python -m pip install build==1.6.1", False, id="python -m pip, pinned"),
        pytest.param("pip install --upgrade pip==25.3", False, id="an option and a pin"),
        pytest.param("uv sync --locked --extra dev", False, id="uv sync locked"),
        pytest.param("uv sync --frozen --extra dev", False, id="uv sync frozen"),
        pytest.param("uv run --no-sync python -V", False, id="uv run without a sync"),
        pytest.param("uv run --locked pytest", False, id="uv run locked"),
        pytest.param("uv lock --check", False, id="the lock check installs nothing"),
        pytest.param("npx c8@12.0.0 report", False, id="npx pinned"),
        pytest.param("npx @scope/tool@1.2.3", False, id="npx scoped, pinned"),
        pytest.param("npm ci", False, id="npm ci installs the lock"),
        pytest.param("pytest -v", False, id="not an install"),
        pytest.param("echo pip install ruff", False, id="mentioned, not run"),
    ],
)
def test_which_commands_resolve_at_run_time(command: str, refused: bool) -> None:
    text = f"      - name: step\n        run: {command}\n"
    assert bool(_refusals(text)) is refused


# ---------------------------------------------------------------------------
# Exemptions
# ---------------------------------------------------------------------------


def test_an_exemption_above_the_step_passes() -> None:
    text = (
        "      # lock-exempt: audits what a user's install resolves today\n"
        "      - name: Audit\n"
        "        run: pip install -e .\n"
    )
    assert _refusals(text) == []


def test_an_exemption_inside_the_step_passes() -> None:
    text = (
        "      - name: Smoke\n"
        "        run: |\n"
        "          # lock-exempt: a clean install of the built wheel\n"
        "          python -m pip install dist/*.whl\n"
    )
    assert _refusals(text) == []


def test_an_exemption_on_the_line_passes() -> None:
    text = "      - name: x\n        run: pip install -e .  # lock-exempt: a user's install\n"
    assert _refusals(text) == []


def test_an_exemption_with_no_reason_is_refused() -> None:
    text = "      # lock-exempt:\n      - name: x\n        run: pip install -e .\n"
    (refusal,) = _refusals(text)
    assert "gives no reason" in refusal.reason


def test_an_exemption_covers_its_own_step_alone() -> None:
    text = (
        "      # lock-exempt: a user's install\n"
        "      - name: first\n"
        "        run: pip install -e .\n"
        "\n"
        "      - name: second\n"
        "        run: pip install -e .\n"
    )
    (refusal,) = _refusals(text)
    assert refusal.line == 6


def test_an_exemption_above_a_comment_gap_does_not_reach_the_step() -> None:
    """The comment block must sit directly above the step."""
    text = (
        "      # lock-exempt: a user's install\n"
        "\n"
        "      - name: x\n"
        "        run: pip install -e .\n"
    )
    assert len(_refusals(text)) == 1


def test_a_comment_line_is_not_a_command() -> None:
    assert _refusals("      # run: pip install -e .\n") == []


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
    root = _workflows(
        tmp_path,
        a='      - run: pip install "uv==0.13.13"\n',
        b="      - run: pip install 'uv==0.13.12'\n",
    )
    (problem,) = cli.check(root)
    assert "more than one uv" in problem
    assert "uv==0.13.12" in problem and "uv==0.13.13" in problem


def test_one_uv_pin_in_many_places_passes(tmp_path: Path) -> None:
    root = _workflows(
        tmp_path,
        a='      - run: pip install "uv==0.13.13"\n',
        b="      - run: pip install 'uv==0.13.13'\n",
    )
    assert cli.check(root) == []


def test_the_script_exits_zero_on_the_repository() -> None:
    result = subprocess.run(
        [sys.executable, str(SCRIPT)], capture_output=True, text=True, encoding="utf-8", check=False,
    )
    assert result.returncode == 0, result.stderr
