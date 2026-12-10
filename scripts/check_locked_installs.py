#!/usr/bin/env python3
"""Every workflow installs its Python tools from ``uv.lock``, or says why not.

On 10 December 2026 ruff 0.17.7 reached every pull request's lint job
through ``pip install -e ".[dev]"``, which resolves the dev extra's ranges
afresh on each run and ignores ``uv.lock``.  CI now installs from the lock,
so a new release of a tool reaches CI only through a lock update, a
reviewed pull request of its own.  This gate reads every workflow under
``.github/workflows/`` line by line and refuses an install command that
resolves a version at run time:

- ``pip install`` (``pip3``, ``python -m pip``, ``uv pip``), ``pipx install``
  and ``uv tool install``, unless every requirement it names is pinned
  exactly (``name==1.2.3``): an editable or local install (``-e .``), a
  range, a bare name, a requirements file or a built wheel resolves its
  dependencies afresh.  One form is named and allowed: ``uv pip install
  --upgrade -e .``, the runtime line after ``uv sync --locked``, which
  re-resolves the project's runtime dependencies as a user's install does
  and leaves the dev extra's tools at their locked versions;
- ``uv sync`` and ``uv run`` without ``--locked`` or ``--frozen`` (``uv run``
  also passes with ``--no-sync``, which installs nothing);
- ``npx`` naming a package without an exact ``@version``, and ``npm install``
  (``npm ci`` installs ``package-lock.json`` and passes).

A step that exists to resolve afresh (an audit of what a user's install
resolves today, a smoke test of a built wheel in a clean environment) says
so with a comment ``# lock-exempt: <reason>``, in the comment block directly
above the step, inside the step before the command, or at the end of the
command's line.  An exemption with no reason is refused.

Every exact pin of ``uv`` itself names the same version, so the uv that
checks the lock is the uv that installs from it.

Exit 0 when every install passes, 1 otherwise, naming each refusal by file
and line.
"""

from __future__ import annotations

import re
import shlex
import sys
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
WORKFLOWS = ROOT / ".github" / "workflows"

#: A YAML ``run:`` key that opens a line, as a step's first key or not.
RUN_KEY = re.compile(r"^\s*(-\s+)?run:\s*[|>]?[-+]?")

#: The exemption comment, with its reason.
EXEMPT = re.compile(r"#\s*lock-exempt:\s*(\S.*)?$")

#: A line that starts a step: a sequence item whose first key is a step key.
STEP_START = re.compile(r"^\s*-\s+(name|uses|run|id|if|shell|env|with|"
                        r"timeout-minutes|continue-on-error|working-directory):")

#: A requirement pinned to one exact version: ``name==1.2.3`` or
#: ``name[extra]==1.2.3``, with no wildcard.
EXACT = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]*(\[[A-Za-z0-9,._-]+\])?==[A-Za-z0-9.+!-]+$")

#: An npm package spec pinned to one exact version: ``c8@12.0.0`` or
#: ``@scope/name@1.2.3``.
NPM_EXACT = re.compile(r"^(@[a-z0-9._-]+/)?[a-z0-9._-]+@\d+\.\d+\.\d+([-+][A-Za-z0-9.-]+)?$")

#: The runtime line, its arguments sorted: ``uv pip install --upgrade -e .``
#: re-resolves the project's own dependencies (``[project].dependencies``,
#: no extra) to the newest the ranges allow, as a user's install does, and
#: touches no package only the dev extra brings in.  The suite runs on the
#: runtime dependencies a user's install resolves; the tools stay the lock's.
#: An extra (``-e ".[dev]"``) would re-resolve the tools, and is refused.
RUNTIME_FORMS = [sorted(["--upgrade", "-e", "."]), sorted(["-U", "-e", "."])]

#: pip options that take a value, so the next word is not a requirement.
PIP_VALUE_OPTIONS = {"-c", "--constraint", "-i", "--index-url", "--extra-index-url",
                     "-f", "--find-links", "--python", "-t", "--target", "--prefix",
                     "--root", "--platform", "--python-version", "--implementation",
                     "--abi", "--only-binary", "--no-binary", "--cache-dir",
                     "--log", "--timeout", "--retries", "--progress-bar"}


@dataclass(frozen=True)
class Refusal:
    path: str
    line: int
    command: str
    reason: str

    def __str__(self) -> str:
        return f"{self.path}:{self.line}: {self.reason}: `{self.command}`"


def _words(line: str) -> list[str]:
    """The line's shell words, a trailing comment and a YAML ``run:`` key
    dropped; a line shlex cannot read (an open quote across lines) is split
    on whitespace."""
    code = RUN_KEY.sub("", line, count=1)
    try:
        return shlex.split(code, comments=True)
    except ValueError:
        return code.split()


def _commands(words: list[str]) -> list[list[str]]:
    """The simple commands on a line, split at the shell's control operators."""
    out: list[list[str]] = [[]]
    for word in words:
        if word in {"&&", "||", ";", "|", "&"}:
            out.append([])
        else:
            out[-1].append(word)
    return [c for c in out if c]


def _strip_runner(cmd: list[str]) -> list[str]:
    """The command with an interpreter prefix dropped: ``python -m pip`` and
    ``".../bin/python" -m pip`` are ``pip``."""
    if len(cmd) >= 3 and re.search(r"python[0-9.]*(\.exe)?$", cmd[0]) and cmd[1] == "-m":
        return cmd[2:]
    return cmd


def _requirements(args: list[str]) -> tuple[list[str], list[str]]:
    """A pip install's requirement words and its resolving options (``-e``,
    ``-r``): an option that takes a value consumes it."""
    reqs: list[str] = []
    resolving: list[str] = []
    skip = False
    for i, word in enumerate(args):
        if skip:
            skip = False
            continue
        if word in {"-e", "--editable", "-r", "--requirement"}:
            resolving.append(word + (" " + args[i + 1] if i + 1 < len(args) else ""))
            skip = True
        elif word.startswith("-"):
            skip = word in PIP_VALUE_OPTIONS
        else:
            reqs.append(word)
    return reqs, resolving


def classify(cmd: list[str]) -> str | None:
    """Why ``cmd`` resolves a version at run time, or None when it does not
    (or installs nothing)."""
    cmd = _strip_runner(cmd)
    if not cmd:
        return None
    head = cmd[0].rsplit("/", 1)[-1]
    rest = cmd[1:]
    if head == "uv" and rest[:1] == ["pip"]:
        if rest[1:2] == ["install"] and sorted(rest[2:]) in RUNTIME_FORMS:
            return None
        head, rest = "pip", rest[1:]
    if head in {"pip", "pip3"} and rest[:1] == ["install"] or (
        head == "pipx" and rest[:1] == ["install"]
    ) or (head == "uv" and rest[:2] == ["tool", "install"]):
        args = rest[2:] if head == "uv" else rest[1:]
        reqs, resolving = _requirements(args)
        if resolving:
            return f"installs with {', '.join(resolving)}, which resolves at run time"
        loose = [r for r in reqs if not EXACT.match(r)]
        if loose:
            return f"installs {', '.join(loose)} without an exact pin"
        return None
    if head == "uv" and rest[:1] in (["sync"], ["run"]):
        flags = set(rest)
        if flags & {"--locked", "--frozen"} or (rest[0] == "run" and "--no-sync" in flags):
            return None
        return f"uv {rest[0]} without --locked or --frozen resolves at run time"
    if head == "npx":
        packages = [w for w in rest if not w.startswith("-")][:1]
        if packages and not NPM_EXACT.match(packages[0]):
            return f"npx runs {packages[0]} without an exact @version"
        return None
    if head == "npm" and rest[:1] in (["install"], ["i"], ["add"]):
        return "npm install resolves at run time (npm ci installs the lock)"
    return None


def _exempted(lines: list[str], index: int) -> tuple[bool, bool]:
    """Whether the command on ``lines[index]`` carries an exemption, and
    whether one found there has no reason.  The step's own lines up to the
    command are searched, and the comment block directly above the step."""
    found = False
    empty = False

    def look(text: str) -> None:
        nonlocal found, empty
        match = EXEMPT.search(text)
        if match:
            found = True
            empty = empty or not match.group(1)

    look(lines[index])
    start = index
    while start > 0 and not STEP_START.match(lines[start]):
        start -= 1
    for i in range(start, index):
        look(lines[i])
    above = start - 1
    while above >= 0 and lines[above].strip().startswith("#"):
        look(lines[above])
        above -= 1
    return found, empty


def check_text(text: str, path: str) -> tuple[list[Refusal], dict[str, list[int]]]:
    """The refusals in one workflow's text, and the line of each ``uv==``
    pin by its version."""
    lines = text.splitlines()
    refusals: list[Refusal] = []
    uv_pins: dict[str, list[int]] = {}
    for index, line in enumerate(lines):
        if line.strip().startswith("#"):
            continue
        for cmd in _commands(_words(line)):
            for word in cmd:
                if word.startswith("uv=="):
                    uv_pins.setdefault(word[4:], []).append(index + 1)
            reason = classify(cmd)
            if reason is None:
                continue
            found, empty = _exempted(lines, index)
            if found and not empty:
                continue
            if empty:
                reason += " (its lock-exempt comment gives no reason)"
            refusals.append(Refusal(path, index + 1, " ".join(cmd), reason))
    return refusals, uv_pins


def check(workflows: Path = WORKFLOWS) -> list[str]:
    """Every refusal across the workflows, and a disagreement among uv pins."""
    problems: list[str] = []
    pins: dict[str, list[str]] = {}
    for wf in sorted([*workflows.glob("*.yml"), *workflows.glob("*.yaml")]):
        rel = wf.relative_to(ROOT).as_posix() if ROOT in wf.parents else wf.name
        refusals, uv_pins = check_text(wf.read_text(encoding="utf-8"), rel)
        problems.extend(str(r) for r in refusals)
        for version, at in uv_pins.items():
            pins.setdefault(version, []).extend(f"{rel}:{n}" for n in at)
    if len(pins) > 1:
        listed = "; ".join(f"uv=={v} at {', '.join(at)}" for v, at in sorted(pins.items()))
        problems.append(f"the workflows pin more than one uv: {listed}")
    return problems


def main() -> int:
    problems = check()
    if problems:
        print("Install steps that resolve outside uv.lock:", file=sys.stderr)
        for problem in problems:
            print(f"  {problem}", file=sys.stderr)
        print("\nInstall from the lock (`uv sync --locked --extra dev`), pin the tool "
              "exactly, or add `# lock-exempt: <reason>` to the step.", file=sys.stderr)
        return 1
    print("Every workflow install comes from uv.lock, an exact pin, or a stated exemption.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
