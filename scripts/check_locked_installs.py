#!/usr/bin/env python3
"""Every workflow takes its tools from ``uv.lock`` or an exact pin, or says why not.

On 10 December 2026 ruff 0.17.7 reached every pull request's lint job
through ``pip install -e ".[dev]"``, which resolves the dev extra's ranges
afresh on each run and ignores ``uv.lock``.  CI now takes its tools from the
lock, so a new release of a tool reaches CI only through a lock update, a
reviewed pull request of its own; the runtime dependencies resolve as a
user's install resolves them (TESTING.md § How CI gets its tools).

The gate reads each workflow as the runner does.  PyYAML loads the file, so
a ``run:`` value arrives as the string the runner executes, whatever its YAML
spelling (plain, quoted, block or folded).  That string is split into simple
commands as a shell splits it: comments removed, line continuations joined,
commands separated at newlines and at ``;``, ``&&``, ``||``, ``|``, ``&``
and parentheses, redirections dropped, and the text of each ``$(...)`` read
as commands of its own; each command is tokenised with ``shlex``.

It decides by an allow-list.  A command whose program is an installer
(``pip``, ``pip3``, ``python -m pip``, ``uv``, ``uvx``, ``pipx``, ``npm``,
``npx`` and the other package managers ``INSTALLERS`` names) passes only in
a form the gate recognises as locked or exactly pinned, every option spelled
attached (``-rfile``, ``--requirement=file``) or apart normalised first:

- ``pip install`` (``download``, ``wheel``) with every requirement pinned
  ``name==1.2.3`` (an extra allowed) and only the options ``PIP_FLAGS``
  names; a path, a URL, a range, a requirements or constraints file, an
  editable install and every other option are refused;
- ``uv sync`` with ``--locked`` or ``--frozen``, and ``uv run`` with
  ``--locked``, ``--frozen`` or ``--no-sync``, each with only the options
  ``UV_SYNC_FLAGS`` and ``UV_RUN_FLAGS`` name (so no ``--with``, no
  ``--with-requirements``, no ``--upgrade``); the command ``uv run`` runs is
  read in turn;
- the runtime line ``uv pip install --upgrade -e .``, the one form that
  re-resolves anything: it follows ``uv sync --locked`` and re-resolves the
  project's own dependencies, no extra, as a user's install does;
- ``uv lock`` (``--check``), ``uvx``, ``uv tool run`` and ``uv tool install``
  of an exactly pinned tool, ``pipx install`` of one, ``npm ci``, ``npx`` of
  a package at an exact ``@version``, and the subcommands of each installer
  that install nothing (``pip list``, ``npm run``, ``uv venv``...).

Anything else an installer is asked to do is refused, a form the gate does
not recognise included: nothing passes by default.  A step that exists to
resolve afresh (an audit of what a user's install resolves today, a smoke
test of a built wheel in a clean environment) says so with a comment
``# lock-exempt: <reason>`` anywhere in the step or in the comment block
directly above it.  An exemption with no reason is refused, and no
exemption lifts a tool named without an exact version (``pip install
pip-audit``, ``npx c8``): a step that installs the project as a user does
still pins the tools it installs beside it.  So is a here
document, which the gate cannot read, outside an exempted step.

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
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
WORKFLOWS = ROOT / ".github" / "workflows"

#: The exemption comment, with its reason.
EXEMPT = re.compile(r"#\s*lock-exempt:\s*(\S.*)?$")

#: A requirement pinned to one exact version: ``name==1.2.3`` or
#: ``name[extra]==1.2.3``, with no wildcard.
EXACT = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]*(\[[A-Za-z0-9,._-]+\])?==[A-Za-z0-9.+!-]+$")

#: A tool pinned the way uvx and npx spell it: ``ruff@0.17.6``, ``c8@12.0.0``,
#: ``@scope/name@1.2.3``.
AT_EXACT = re.compile(r"^(@[a-z0-9._-]+/)?[A-Za-z0-9._-]+@\d+(\.\d+)*([-+.][A-Za-z0-9.-]+)?$")

#: The programs whose every invocation the gate classifies.
INSTALLERS = {"pip", "pip3", "pipx", "uv", "uvx", "npm", "npx", "pnpm", "yarn",
              "conda", "mamba", "micromamba", "poetry", "pdm", "hatch",
              "easy_install", "gem", "cargo", "go", "apt", "apt-get", "brew",
              "choco", "winget"}

#: Package managers the workflows do not use: any use of one is refused.
UNUSED_INSTALLERS = {"pnpm", "yarn", "conda", "mamba", "micromamba", "poetry",
                     "pdm", "hatch", "easy_install"}

#: System and language installers: refused when asked to install.
SYSTEM_INSTALLERS = {"gem", "cargo", "go", "apt", "apt-get", "brew", "choco", "winget"}

#: pip's options that change nothing about which versions it installs.
PIP_FLAGS = {"-q", "--quiet", "-v", "--verbose", "-U", "--upgrade", "--no-cache-dir",
             "--disable-pip-version-check", "--force-reinstall", "--no-deps",
             "--progress-bar", "--no-input"}
#: Of those, the ones that take a value.
PIP_VALUED = {"--progress-bar"}
#: pip's subcommands that install.
PIP_INSTALLS = {"install", "download", "wheel"}
#: pip's subcommands that install nothing.
PIP_INERT = {"list", "show", "freeze", "check", "help", "cache", "config",
             "debug", "inspect", "hash", "uninstall", "--version", "-V"}
#: pip's short options that take a value, attached (``-rfile``) or apart.
PIP_SHORT_VALUED = {"-r", "-c", "-e", "-i", "-f", "-t"}

#: ``uv sync``'s options the gate accepts, and of those the valued ones.
UV_SYNC_FLAGS = {"--locked", "--frozen", "--all-extras", "--no-dev", "--no-install-project",
                 "-q", "--quiet", "--extra", "--python", "-p", "--group", "--only-group"}
UV_SYNC_VALUED = {"--extra", "--python", "-p", "--group", "--only-group"}
#: ``uv run``'s.
UV_RUN_FLAGS = {"--locked", "--frozen", "--no-sync", "--no-project", "-q", "--quiet",
                "--extra", "--python", "-p", "--group"}
UV_RUN_VALUED = {"--extra", "--python", "-p", "--group"}
#: ``uv lock``'s.
UV_LOCK_FLAGS = {"--check", "--locked", "--dry-run", "-q", "--quiet", "--python", "-p"}
UV_LOCK_VALUED = {"--python", "-p"}
#: uv's global options, before the subcommand.
UV_GLOBAL = {"-q", "--quiet", "-v", "--verbose", "--no-progress"}
#: uv's subcommands that install nothing.
UV_INERT = {"--version", "-V", "version", "venv", "export", "tree", "cache", "help"}

#: The runtime line's arguments after ``uv pip install``, sorted: it
#: re-resolves the project's own dependencies (``[project].dependencies``,
#: no extra) to the newest the ranges allow, as a user's install does, and
#: touches no package only the dev extra brings in.  An extra
#: (``-e ".[dev]"``) would re-resolve the tools, and is refused.
RUNTIME_FORMS = [sorted(["--upgrade", "-e", "."]), sorted(["-U", "-e", "."])]

#: npm's subcommands that install nothing beyond ``package-lock.json``.
NPM_INERT = {"ci", "clean-install", "run", "run-script", "test", "t", "start",
             "audit", "ls", "list", "pack", "version", "--version", "-v", "help"}
#: npx's options the gate accepts, and of those the valued ones.
NPX_FLAGS = {"--yes", "-y", "--no", "--no-install", "-q", "--quiet", "-p", "--package"}
NPX_VALUED = {"-p", "--package"}

#: Words that may open a command without being its program.
PREFIX_WORDS = {"if", "then", "else", "elif", "do", "while", "until", "!", "{", "}",
                "time", "command", "exec", "sudo", "nice", "nohup"}

#: Characters that separate commands, as shlex's punctuation reads them.
SEPARATORS = set(";&|()\n")


class ToolUnpinned(str):
    """A refusal no exemption lifts: a tool named without an exact version.
    An exemption is for a step that installs the project or a built wheel
    as a user does; a tool such a step also installs is still pinned."""


#: A requirement that names a package (with a range or none), not a path,
#: a URL or a wheel file.
NAMED = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]*(\[[A-Za-z0-9,._-]+\])?([<>=!~;].*)?$")


class Unreadable(Exception):
    """A run value the gate cannot split into commands."""


@dataclass(frozen=True)
class Refusal:
    path: str
    line: int
    command: str
    reason: str

    def __str__(self) -> str:
        return f"{self.path}:{self.line}: {self.reason}: `{self.command}`"


# ---------------------------------------------------------------------------
# The shell's reading of a run value
# ---------------------------------------------------------------------------


def _strip_comments(text: str) -> str:
    """The text with each shell comment removed and its newline kept: a ``#``
    that starts a word, outside quotes."""
    out: list[str] = []
    quote = ""
    i = 0
    while i < len(text):
        char = text[i]
        if quote:
            out.append(char)
            if char == "\\" and quote == '"' and i + 1 < len(text):
                out.append(text[i + 1])
                i += 2
                continue
            if char == quote:
                quote = ""
        elif char == "\\" and i + 1 < len(text):
            out.append(text[i:i + 2])
            i += 2
            continue
        elif char in "'\"":
            quote = char
            out.append(char)
        elif char == "#" and (not out or out[-1][-1:] in " \t\n;&|()"):
            while i < len(text) and text[i] != "\n":
                i += 1
            continue
        else:
            out.append(char)
        i += 1
    return "".join(out)


def _substitutions(word: str) -> list[str]:
    """The text of each ``$(...)`` and backquoted command in a word."""
    found: list[str] = []
    start = word.find("$(")
    while start != -1:
        depth = 0
        for end in range(start + 1, len(word)):
            if word[end] == "(":
                depth += 1
            elif word[end] == ")":
                depth -= 1
                if depth == 0:
                    found.append(word[start + 2:end])
                    break
        start = word.find("$(", start + 2)
    # A backquoted command; an escaped backquote (\`) is a literal one.
    found.extend(re.findall(r"(?<!\\)`((?:[^`\\]|\\.)*)`", word))
    return found


def commands(script: str) -> list[list[str]]:
    """The simple commands a shell runs for ``script``, each as its words.
    A here document is refused as unreadable."""
    text = _strip_comments(script.replace("\r\n", "\n").replace("\\\n", " "))
    lexer = shlex.shlex(text, posix=True, punctuation_chars=";&|()<>\n")
    lexer.whitespace = " \t\r"
    lexer.whitespace_split = True
    lexer.commenters = ""
    try:
        tokens = list(lexer)
    except ValueError as exc:
        raise Unreadable(f"the shell text does not tokenise ({exc})") from exc
    out: list[list[str]] = [[]]
    skip = False
    for token in tokens:
        if skip:
            skip = False
            continue
        if token.startswith("<<") and token != "<<<":
            raise Unreadable("a here document, which the gate cannot read")
        if token and set(token) <= set("<>&|;()\n") and ("<" in token or ">" in token):
            skip = True  # a redirection and its target
            continue
        if token and set(token) <= SEPARATORS:
            out.append([])
            continue
        out[-1].append(token)
        for inner in _substitutions(token):
            out.extend(commands(inner))
    return [c for c in out if c]


# ---------------------------------------------------------------------------
# The allow-list
# ---------------------------------------------------------------------------


def _program(word: str) -> str:
    name = re.split(r"[\\/]", word)[-1]
    return name[:-4] if name.lower().endswith(".exe") else name


def _unwrap(cmd: list[str]) -> list[str]:
    """The command with what runs it stripped: assignments, shell keywords,
    ``env``, ``nice -n N``, and ``python -m X`` read as ``X``."""
    while cmd:
        head = cmd[0]
        if re.match(r"^[A-Za-z_][A-Za-z0-9_]*=", head) or head in PREFIX_WORDS:
            cmd = cmd[1:]
            if head == "nice" and cmd[:1] == ["-n"]:
                cmd = cmd[2:]
        elif _program(head) == "env":
            cmd = cmd[1:]
        else:
            break
    if len(cmd) >= 3 and re.match(r"^(python[0-9.]*|py)$", _program(cmd[0])) and cmd[1] == "-m":
        return cmd[2:]
    return cmd


def _options(args: list[str], short_valued: set[str]) -> list[tuple[str, str | None]]:
    """``args`` read as options and operands: ``--opt=value`` and an attached
    short value (``-rfile``) split, every other word kept as it is.  Each item
    is (word, attached value or None)."""
    out: list[tuple[str, str | None]] = []
    for word in args:
        if word.startswith("--") and "=" in word:
            name, _, value = word.partition("=")
            out.append((name, value))
        elif word[:2] in short_valued and len(word) > 2:
            out.append((word[:2], word[2:]))
        else:
            out.append((word, None))
    return out


def _parse(args: list[str], flags: set[str], valued: set[str],
           short_valued: frozenset[str] | set[str] = frozenset()) -> tuple[set[str], list[str], str | None]:
    """Options seen, operands, and the first option not in ``flags`` (the
    refusal) or None.  A valued option consumes the next word when its value
    is not attached.  Parsing stops at ``--``."""
    seen: set[str] = set()
    operands: list[str] = []
    items = _options(args, set(short_valued) | {o for o in valued if not o.startswith("--")})
    i = 0
    while i < len(items):
        word, attached = items[i]
        if word == "--":
            operands.extend(w for w, _ in items[i + 1:])
            break
        if word.startswith("-") and word != "-":
            if word not in flags:
                return seen, operands, word
            seen.add(word)
            if word in valued and attached is None:
                i += 1
        else:
            operands.append(word)
        i += 1
    return seen, operands, None


def _first_operand(args: list[str], flags: set[str], valued: set[str]) -> tuple[list[str], list[str], str | None]:
    """Split ``args`` at its first operand: the options before it, the rest
    from it on, and the first option not in ``flags`` or None."""
    i = 0
    while i < len(args):
        word = args[i]
        name = word.partition("=")[0] if word.startswith("--") else word
        if not word.startswith("-"):
            return args[:i], args[i:], None
        if name not in flags:
            return args[:i], args[i:], name
        if name in valued and "=" not in word:
            i += 1
        i += 1
    return args, [], None


def _pip(args: list[str]) -> str | None:
    i = 0
    while i < len(args) and args[i] in {"-q", "--quiet", "-v", "--verbose",
                                         "--disable-pip-version-check", "--no-cache-dir"}:
        i += 1
    sub, rest = (args[i], args[i + 1:]) if i < len(args) else ("", [])
    if sub in PIP_INERT:
        return None
    if sub not in PIP_INSTALLS:
        return f"pip {sub or '(nothing)'} is not a form the gate recognises"
    _, operands, bad = _parse(rest, PIP_FLAGS, PIP_VALUED, PIP_SHORT_VALUED)
    if bad is not None:
        return f"pip {sub} {bad} resolves outside uv.lock, or is an option the gate does not recognise"
    loose = [r for r in operands if not EXACT.match(r)]
    if loose:
        named = [r for r in loose if NAMED.match(r) and not r.endswith((".whl", ".tar.gz", ".zip"))]
        if named:
            return ToolUnpinned(f"pip {sub} {', '.join(named)} without an exact pin")
        return f"pip {sub} {', '.join(loose)}, a path, URL or file, resolves its dependencies at run time"
    if not operands:
        return f"pip {sub} names nothing to install"
    return None


def _uv(args: list[str]) -> tuple[str | None, list[str] | None]:
    """The refusal of a uv command or None, and the command ``uv run`` runs."""
    i = 0
    while i < len(args) and args[i] in UV_GLOBAL:
        i += 1
    sub, rest = (args[i], args[i + 1:]) if i < len(args) else ("", [])
    if sub in UV_INERT:
        return None, None
    if sub == "pip":
        if rest[:1] == ["install"] and sorted(rest[1:]) in RUNTIME_FORMS:
            return None, None
        return _pip(rest), None
    if sub == "sync":
        seen, operands, bad = _parse(rest, UV_SYNC_FLAGS, UV_SYNC_VALUED)
        if bad is not None:
            return f"uv sync {bad} is not a form the gate recognises", None
        if operands:
            return f"uv sync takes no operand ({operands[0]})", None
        if not seen & {"--locked", "--frozen"}:
            return "uv sync without --locked or --frozen resolves at run time", None
        return None, None
    if sub == "run":
        options, command, bad = _first_operand(rest, UV_RUN_FLAGS, UV_RUN_VALUED)
        if bad is not None:
            return f"uv run {bad} resolves outside uv.lock, or is an option the gate does not recognise", None
        names = {w.partition("=")[0] for w in options}
        if not names & {"--locked", "--frozen", "--no-sync"}:
            return "uv run without --locked, --frozen or --no-sync resolves at run time", None
        return None, command
    if sub == "lock":
        _, operands, bad = _parse(rest, UV_LOCK_FLAGS, UV_LOCK_VALUED)
        if bad is not None or operands:
            return f"uv lock {bad or operands[0]} is not a form the gate recognises", None
        return None, None
    if sub == "tool" and rest[:1] == ["run"]:
        return _uvx(rest[1:])
    if sub == "tool" and rest[:1] == ["install"]:
        _, operands, bad = _parse(rest[1:], {"-q", "--quiet"}, set())
        if bad is not None or len(operands) != 1 or not EXACT.match(operands[0]):
            return ToolUnpinned("uv tool install of a tool without an exact pin, or in a form the gate does not recognise"), None
        return None, None
    return f"uv {sub or '(nothing)'} {' '.join(rest[:1])}".rstrip() + " is not a form the gate recognises", None


def _uvx(args: list[str]) -> tuple[str | None, list[str] | None]:
    options, command, bad = _first_operand(args, {"-q", "--quiet"}, set())
    if bad is not None:
        return f"uvx {bad} resolves outside uv.lock, or is an option the gate does not recognise", None
    if not command or not AT_EXACT.match(command[0]):
        return ToolUnpinned(f"uvx {command[0] if command else ''} without an exact @version".rstrip()), None
    return None, None


def _npm(args: list[str]) -> str | None:
    sub = args[0] if args else ""
    if sub in NPM_INERT:
        return None
    if sub in {"exec", "x"}:
        return _npx(args[1:])
    if sub in {"install", "i", "add", "update", "up", "install-test", "it"}:
        return f"npm {sub} resolves at run time (npm ci installs the lock)"
    return f"npm {sub or '(nothing)'} is not a form the gate recognises"


def _npx(args: list[str]) -> str | None:
    options, command, bad = _first_operand(args, NPX_FLAGS, NPX_VALUED)
    if bad is not None:
        return f"npx {bad} is not an option the gate recognises"
    packages: list[str] = []
    for i, word in enumerate(options):
        name, _, value = word.partition("=")
        if name in NPX_VALUED:
            packages.append(value if value else (options[i + 1] if i + 1 < len(options) else ""))
    if not packages:
        packages = command[:1]
    loose = [p for p in packages if not AT_EXACT.match(p)]
    if loose or not packages:
        return ToolUnpinned(f"npx runs {', '.join(loose) or '(nothing)'} without an exact @version")
    return None


def classify(cmd: list[str]) -> str | None:
    """Why ``cmd`` resolves a version outside the lock or an exact pin, or is
    a form of an installer the gate does not recognise; None when it passes
    (or runs no installer)."""
    cmd = _unwrap(cmd)
    if not cmd:
        return None
    program = _program(cmd[0])
    args = cmd[1:]
    if program in {"bash", "sh"} and args[:1] == ["-c"] and len(args) > 1:
        try:
            inner_commands = commands(args[1])
        except Unreadable as exc:
            return str(exc)
        for inner in inner_commands:
            reason = classify(inner)
            if reason is not None:
                return reason
        return None
    if program not in INSTALLERS:
        return None
    if program in {"pip", "pip3"}:
        return _pip(args)
    if program == "uv":
        reason, then = _uv(args)
        if reason is None and then:
            return classify(then)
        return reason
    if program == "uvx":
        return _uvx(args)[0]
    if program == "pipx":
        if args[:1] == ["install"] and len(args) == 2 and EXACT.match(args[1]):
            return None
        return ToolUnpinned("pipx in a form the gate does not recognise (only `pipx install name==1.2.3`)")
    if program == "npm":
        return _npm(args)
    if program == "npx":
        return _npx(args)
    if program in UNUSED_INSTALLERS:
        return f"{program} is a package manager the gate does not recognise"
    if program in SYSTEM_INSTALLERS and "install" in args[:2]:
        return f"{program} install resolves at run time"
    return None


# ---------------------------------------------------------------------------
# The workflows
# ---------------------------------------------------------------------------


def _get(node: Any, key: str) -> Any:
    """The value node of ``key`` in a mapping node, or None."""
    import yaml

    if not isinstance(node, yaml.MappingNode):
        return None
    for key_node, value_node in node.value:
        if isinstance(key_node, yaml.ScalarNode) and key_node.value == key:
            return value_node
    return None


def _steps(text: str) -> list[tuple[int, int, int, str]]:
    """Each step's first and last line (0-based), its ``run`` value's first
    line, and the ``run`` value as the runner reads it."""
    import yaml

    lines = text.splitlines()
    root = yaml.compose(text)
    jobs = _get(root, "jobs")
    out: list[tuple[int, int, int, str]] = []
    if not isinstance(jobs, yaml.MappingNode):
        return out
    for _, job in jobs.value:
        steps = _get(job, "steps")
        if not isinstance(steps, yaml.SequenceNode):
            continue
        for step in steps.value:
            run = _get(step, "run")
            if isinstance(run, yaml.ScalarNode):
                # A node's end mark is where the next token starts: where
                # that token opens its line, the line is not the step's.
                # Blank lines and the comment block above the next step,
                # shallower than this step's keys, are not this step's.
                end = step.end_mark
                opens_line = end.line >= len(lines) or not lines[end.line][:end.column].strip()
                last = end.line - 1 if opens_line else end.line
                while last > step.start_mark.line and last < len(lines) and (
                    not lines[last].strip()
                    or (lines[last].lstrip().startswith("#")
                        and len(lines[last]) - len(lines[last].lstrip()) < step.start_mark.column)
                ):
                    last -= 1
                out.append((step.start_mark.line, last, run.start_mark.line, run.value))
    return out


def _exemption(lines: list[str], first: int, last: int) -> tuple[bool, bool]:
    """Whether a step carries an exemption, and whether one found has no
    reason: the step's own lines, and the comment block directly above it."""
    span = list(range(first, min(last + 1, len(lines))))
    above = first - 1
    while above >= 0 and lines[above].strip().startswith("#"):
        span.append(above)
        above -= 1
    found = empty = False
    for i in span:
        match = EXEMPT.search(lines[i])
        if match:
            found = True
            empty = empty or not match.group(1)
    return found, empty


def check_text(text: str, path: str) -> tuple[list[Refusal], dict[str, list[int]]]:
    """The refusals in one workflow's text, and the line of each ``uv==``
    pin by its version."""
    import yaml

    try:
        steps = _steps(text)
    except yaml.YAMLError as exc:
        return [Refusal(path, 0, "", f"the workflow does not load as YAML ({exc})")], {}
    lines = text.splitlines()
    refusals: list[Refusal] = []
    uv_pins: dict[str, list[int]] = {}
    for first, last, run_line, script in steps:
        found, empty = _exemption(lines, first, last)
        try:
            cmds = commands(script)
        except Unreadable as exc:
            cmds, unread = [], str(exc)
        else:
            unread = ""
        failed: list[tuple[str, str]] = [("", unread)] if unread else []
        for cmd in cmds:
            for word in cmd:
                if word.startswith("uv=="):
                    uv_pins.setdefault(word[4:], []).append(run_line + 1)
            reason = classify(cmd)
            if reason is not None:
                failed.append((" ".join(cmd), reason))
        for command, reason in failed:
            if found and not empty and not isinstance(reason, ToolUnpinned):
                continue
            if empty:
                reason += " (its lock-exempt comment gives no reason)"
            refusals.append(Refusal(path, run_line + 1, command, reason))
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
        print("\nInstall the tools from the lock (`uv sync --locked --extra dev`), pin the "
              "tool exactly, or add `# lock-exempt: <reason>` to the step.", file=sys.stderr)
        return 1
    print("Every workflow install comes from uv.lock, an exact pin, or a stated exemption.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
