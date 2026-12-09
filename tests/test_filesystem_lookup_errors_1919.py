"""A filesystem error at an import's lookup, or at the command's own file,
is a diagnostic about the program or the command line, never an internal
compiler error (#1919).

Two sites ask the filesystem about a source file before it is read, and each
caught only "no such file":

* the resolver's lookup (spec §8.6.1) asked ``Path.is_file()`` of each
  candidate, which on Python 3.12 raises every error but ENOENT, ENOTDIR,
  EBADF and ELOOP (a directory on the module's path that cannot be entered
  raised ``PermissionError``), and on Python 3.14 answers ``False`` for all
  of them, so the same tree was ``E699`` on one interpreter and a false
  "no file found" (``E012``) on the other;
* each command caught ``FileNotFoundError`` around the read of the file it
  names (``E900``), and any other ``OSError`` reached the command's
  catch-all, ``E699``.

The lookup now asks ``os.stat`` itself and decides the answer: an error that
says no file is there (ENOENT, ENOTDIR, ELOOP, ENAMETOOLONG) is "not this
candidate", and any other (EACCES) is ``E013`` at the import, naming the
error, since the lookup cannot tell whether the file the import names is
there.  The command's own file is ``E900`` for an error that says no file is
there, and ``E913``, naming the error, for one that cannot be read.

The class, by enumeration: the position of the failure (the candidate beside
the importing file, the candidate under the project root, a middle directory
of a module's path, the command's own file) against the errno (EACCES on a
directory, EACCES on the file, ENOENT, ENOTDIR, ELOOP, ENAMETOOLONG), at
``vera check``, ``verify``, ``compile`` and ``run``.  Each cell runs twice:
with the errno injected where the filesystem answers (``os.stat`` at the
lookup, the read for the file itself), on every platform, and with the tree
built to raise it, on a POSIX system where ``chmod`` stops the process.
"""

from __future__ import annotations

import errno
import itertools
import os
import pathlib
from collections.abc import Callable, Iterator

import pytest

from tests import pipeline

# A class instrument (tests/matrix_sample.py): a pull request runs a sample
# of its cells, and all of them when it changes this file or a module that
# decides the class: the resolver's lookup, the command's read of its own
# file, and the diagnostics they build.
pytestmark = pytest.mark.matrix(decides=[
    "vera/resolver.py",
    "vera/cli.py",
    "vera/command_errors.py",
])

HDR = "  requires(true)\n  ensures(true)\n  effects(pure)\n"
LONG = "n" * 300  # a name longer than any filesystem's NAME_MAX


def fn(name: str, body: str) -> str:
    return f"public fn {name}(@Unit -> @Int)\n{HDR}{{\n  {body}\n}}\n"


def write(root: pathlib.Path, rel: str, text: str) -> pathlib.Path:
    path = root / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    return path


def same(a: str | os.PathLike[str], b: pathlib.Path) -> bool:
    return (os.path.normcase(os.path.abspath(os.fspath(a)))
            == os.path.normcase(os.path.abspath(b)))


COMMANDS = ("check", "verify", "compile", "run")
POSITIONS = ("beside", "root", "middle", "own")
FAULTS = {
    "eacces_dir": errno.EACCES,
    "eacces_file": errno.EACCES,
    "enoent": errno.ENOENT,
    "enotdir": errno.ENOTDIR,
    "eloop": errno.ELOOP,
    "enametoolong": errno.ENAMETOOLONG,
}


def expected(position: str, fault: str) -> str:
    """The code each cell's answer carries."""
    unreadable = fault.startswith("eacces")
    if position == "own":
        return "E913" if unreadable else "E900"
    return "E013" if unreadable else "E012"


#: Per import position: the module path the program imports, the directory
#: on that path a directory fault breaks, and the files of the tree, the
#: module's own file last.  `beside`: the document imports `locked.dep`, so
#: the candidate beside it is the one under the root too.  `root`: a module
#: in `sub/` imports `lib.dep`, which is not beside it, so the lookup reaches
#: the candidate under the root.  `middle`: `a.b.dep`, broken at `a`.
_LAYOUT = {
    "beside": ("locked.dep", "locked", {
        "main.vera": "import locked.dep(d);\n\n" + fn("main", "d(())"),
    }),
    "root": ("lib.dep", "lib", {
        "main.vera": "import sub.mid(m);\n\n" + fn("main", "m(())"),
        "sub/mid.vera": "import lib.dep(d);\n\n" + fn("m", "d(())"),
    }),
    "middle": ("a.b.dep", "a", {
        "main.vera": "import a.b.dep(d);\n\n" + fn("main", "d(())"),
    }),
}


def _module_file(mod: str, fault: str) -> str:
    parts = mod.split(".")
    if fault == "enametoolong":
        parts[-1] = LONG
    return "/".join(parts) + ".vera"


def _diagnose(command: str, entry: pathlib.Path) -> list[tuple[str, str]]:
    """The codes `vera <command> --json` reports for *entry*, in order, each
    with the file its location names."""
    result = pipeline.cli(command, "--json", entry)
    assert result.returncode == 1, (command, result.stdout, result.stderr)
    envelope = result.json()
    return [(d["error_code"], d["location"].get("file", ""))
            for d in envelope["diagnostics"]]


def _assert_answer(
    got: list[tuple[str, str]], code: str, where: pathlib.Path,
    cell: tuple[str, ...],
) -> None:
    """The first diagnostic carries *code* and is placed in *where*, the
    file that holds the failing import (or the command's own file), and no
    diagnostic is E699."""
    assert "E699" not in [c for c, _ in got], (cell, got)
    assert got and got[0][0] == code, (cell, got)
    assert same(got[0][1], where), (cell, got, where)


def _where(root: pathlib.Path, position: str, entry: pathlib.Path) -> pathlib.Path:
    """The file whose import fails: `sub/mid.vera` for `root`, else the
    file the command names."""
    return root / "sub" / "mid.vera" if position == "root" else entry


# =====================================================================
# The errno injected, on every platform
# =====================================================================


def _inject(
    monkeypatch: pytest.MonkeyPatch, position: str, fault: str,
    target: pathlib.Path,
) -> list[str]:
    """Raise *fault*'s errno where the filesystem answers about *target*:
    ``os.stat`` at the lookup, or the read of the file (the module's for
    EACCES on the file, the command's own for its own file).  Returns the
    list each raise appends to."""
    import vera.cli
    import vera.resolver

    raised: list[str] = []
    code = FAULTS[fault]

    def fail(path: object) -> None:
        raised.append(os.fspath(path))  # type: ignore[arg-type]
        raise OSError(code, os.strerror(code), os.fspath(path))  # type: ignore[arg-type]

    if position == "own":
        real_read = vera.cli.read_source

        def read_own(path: object, *args: object, **kw: object) -> str:
            if same(path, target):  # type: ignore[arg-type]
                fail(path)
            return real_read(path, *args, **kw)  # type: ignore[arg-type]

        monkeypatch.setattr(vera.cli, "read_source", read_own)
    elif fault == "eacces_file":
        real_module_read = vera.resolver.read_source

        def read_module(path: object, *args: object, **kw: object) -> str:
            if same(path, target):  # type: ignore[arg-type]
                fail(path)
            return real_module_read(path, *args, **kw)  # type: ignore[arg-type]

        monkeypatch.setattr(vera.resolver, "read_source", read_module)
    else:
        real_stat = os.stat

        def stat(path: object, *args: object, **kw: object) -> os.stat_result:
            if same(path, target):  # type: ignore[arg-type]
                fail(path)
            return real_stat(path, *args, **kw)  # type: ignore[arg-type]

        monkeypatch.setattr(os, "stat", stat)
    return raised


def _injected_tree(root: pathlib.Path, position: str, fault: str) -> tuple[pathlib.Path, pathlib.Path]:
    """The readable tree for *position*, and the file the injection fails."""
    dep = fn("d", "7")
    if position == "own":
        entry = write(root, "main.vera", fn("main", "7"))
        return entry, entry
    mod, _, files = _LAYOUT[position]
    for rel, text in files.items():
        write(root, rel, text)
    target = write(root, _module_file(mod, "enoent"), dep)
    return root / "main.vera", target


CELLS = list(itertools.product(POSITIONS, FAULTS, COMMANDS))


@pytest.mark.parametrize(("position", "fault", "command"), CELLS)
def test_injected(
    tmp_path: pathlib.Path, monkeypatch: pytest.MonkeyPatch,
    position: str, fault: str, command: str,
) -> None:
    entry, target = _injected_tree(tmp_path, position, fault)
    raised = _inject(monkeypatch, position, fault, target)
    codes = _diagnose(command, entry)
    assert raised, "the injected failure did not run"
    _assert_answer(codes, expected(position, fault),
                   _where(tmp_path, position, entry), (position, fault, command))


# =====================================================================
# The tree built to raise it, on POSIX where chmod stops the process
# =====================================================================


def _chmod_stops() -> bool:
    return os.name == "posix" and os.geteuid() != 0


@pytest.fixture
def restore_modes() -> Iterator[list[pathlib.Path]]:
    """Paths a cell took every permission from, given them back at the end
    so the temporary tree can be removed."""
    locked: list[pathlib.Path] = []
    yield locked
    for path in locked:
        os.chmod(path, 0o755)


def _real_tree(
    root: pathlib.Path, position: str, fault: str,
    locked: list[pathlib.Path],
) -> pathlib.Path:
    """Build the tree whose lookup or read raises *fault*'s errno, and
    return the path the command names."""
    dep = fn("d", "7")
    lock: Callable[[pathlib.Path], None] = lambda p: (locked.append(p), os.chmod(p, 0))  # noqa: E731
    if position == "own":
        if fault == "eacces_dir":
            entry = write(root, "locked/main.vera", fn("main", "7"))
            lock(root / "locked")
        elif fault == "eacces_file":
            entry = write(root, "main.vera", fn("main", "7"))
            lock(entry)
        elif fault == "enoent":
            entry = root / "main.vera"
        elif fault == "enotdir":
            write(root, "plain", "not a directory\n")
            entry = root / "plain" / "main.vera"
        elif fault == "eloop":
            entry = root / "main.vera"
            entry.symlink_to(entry)
        else:
            entry = root / f"{LONG}.vera"
        return entry
    mod, broken, files = _LAYOUT[position]
    for rel, text in files.items():
        if fault == "enametoolong":
            # The import names the long module, so its lookup asks the
            # filesystem about a name too long for any file to have.
            text = text.replace(f"import {mod}(", f"import {_long_module(mod)}(")
        write(root, rel, text)
    module = root / _module_file(mod, fault)
    if fault == "eacces_dir":
        write(root, _module_file(mod, fault), dep)
        lock(root / broken)
    elif fault == "eacces_file":
        lock(write(root, _module_file(mod, fault), dep))
    elif fault == "enotdir":
        write(root, broken, "not a directory\n")
    elif fault == "eloop":
        module.parent.mkdir(parents=True, exist_ok=True)
        module.symlink_to(module)
    elif fault == "enametoolong":
        # The module's directory exists, so the lookup reaches the long name
        # itself: macOS answers ENOENT for a missing directory before it
        # looks at the length of the name after it.
        module.parent.mkdir(parents=True, exist_ok=True)
    # enoent: the module is not written.
    return root / "main.vera"


@pytest.mark.skipif(not _chmod_stops(),
                    reason="chmod does not stop a read on Windows or as root")
@pytest.mark.parametrize(("position", "fault", "command"), CELLS)
def test_on_disk(
    tmp_path: pathlib.Path, restore_modes: list[pathlib.Path],
    monkeypatch: pytest.MonkeyPatch,
    position: str, fault: str, command: str,
) -> None:
    entry = _real_tree(tmp_path, position, fault, restore_modes)
    seen = _watch_lookup_errnos(monkeypatch) if position != "own" else []
    codes = _diagnose(command, entry)
    _assert_answer(codes, expected(position, fault),
                   _where(tmp_path, position, entry), (position, fault, command))
    if fault == "enametoolong" and position != "own":
        # E012 alone does not tell a name too long from a missing one: the
        # lookup must have been refused the long name by the filesystem.
        assert errno.ENAMETOOLONG in seen, (position, command, seen)


def _long_module(mod: str) -> str:
    """*mod* with its last segment the over-long name (a legal identifier)."""
    return ".".join([*mod.split(".")[:-1], LONG])


def _watch_lookup_errnos(monkeypatch: pytest.MonkeyPatch) -> list[int]:
    """The errno of each `os.stat` that fails on a module candidate (a
    `.vera` path), recorded and re-raised unchanged."""
    real_stat = os.stat
    seen: list[int] = []

    def stat(path: object, *args: object, **kw: object) -> os.stat_result:
        try:
            return real_stat(path, *args, **kw)  # type: ignore[arg-type]
        except OSError as exc:
            if os.fspath(path).endswith(".vera"):  # type: ignore[arg-type]
                seen.append(exc.errno or 0)
            raise

    monkeypatch.setattr(os, "stat", stat)
    return seen


# =====================================================================
# The reported instance, and the pins
# =====================================================================


@pytest.mark.skipif(not _chmod_stops(),
                    reason="chmod does not stop a read on Windows or as root")
def test_repro_1919_locked_directory(
    tmp_path: pathlib.Path, restore_modes: list[pathlib.Path],
) -> None:
    """The issue's tree: `locked/` at mode 000, the module inside it.  Was
    E699, `PermissionError`, at every command; now E013 at the import,
    naming the error."""
    entry = write(tmp_path, "main.vera",
                  "import locked.dep(d);\n\n" + fn("main", "d(())"))
    write(tmp_path, "locked/dep.vera", fn("d", "7"))
    os.chmod(tmp_path / "locked", 0)
    restore_modes.append(tmp_path / "locked")
    for command in COMMANDS:
        result = pipeline.cli(command, "--json", entry)
        diags = result.json()["diagnostics"]
        assert diags[0]["error_code"] == "E013", (command, diags)
        assert diags[0]["location"]["line"] == 1, diags[0]
        assert "Permission denied" in diags[0]["description"], diags[0]
        assert "E699" not in [d["error_code"] for d in diags]


def test_repro_1919_lookup_permission_error_injected(
    tmp_path: pathlib.Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The issue's tree with the lookup's EACCES injected, so it runs on
    every platform: E013 at the import, its text whole."""
    entry, target = _injected_tree(tmp_path, "beside", "eacces_dir")
    raised = _inject(monkeypatch, "beside", "eacces_dir", target)
    result = pipeline.cli("check", "--json", entry)
    assert raised
    diags = result.json()["diagnostics"]
    d = diags[0]
    err = PermissionError(errno.EACCES, os.strerror(errno.EACCES), raised[0])
    assert d["error_code"] == "E013", diags
    assert d["description"] == (
        f"Cannot read imported module 'locked.dep': looking up "
        f"'locked/dep.vera' failed: {err}"), d
    assert d["location"]["line"] == 1 and d["location"]["column"] == 1, d
    assert d["spec_ref"] == 'Chapter 8, Section 8.6.1 "Path Mapping"', d
    assert d["rationale"] and d["fix"], d


def test_repro_1919_own_file_unreadable_injected(
    tmp_path: pathlib.Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The command's own file, unreadable: E913 naming the error, as text on
    stderr and under --json, where it was E699."""
    entry, target = _injected_tree(tmp_path, "own", "eacces_file")
    _inject(monkeypatch, "own", "eacces_file", target)
    text = pipeline.cli("check", entry)
    assert text.returncode == 1
    assert text.stderr.startswith(f"[E913] Error at {entry}:"), text.stderr
    assert f"cannot read the source file {entry}: Permission denied" in text.stderr
    d = pipeline.cli("check", "--json", entry).json()["diagnostics"][0]
    assert d["error_code"] == "E913"
    assert d["description"] == (
        f"cannot read the source file {entry}: Permission denied")


def test_unenterable_candidate_beside_shadows_the_root_one(
    tmp_path: pathlib.Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """`sub/mid.vera` imports `locked.dep`; the candidate beside it cannot be
    looked up, and a readable `locked/dep.vera` lies under the root.  The
    lookup cannot tell whether the importer's own module is there, which
    §8.6.1 would take first, so it refuses (E013) rather than read the
    root's module in its place."""
    write(tmp_path, "main.vera", "import sub.mid(m);\n\n" + fn("main", "m(())"))
    write(tmp_path, "sub/mid.vera", "import locked.dep(d);\n\n" + fn("m", "d(())"))
    write(tmp_path, "locked/dep.vera", fn("d", "7"))
    target = tmp_path / "sub" / "locked" / "dep.vera"
    raised = _inject(monkeypatch, "beside", "eacces_dir", target)
    for command in COMMANDS:
        codes = _diagnose(command, tmp_path / "main.vera")
        _assert_answer(codes, "E013", tmp_path / "sub" / "mid.vera",
                       ("shadow", command))
    assert raised


def test_absent_candidate_beside_falls_through_to_the_root(
    tmp_path: pathlib.Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The same tree with the candidate beside raising an error that says no
    file is there (ENOTDIR): §8.6.1 goes on to the root's module, and the
    program runs, `7`."""
    write(tmp_path, "main.vera", "import sub.mid(m);\n\n" + fn("main", "m(())"))
    write(tmp_path, "sub/mid.vera", "import locked.dep(d);\n\n" + fn("m", "d(())"))
    write(tmp_path, "locked/dep.vera", fn("d", "7"))
    target = tmp_path / "sub" / "locked" / "dep.vera"
    raised = _inject(monkeypatch, "beside", "enotdir", target)
    result = pipeline.cli("run", "--json", tmp_path / "main.vera")
    assert result.returncode == 0, result.stdout
    assert result.json()["value"] == 7
    assert raised


@pytest.mark.parametrize("fault", sorted(FAULTS))
def test_language_server_reports_the_import(
    tmp_path: pathlib.Path, monkeypatch: pytest.MonkeyPatch, fault: str,
) -> None:
    """The language server resolves through the same lookup: its published
    diagnostics carry the import's code, and analysis does not raise."""
    from vera.lsp.features import analyze, to_lsp_diagnostics
    from vera.obligations.session import VerificationSession

    entry, target = _injected_tree(tmp_path, "beside", fault)
    source = entry.read_text(encoding="utf-8")
    raised = _inject(monkeypatch, "beside", fault, target)
    analysis = analyze(VerificationSession(), entry.as_uri(), source)
    codes = [d.code for d in to_lsp_diagnostics(analysis)]
    assert raised
    assert "E699" not in codes
    assert codes[0] == expected("beside", fault), codes



#: The commands that read a file and are not in the matrix above: each read
#: its own file through the same wrapper (`fmt` through its own byte read),
#: and caught only `FileNotFoundError`, so `test` reported E699 and the rest
#: printed a traceback.
OTHER_COMMANDS = ("parse", "ast", "fmt", "test", "serve")


@pytest.mark.parametrize(("fault", "command"),
                         list(itertools.product(FAULTS, OTHER_COMMANDS)))
def test_other_commands_own_file(
    tmp_path: pathlib.Path, monkeypatch: pytest.MonkeyPatch,
    fault: str, command: str,
) -> None:
    entry, target = _injected_tree(tmp_path, "own", fault)
    raised = _inject(monkeypatch, "own", fault, target)
    if command == "fmt":
        code = FAULTS[fault]
        real_read_bytes = pathlib.Path.read_bytes

        def read_bytes(self: pathlib.Path) -> bytes:
            if same(self, target):
                raised.append(str(self))
                raise OSError(code, os.strerror(code), str(self))
            return real_read_bytes(self)

        monkeypatch.setattr(pathlib.Path, "read_bytes", read_bytes)
    result = pipeline.cli(command, entry)
    assert raised, "the injected failure did not run"
    assert result.returncode == 1, (command, result.stdout, result.stderr)
    want = expected("own", fault)
    assert result.stderr.startswith(f"[{want}] Error at {entry}:"), result.stderr
