#!/usr/bin/env python
"""Validate Vera's built wheel and source distribution contents."""

from __future__ import annotations

import configparser
from email.parser import Parser
from pathlib import Path
import sys
import tarfile
import tomllib
import zipfile


ROOT = Path(__file__).resolve().parent.parent

#: The licence files both archives carry: Vera's own, and the notices of the
#: work its files are derived from or copy (FDLIBM's, for
#: `vera/library/math.vera`, and the Unicode Character Database's, for
#: `vera/library/unicode.vera` and a test fixture), which `pyproject.toml`'s `license-files` names.
LICENCE_FILES = ("LICENSE", "THIRD_PARTY_LICENSES.md")


def _project_identity() -> tuple[str, str]:
    data = tomllib.loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))
    project = data["project"]
    return str(project["name"]), str(project["version"])


def _library_files() -> set[str]:
    """The standard library's source files, as package-relative POSIX
    paths (``vera/library/json.vera``): the compiler reads every one of
    them (spec section 9.1.2), so an archive missing one installs a
    compiler that cannot compile a program.  Read from the tree, not from
    ``vera.prelude``: the job that runs this script installs only the build
    tools, and the tree's files are held to ``LIBRARY_FILES`` by
    ``tests/test_library_in_module_1731.py``."""
    return {
        path.relative_to(ROOT).as_posix()
        for path in (ROOT / "vera" / "library").glob("*.vera")
    }


def _check_library(names: set[str], prefix: str, source: str) -> None:
    """The archive's ``vera/library/*.vera`` files are the tree's, no more
    and no fewer, and there is at least one: a file left behind in a cached
    build directory is as wrong as a file missing."""
    expected = {f"{prefix}{rel}" for rel in _library_files()}
    if not expected:
        raise ValueError(f"{source}: vera/library holds no .vera files")
    archived = {
        member for member in names
        if member.startswith(f"{prefix}vera/library/")
        and member.endswith(".vera")
    }
    if archived != expected:
        raise ValueError(
            f"{source}: library files differ: missing "
            f"{sorted(expected - archived)}, unexpected "
            f"{sorted(archived - expected)}"
        )


def _check_metadata(raw: bytes, name: str, version: str, source: str) -> None:
    metadata = Parser().parsestr(raw.decode("utf-8"))
    if metadata["Name"] != name:
        raise ValueError(f"{source}: Name is {metadata['Name']!r}, expected {name!r}")
    if metadata["Version"] != version:
        raise ValueError(
            f"{source}: Version is {metadata['Version']!r}, expected {version!r}"
        )


def _check_no_generated_files(names: set[str], source: str) -> None:
    bad = sorted(
        path
        for path in names
        if "/__pycache__/" in f"/{path}" or path.endswith((".pyc", ".pyo"))
    )
    if bad:
        raise ValueError(f"{source}: generated Python files included: {bad}")


def _check_wheel(path: Path, name: str, version: str) -> None:
    dist_info = f"{name}-{version}.dist-info"
    with zipfile.ZipFile(path) as archive:
        names = set(archive.namelist())
        required = {
            "vera/__init__.py",
            "vera/cli.py",
            "vera/grammar.lark",
            "vera/browser/harness.mjs",
            "vera/browser/runtime.mjs",
            f"{dist_info}/METADATA",
            f"{dist_info}/entry_points.txt",
            f"{dist_info}/RECORD",
        }
        missing = sorted(required - names)
        if missing:
            raise ValueError(f"{path.name}: required files missing: {missing}")
        _check_library(names, "", path.name)
        if any(item.startswith("tests/") for item in names):
            raise ValueError(f"{path.name}: wheel must not include tests/")
        for licence in LICENCE_FILES:
            if f"{dist_info}/licenses/{licence}" not in names:
                raise ValueError(f"{path.name}: packaged {licence} is missing")
        _check_no_generated_files(names, path.name)
        _check_metadata(
            archive.read(f"{dist_info}/METADATA"), name, version, path.name
        )

        entry_points = configparser.ConfigParser()
        entry_points.read_string(
            archive.read(f"{dist_info}/entry_points.txt").decode("utf-8")
        )
        command = entry_points.get("console_scripts", "vera", fallback="")
        if command != "vera.cli:main":
            raise ValueError(
                f"{path.name}: vera console script is {command!r}, "
                "expected 'vera.cli:main'"
            )


def _check_sdist(path: Path, name: str, version: str) -> None:
    top = f"{name}-{version}"
    with tarfile.open(path, "r:gz") as archive:
        names = {member.name for member in archive.getmembers()}
        required = {
            *(f"{top}/{licence}" for licence in LICENCE_FILES),
            f"{top}/PKG-INFO",
            f"{top}/PYPI_README.md",
            f"{top}/pyproject.toml",
            f"{top}/vera/grammar.lark",
            f"{top}/vera/browser/harness.mjs",
            f"{top}/vera/browser/runtime.mjs",
        }
        missing = sorted(required - names)
        if missing:
            raise ValueError(f"{path.name}: required files missing: {missing}")
        _check_library(names, f"{top}/", path.name)
        _check_no_generated_files(names, path.name)
        metadata_file = archive.extractfile(f"{top}/PKG-INFO")
        if metadata_file is None:
            raise ValueError(f"{path.name}: could not read PKG-INFO")
        _check_metadata(metadata_file.read(), name, version, path.name)


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    dist_dir = Path(args[0]) if args else ROOT / "dist"
    name, version = _project_identity()
    wheel = dist_dir / f"{name}-{version}-py3-none-any.whl"
    sdist = dist_dir / f"{name}-{version}.tar.gz"

    missing = [str(path) for path in (wheel, sdist) if not path.is_file()]
    if missing:
        print(f"ERROR: expected distribution files are missing: {missing}", file=sys.stderr)
        return 1

    try:
        _check_wheel(wheel, name, version)
        _check_sdist(sdist, name, version)
    except (ValueError, OSError, tarfile.TarError, zipfile.BadZipFile) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    print(f"Distribution archives for {name} {version} are complete.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
