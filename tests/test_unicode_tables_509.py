"""The Unicode tables of `vera/library/unicode.vera` are the Unicode Character
Database's (#509): `scripts/unicode_tables.py --check`.

The data files are not in the repository.  The script pins a digest of each
property's values over every scalar value, and the check decodes the block,
compares every digest and encodes the values again.  These tests hold the
shipped block to it, hold the check to refusing a change to each table, to the
version and to the form, and hold the reader of the data files to a folder of
small ones, written here.
"""

from __future__ import annotations

import hashlib
import re
from collections.abc import Iterator
from pathlib import Path
from types import ModuleType

import pytest

from tests.unicode_spec_oracle import ROOT, tables

UT: ModuleType = tables()
BLOCK: str = UT.block_of(ROOT)

TABLES = tuple(re.findall(r"fn (vera_\w+)\(@Unit", BLOCK))


def test_the_shipped_block_is_the_standards() -> None:
    assert UT.errors(BLOCK) == []


def test_every_table_is_read_and_every_value_is_pinned() -> None:
    assert len(TABLES) == 11
    assert set(UT.decode(BLOCK)) == set(UT.DIGESTS)
    assert len(set(UT.DIGESTS.values())) == len(UT.DIGESTS)


@pytest.mark.parametrize("name", TABLES)
def test_a_changed_table_is_refused(name: str) -> None:
    """One character of one table: a digit one higher in the rows' last field,
    or a letter of the text."""
    found = re.search(rf'fn {name}\(.*?\n  "(.*?)"\n\}}', BLOCK, re.S)
    assert found is not None
    at = found.end(1) - 1
    changed = BLOCK[:at] + chr(ord(BLOCK[at]) + 1) + BLOCK[at + 1:]
    assert UT.errors(changed) != []


@pytest.mark.parametrize(("old", "new"), [
    ("@Nat.0 == 160", "@Nat.0 == 161"),
    (">= 9 && @Nat.0 <= 13", "> 9 && @Nat.0 <= 13"),
    (f"-- Unicode {UT.VERSION}", "-- Unicode 17.0.0"),
    ("requires(true)", "requires(false)"),
])
def test_a_changed_line_is_refused(old: str, new: str) -> None:
    assert old in BLOCK
    assert UT.errors(BLOCK.replace(old, new, 1)) != []


def test_a_block_that_cannot_be_read_is_refused() -> None:
    [error] = UT.errors(BLOCK.replace("private fn vera_nd", "private vera_nd"))
    assert error.startswith("the block cannot be read: ")


@pytest.fixture
def tree(tmp_path: Path) -> Path:
    path = tmp_path / UT.LIBRARY
    path.parent.mkdir(parents=True)
    path.write_text((ROOT / UT.LIBRARY).read_text(encoding="utf-8"), encoding="utf-8",
                    newline="\n")
    return tmp_path


def _run(tree: Path, *args: str) -> int:
    status: int = UT.main([*args, "--root", str(tree)])
    return status


def test_write_restores_the_form_without_a_data_file(tree: Path) -> None:
    path = tree / UT.LIBRARY
    shipped = path.read_text(encoding="utf-8")
    assert _run(tree, "--check") == 0
    path.write_text(shipped.replace("-- The property Case_Ignorable:", "-- Case_Ignorable:"),
                    encoding="utf-8", newline="\n")
    assert _run(tree, "--check") == 1
    assert _run(tree, "--write") == 0
    assert path.read_text(encoding="utf-8") == shipped


def test_write_writes_nothing_of_wrong_values(
        tree: Path, capsys: pytest.CaptureFixture[str]) -> None:
    path = tree / UT.LIBRARY
    wrong = path.read_text(encoding="utf-8").replace("@Nat.0 == 160", "@Nat.0 == 161")
    path.write_text(wrong, encoding="utf-8", newline="\n")
    assert _run(tree, "--write") == 1
    assert path.read_text(encoding="utf-8") == wrong
    assert "White_Space: the digest of its values" in capsys.readouterr().err


def test_a_missing_marker_is_refused(tree: Path, capsys: pytest.CaptureFixture[str]) -> None:
    path = tree / UT.LIBRARY
    path.write_text(path.read_text(encoding="utf-8").replace(UT.END, ""), encoding="utf-8",
                    newline="\n")
    assert _run(tree, "--check") == 1
    assert "markers" in capsys.readouterr().err


#: Data files of a few invented rows: the shapes of line each reader meets.
_DATA = {
    "DerivedCoreProperties.txt": (
        "# a comment\n00E9..00EA    ; Alphabetic # x\n00C9          ; Uppercase\n"
        "00E9          ; Lowercase\n02B0          ; Case_Ignorable\n"
        "0301          ; InCB; Extend\n0915          ; InCB; Consonant\n"),
    "DerivedGeneralCategory.txt": "0660..0669    ; Nd\n01C5          ; Lt\n",
    "GraphemeBreakProperty.txt": "0301          ; Extend\n",
    "PropList.txt": "0020          ; White_Space\n00A0          ; White_Space\n0041 ; Hex_Digit\n",
    "SpecialCasing.txt": (
        "00DF; 00DF; 0053 0073; 0053 0053; # sharp s\n03A3; 03C2; 03A3; 03A3; Final_Sigma;\n"),
    "UnicodeData.txt": (
        "00C9;N;Lu;0;L;;;;;N;;;;00E9;\n00E9;N;Ll;0;L;;;;;N;;;00C9;;\n"
        "01C6;N;Ll;0;L;;;;;N;;;01C4;;01C5\n03A3;N;Lu;0;L;;;;;N;;;;03C3;\n"),
    "emoji-data.txt": "00A9          ; Extended_Pictographic# x\n00A9 ; Emoji\n",
}


@pytest.fixture
def data(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Iterator[Path]:
    folder = tmp_path / "ucd"
    folder.mkdir()
    for name, text in _DATA.items():
        (folder / name).write_bytes(text.encode("utf-8"))
    assert set(_DATA) == set(UT.CHECKSUMS)
    monkeypatch.setattr(UT, "CHECKSUMS", {
        name: hashlib.sha256(text.encode("utf-8")).hexdigest() for name, text in _DATA.items()})
    yield folder


def test_the_data_files_are_read(data: Path) -> None:
    held = UT.read_values(data)
    value = {name: lambda cp, v=v: v[cp] for name, v in held.items()}
    assert [cp for cp in range(0x200) if value["White_Space"](cp) == "Y"] == [0x20, 0xA0]
    assert value["Nd"](0x0665) == value["Alphabetic"](0xEA) == "Y"
    assert [value["Case"](cp) for cp in (0xC9, 0xE9, 0x01C5, 0xEA)] == [
        "Uppercase", "Lowercase", "Lt", "None"]
    assert value["Case_Ignorable"](0x02B0) == "Y"
    # A simple mapping, a full one over it, a title that is not the upper
    # case, and a conditional one, which is not read.
    assert [value["Uppercase_Mapping"](cp) for cp in (0xE9, 0xDF, 0x01C6)] == ["É", "SS", "Ǆ"]
    assert [value["Titlecase_Mapping"](cp) for cp in (0xE9, 0xDF, 0x01C6)] == ["É", "Ss", "ǅ"]
    assert value["Lowercase_Mapping"](0x03A3) == "σ"
    assert [value["Grapheme"](cp) for cp in (0x0301, 0x0915, 0xA9, 0x61)] == [
        "Extend/Extend/N", "Other/Consonant/N", "Other/None/Y", "Other/None/N"]


def test_write_from_data_writes_what_the_files_say(
        tree: Path, data: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """With the digests of the files at hand; without them, nothing."""
    path = tree / UT.LIBRARY
    before = path.read_text(encoding="utf-8")
    assert _run(tree, "--write", str(data)) == 1
    assert path.read_text(encoding="utf-8") == before
    held = UT.read_values(data)
    monkeypatch.setattr(UT, "DIGESTS", {n: UT.digest(n, v) for n, v in held.items()})
    assert _run(tree, "--write", str(data)) == 0
    assert _run(tree, "--check") == 0
    again = UT.decode(UT.block_of(tree))
    assert all(UT.digest(n, v) == UT.DIGESTS[n] for n, v in again.items())


def test_another_versions_file_is_refused(
        tree: Path, data: Path, capsys: pytest.CaptureFixture[str]) -> None:
    (data / "PropList.txt").write_bytes(b"0020 ; White_Space\n")
    assert _run(tree, "--write", str(data)) == 1
    assert f"PropList.txt is not the file of Unicode {UT.VERSION}" in capsys.readouterr().err
