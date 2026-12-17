"""#509: the six string classifiers and `string_capitalize` (spec §9.6.22).

The rules:

- `string_is_digit`, `string_is_alpha`, `string_is_alphanumeric` and
  `string_is_whitespace` are true when the string is non-empty and every
  byte is in the class: `0`..`9`; `A`..`Z` and `a`..`z`; either; tab,
  `\\n`, `\\v`, `\\f`, `\\r` and space.
- `string_is_upper` is true when the string holds an upper-case letter and
  no lower-case one; `string_is_lower` is its mirror.
- `string_capitalize` upper-cases the first byte and lower-cases the rest,
  the ASCII letters only.

These replace `is_digit`, `is_alpha`, `is_alphanumeric`, `is_whitespace`,
`is_upper` and `is_lower`, which looked at the first byte alone, and
`char_to_upper` and `char_to_lower`, which changed the first byte alone.
Each of the seven is a library function written in Vera
(`vera/library/string.vera`).

The instrument is a matrix of strings built from structure, by every host
a compiled module runs on.  The classes of byte are digit, upper-case
letter, lower-case letter, whitespace and other; the strings are the empty
string, each boundary byte of each class alone (the first and last byte of
each range and the bytes either side of it, and every whitespace byte),
every ordered pair of the classes, and a byte of each class at the first,
middle and last position of a string of each other class.  Each string goes
through all seven functions.  The hosts are the native runtime, on a
parameter at run time, and the browser runtime (Node) and a WASI 0.2
component, on literals in one program.  The oracle is Python's own `str`
methods (`isdigit`, `isalpha`, `isalnum`, `isspace`, `isupper`, `islower`,
`capitalize`), which share no code with the library.  Over ASCII they agree
with the spec except that Python's `isspace` also takes the four
information separators `0x1C`..`0x1F`, which the spec's set does not; the
strings here hold none of them.
"""

from __future__ import annotations

import functools
import json
import subprocess
import tempfile
from pathlib import Path

import pytest

from tests import pipeline
from tests.node_helpers import harness_command, needs_node
from vera.codegen import CompileResult
from vera.runtime.wasi_host import execute_wasi_p2

pytestmark = pytest.mark.matrix(decides=[
    "vera/library/string.vera",
    "vera/prelude.py",
])

FUNCTIONS = (
    "string_is_digit", "string_is_alpha", "string_is_alphanumeric",
    "string_is_whitespace", "string_is_upper", "string_is_lower",
    "string_capitalize",
)

#: One representative of each class, for the pairs and the positions.
CLASSES = {"digit": "7", "upper": "Q", "lower": "q", "space": " ", "other": "!"}

#: Each range's first and last byte and the bytes either side of it, every
#: whitespace byte, and the controls either side of the whitespace run.
BOUNDARY = (
    "/", "0", "9", ":",
    "@", "A", "Z", "[",
    "`", "a", "z", "{",
    "\x08", "\t", "\n", "\x0b", "\x0c", "\r", "\x0e", " ", "\x7f", "~",
)


def _strings() -> tuple[str, ...]:
    out: list[str] = [""]
    out += BOUNDARY
    reps = list(CLASSES.values())
    out += [a + b for a in reps for b in reps]
    for base in reps:
        for byte in reps:
            if byte == base:
                continue
            for at in (0, 2, 4):
                text = [base] * 5
                text[at] = byte
                out.append("".join(text))
    # Unique, in order: a string the axes build twice is one cell.
    return tuple(dict.fromkeys(out))


STRINGS = _strings()


def _id(text: str) -> str:
    """A test id with no backslash and no control byte (#2012)."""
    if text == "":
        return "empty"
    return "".join(c if c.isalnum() else f"x{ord(c):02x}" for c in text)


def oracle(text: str) -> str:
    """The row the program prints for *text*, from Python's `str`."""
    assert all(not 0x1C <= ord(c) <= 0x1F for c in text)
    bools = (text.isdigit(), text.isalpha(), text.isalnum(), text.isspace(),
             text.isupper(), text.islower())
    return "|".join([*("true" if b else "false" for b in bools),
                     _bytes(text.capitalize())])


def _bytes(text: str) -> str:
    """How the row prints *text*: the integer value of each of its bytes."""
    return "[" + ", ".join(str(b) for b in text.encode("utf-8")) + "]"


_ROW = """\
public fn row(@String -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  "\\(string_is_digit(@String.0))|\\(string_is_alpha(@String.0))|\\(string_is_alphanumeric(@String.0))|\\(string_is_whitespace(@String.0))|\\(string_is_upper(@String.0))|\\(string_is_lower(@String.0))|\\(show(array_map(string_to_bytes(string_capitalize(@String.0)), fn(@Byte -> @Int) effects(pure) { byte_to_int(@Byte.0) })))"
}
"""


def _literal(text: str) -> str:
    """*text* as a Vera string literal."""
    escapes = {"\t": "\\t", "\n": "\\n", "\r": "\\r"}
    out = []
    for c in text:
        assert c not in '"\\'
        if c in escapes:
            out.append(escapes[c])
        elif ord(c) < 0x20 or ord(c) == 0x7F:
            out.append(f"\\u{{{ord(c):02X}}}")
        else:
            out.append(c)
    return '"' + "".join(out) + '"'


def _batch_program() -> str:
    lines = [f'  IO.print(row({_literal(text)}));\n  IO.print("\\n");'
             for text in STRINGS]
    return (_ROW + "\npublic fn main(@Unit -> @Unit)\n  requires(true)\n"
            "  ensures(true)\n  effects(<IO>)\n{\n" + "\n".join(lines)
            + "\n  ()\n}\n")


def _compile(source: str, name: str) -> CompileResult:
    compiled = pipeline.compile(source, file=f"{name}.vera")
    assert compiled.ok, [d.description for d in compiled.diagnostics][:5]
    return compiled.result


@functools.cache
def _row_module() -> CompileResult:
    return _compile(_ROW, "rows")


@functools.cache
def _batch_output(host: str) -> tuple[str, ...]:
    result = _compile(_batch_program(), "batch")
    if host == "wasi-p2":
        out = execute_wasi_p2(result).stdout
    else:
        assert host == "browser"
        with tempfile.TemporaryDirectory() as tmp:
            wasm = Path(tmp) / "batch.wasm"
            wasm.write_bytes(result.wasm_bytes)
            proc = subprocess.run(
                harness_command(wasm, "--fn", "main"),
                capture_output=True, text=True, encoding="utf-8", timeout=600,
                check=False)
        assert proc.returncode == 0, proc.stderr
        envelope = json.loads(proc.stdout)
        assert envelope["error"] is None, envelope["error"]
        out = str(envelope["stdout"])
    lines = tuple(out.split("\n")[:-1])
    assert len(lines) == len(STRINGS), (host, len(lines))
    return lines


def _row(text: str, host: str) -> str:
    if host == "native":
        ran = pipeline.run(_row_module(), "row", raw_args=[text])
        assert ran.trap is None, (text, ran.trap)
        assert isinstance(ran.value, str)
        return ran.value
    return _batch_output(host)[STRINGS.index(text)]


def _wrong(text: str, host: str) -> list[str]:
    """Each function whose answer on *text* differs from the oracle's."""
    got = _row(text, host).split("|")
    want = oracle(text).split("|")
    return [f"{name}: got {g}, want {w}"
            for name, g, w in zip(FUNCTIONS, got, want, strict=True) if g != w]


_HOSTS = [
    "native",
    pytest.param("browser", marks=needs_node),
    "wasi-p2",
]


@pytest.mark.parametrize("host", _HOSTS)
@pytest.mark.parametrize("text", STRINGS, ids=[_id(t) for t in STRINGS])
def test_each_string_through_each_function(text: str, host: str) -> None:
    assert _wrong(text, host) == []


# ---------------------------------------------------------------------------
# The reported instances, unparametrised
# ---------------------------------------------------------------------------

def _value(call: str, result: str) -> object:
    src = (f"public fn f(-> @{result})\n  requires(true)\n  ensures(true)\n"
           f"  effects(pure)\n{{\n  {call}\n}}\n")
    ran = pipeline.run(src, "f", file="repro.vera")
    assert ran.trap is None, ran.trap
    return ran.value


def test_repro_digit_looks_at_every_byte() -> None:
    """`is_digit("1abc")` was true: it read the first byte alone."""
    assert _value('string_is_digit("1abc")', "Bool") in (False, 0)


def test_repro_digit_of_the_empty_string() -> None:
    assert _value('string_is_digit("")', "Bool") in (False, 0)


def test_repro_capitalize_lowers_the_rest() -> None:
    """`char_to_upper("aBC dEF")` was `"ABC dEF"`: the rest went unchanged."""
    assert _value('string_capitalize("aBC dEF")', "String") == "Abc def"


@pytest.mark.parametrize("old", [
    "is_digit", "is_alpha", "is_alphanumeric", "is_whitespace", "is_upper",
    "is_lower", "char_to_upper", "char_to_lower",
])
def test_repro_an_old_name_is_refused(old: str) -> None:
    """Each old name is gone, with no alias: a call is an unresolved
    function (E200)."""
    result = "Bool" if old.startswith("is_") else "String"
    src = (f"public fn f(@String -> @{result})\n  requires(true)\n  ensures(true)\n"
           f"  effects(pure)\n{{\n  {old}(@String.0)\n}}\n")
    checked = pipeline.check(src, file="old.vera")
    assert [d.error_code for d in checked.diagnostics] == ["E200"], [
        (d.error_code, d.description) for d in checked.diagnostics]


def test_repro_to_string_is_refused() -> None:
    """`to_string` was a second spelling of `int_to_string`: it is gone."""
    src = ("public fn f(@Int -> @String)\n  requires(true)\n  ensures(true)\n"
           "  effects(pure)\n{\n  to_string(@Int.0)\n}\n")
    checked = pipeline.check(src, file="old.vera")
    assert [d.error_code for d in checked.diagnostics] == ["E200"], [
        (d.error_code, d.description) for d in checked.diagnostics]


def test_the_strings_hold_every_axis() -> None:
    """The axes are where the docstring says: the empty string, each
    boundary byte, the 25 pairs and the 60 positions, less what two axes
    build alike."""
    assert "" in STRINGS
    assert set(BOUNDARY) <= set(STRINGS)
    assert "7!" in STRINGS and "!7" in STRINGS
    assert "q7777" in STRINGS and "77q77" in STRINGS and "7777q" in STRINGS
