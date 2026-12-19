"""#509: `url_decode` returns no `String` that is not UTF-8 (spec 9.6.17).

`url_decode` is defined in the standard library (`vera/library/string.vera`):
a percent-decoder from the text to its bytes, then `bytes_to_string`, the
one UTF-8 validator.  The class is every text whose decoded bytes are or are
not well-formed UTF-8, and every place a malformed escape can stand.

The matrix is exhaustive over the classes that decide the answer:

- every byte as one escape, `%XX` with upper-case digits (256 cells) and
  again with lower-case digits wherever the two spellings differ;
- every pair of two escapes whose bytes are drawn from the edges of every
  byte class (ASCII, the continuation ranges a lead byte narrows, the bytes
  that lead nothing, each lead byte's range), so every lead byte meets every
  continuation class, the overlong `%C0%80` and its kind included;
- longer sequences: surrogates (`%ED%A0%80`), values past `U+10FFFF`
  (`%F4%90%80%80`), overlong three- and four-byte forms, and their valid
  neighbours, with every proper prefix of each valid one at the end of the
  input;
- each malformed escape (`%`, `%4`, `%G1`, `%1G` and others) at the start,
  the middle and the end, alone and beside an escape that is not UTF-8 on
  either side of it;
- literal text, ASCII and not, mixed with escapes.

The oracle is written here: a percent-decoder of its own over the text's
UTF-8 bytes, then Python's strict UTF-8 decoder (not
`urllib.parse.unquote`, which replaces bytes that are not UTF-8).  Every cell
runs on the native runtime, a WASI 0.2 component and the browser runtime
(Node).  The cost gate holds the work of a decode to its input's length.
"""

from __future__ import annotations

import functools
import json
from pathlib import Path

import pytest

from tests import pipeline
from tests.test_string_is_utf8_509 import (
    RUNTIMES,
    URL_BAD_ESCAPE,
    URL_NOT_UTF8,
    _stdout,
)
from vera.codegen import CompileResult

pytestmark = pytest.mark.matrix(decides=[
    "vera/builtins.py",
    "vera/library/string.vera",
    "vera/wasm/calls_encoding.py",
])


# ---------------------------------------------------------------------------
# The oracle
# ---------------------------------------------------------------------------

_HEX = frozenset(b"0123456789abcdefABCDEF")


def expected(text: str) -> str:
    """What the program prints for `url_decode(text)`: `Ok:` and the
    decoded bytes in decimal, or `Err:` and the sentence."""
    data = text.encode("utf-8")
    out = bytearray()
    i = 0
    while i < len(data):
        if data[i] == ord("%"):
            digits = data[i + 1:i + 3]
            if len(digits) < 2 or not set(digits) <= _HEX:
                return f"Err:{URL_BAD_ESCAPE}"
            out.append(int(digits.decode("ascii"), 16))
            i += 3
        else:
            out.append(data[i])
            i += 1
    try:
        bytes(out).decode("utf-8", "strict")
    except UnicodeDecodeError:
        return f"Err:{URL_NOT_UTF8}"
    return "Ok:" + ",".join(str(b) for b in out)


# ---------------------------------------------------------------------------
# The cells
# ---------------------------------------------------------------------------

def _esc(*values: int) -> str:
    return "".join(f"%{v:02X}" for v in values)


#: The edges of every byte class: ASCII; the continuation bytes, cut where
#: `E0`, `ED`, `F0` and `F4` narrow the range that may follow them; the bytes
#: that lead nothing; and each lead byte's range at its ends.
CLASS_EDGES: tuple[int, ...] = (
    0x00, 0x41, 0x7F,
    0x80, 0x8F, 0x90, 0x9F, 0xA0, 0xBF,
    0xC0, 0xC1,
    0xC2, 0xDF,
    0xE0, 0xE1, 0xEC, 0xED, 0xEE, 0xEF,
    0xF0, 0xF1, 0xF3, 0xF4,
    0xF5, 0xFF,
)

#: Sequences of three and four bytes: valid ones at the edges of each lead
#: byte's range, and the ones that are not UTF-8 beside them.
LONG_VALID: tuple[tuple[int, ...], ...] = (
    (0xE0, 0xA0, 0x80), (0xE2, 0x82, 0xAC), (0xED, 0x9F, 0xBF),
    (0xEE, 0x80, 0x80), (0xEF, 0xBF, 0xBF),
    (0xF0, 0x90, 0x80, 0x80), (0xF0, 0x9F, 0x98, 0x80),
    (0xF3, 0xBF, 0xBF, 0xBF), (0xF4, 0x8F, 0xBF, 0xBF),
)
LONG_INVALID: tuple[tuple[int, ...], ...] = (
    (0xE0, 0x80, 0x80), (0xE0, 0x9F, 0xBF),          # overlong
    (0xED, 0xA0, 0x80), (0xED, 0xBF, 0xBF),          # surrogates
    (0xF0, 0x80, 0x80, 0x80), (0xF0, 0x8F, 0xBF, 0xBF),  # overlong
    (0xF4, 0x90, 0x80, 0x80), (0xF7, 0xBF, 0xBF, 0xBF),  # past U+10FFFF
    (0xE2, 0x82, 0x41), (0xF0, 0x9F, 0x98, 0x41),    # a non-continuation
    (0xE2, 0x82, 0xAC, 0x80),                        # a stray continuation
)

#: Escapes that are malformed: a `%` with fewer than two digits after it, or
#: a digit that is not hexadecimal in either place.  The filler around them
#: is `x`, which is no hexadecimal digit, so none of them is completed.
MALFORMED: tuple[str, ...] = (
    "%", "%4", "%G1", "%1G", "%g0", "%0g", "%%41", "% 41", "%-1", "%+1",
)


def _texts() -> list[tuple[str, str]]:
    """Every input, with its family (the cell's id prefix)."""
    out: list[tuple[str, str]] = []
    for b in range(256):
        out.append(("byte", _esc(b)))
    for b in range(256):
        lower = f"%{b:02x}"
        if lower != _esc(b):
            out.append(("byte-lower", lower))
    for a in CLASS_EDGES:
        for b in CLASS_EDGES:
            out.append(("pair", _esc(a, b)))
    for seq in LONG_VALID + LONG_INVALID:
        out.append(("long", _esc(*seq)))
    for seq in LONG_VALID:
        for cut in range(1, len(seq)):
            out.append(("truncated", "x" + _esc(*seq[:cut])))
    for bad in MALFORMED:
        for shape in ("{}xx", "x{}x", "xx{}"):
            out.append(("malformed", shape.format(bad)))
        out.append(("malformed-first", bad + "x%FF"))
        out.append(("malformed-second", "%FFx" + bad))
    out.extend(("mixed", t) for t in (
        "", "hello", "a%20b", "Hello%2C%20World%21", "%41%42%43",
        "100%25", "%2B+plus", "a+b", "\u00e9%C3%A9\u20ac", "\u00e9%FF",
        "\u00e9%A9", "%C3\u00e9", "\U0001F600%F0%9F%98%80", "%E2%82%ACx",
        "%e2%82%ac", "%E2%82%acx", "x%C3%A9y%C3%A9z", "%C3", "x%C3", "%%",
    ))
    return out


TEXTS: tuple[tuple[str, str], ...] = tuple(_texts())

#: Calls per program: every call interns its text, and a module whose data
#: does not fit its first page does not instantiate.
CHUNK = 60


def _chunk(k: int) -> tuple[tuple[str, str], ...]:
    return TEXTS[k * CHUNK:(k + 1) * CHUNK]


_SHOWN = """\
private fn shown(@Result<String, String> -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @Result<String, String>.0 {
    Ok(@String) -> string_concat("Ok:", string_join(array_map(string_to_bytes(@String.0), fn(@Byte -> @String) effects(pure) { byte_to_string(@Byte.0) }), ",")),
    Err(@String) -> string_concat("Err:", @String.0)
  }
}
"""


def program(k: int) -> str:
    calls = ", ".join(f"shown(url_decode({json.dumps(t, ensure_ascii=False)}))"
                      for _family, t in _chunk(k))
    return (_SHOWN + "\npublic fn main(@Unit -> @Unit)\n"
            "  requires(true)\n  ensures(true)\n  effects(<IO>)\n"
            f"{{\n  IO.print(string_join([{calls}], \"\\n\"))\n}}\n")


@functools.cache
def _compiled(k: int) -> CompileResult:
    compiled = pipeline.compile(program(k), file=f"url_decode_{k}.vera")
    assert compiled.ok, [d.description for d in compiled.diagnostics][:3]
    return compiled.result


def _chunk_ids() -> list[object]:
    count = (len(TEXTS) + CHUNK - 1) // CHUNK
    return [pytest.param(k, id=f"chunk-{k}-{_chunk(k)[0][0]}")
            for k in range(count)]


@pytest.mark.parametrize("runtime", RUNTIMES)
@pytest.mark.parametrize("k", _chunk_ids())
def test_url_decode_matches_the_oracle(k: int, runtime: str,
                                       tmp_path: Path) -> None:
    out = _stdout(_compiled(k), runtime, tmp_path)
    got = out.split("\n")
    texts = _chunk(k)
    assert len(got) == len(texts), out[:200]
    wrong = [(t, g, expected(t)) for (_f, t), g in zip(texts, got, strict=True)
             if g != expected(t)]
    assert wrong == []


# ---------------------------------------------------------------------------
# The instrument's own shape
# ---------------------------------------------------------------------------

def test_the_matrix_spans_every_class() -> None:
    """Every byte as an escape, both answers among them, and every family
    present; the counts are the docstring's."""
    families = [f for f, _t in TEXTS]
    assert families.count("byte") == 256
    assert families.count("byte-lower") == 256 - 100  # bytes with a letter
    assert families.count("pair") == len(CLASS_EDGES) ** 2
    singles = [expected(t) for f, t in TEXTS if f == "byte"]
    assert sum(s.startswith("Ok:") for s in singles) == 128
    assert sum(s == f"Err:{URL_NOT_UTF8}" for s in singles) == 128
    for text in ("%C0%80", "%ED%A0%80", "%F4%90%80%80", "x%E2%82"):
        assert text in {t for _f, t in TEXTS}, text
        assert expected(text) == f"Err:{URL_NOT_UTF8}", text


def test_repro_the_oracle_is_independent_of_unquote() -> None:
    """The oracle refuses where `urllib.parse.unquote` would replace, and
    keeps a `+` as itself."""
    assert expected("%FF") == f"Err:{URL_NOT_UTF8}"
    assert expected("%FF%ZZ") == f"Err:{URL_BAD_ESCAPE}"
    assert expected("%ZZ%FF") == f"Err:{URL_BAD_ESCAPE}"
    assert expected("a+b") == "Ok:97,43,98"
    assert expected("%c3%A9") == "Ok:195,169"


# ---------------------------------------------------------------------------
# The cost gate: work at two sizes a hundred times apart
# ---------------------------------------------------------------------------

_COST_UNIT = "ab%20%C3%A9"  # 11 characters, five bytes decoded
_COST_SMALL = 1_000 // len(_COST_UNIT) + 1
_COST_FACTOR = 100


def _cost_program(units: int) -> str:
    return ("public fn main(@Unit -> @Unit)\n"
            "  requires(true)\n  ensures(true)\n  effects(<IO>)\n{\n"
            f"  match url_decode(string_repeat({json.dumps(_COST_UNIT)}, {units})) {{\n"
            "    Ok(@String) -> IO.print(nat_to_string(string_length(@String.0))),\n"
            "    Err(@String) -> IO.print(@String.0)\n  }\n}\n")


@functools.cache
def _work(units: int) -> dict[str, int]:
    with pytest.MonkeyPatch.context() as patch:
        patch.setenv("VERA_WORK_COUNTERS", "1")
        compiled = pipeline.compile(_cost_program(units), file="url_cost.vera")
    assert compiled.ok, compiled
    ran = pipeline.run(compiled, budget_s=120).execution
    assert ran.stdout == str(5 * units), ran.stdout[:200]
    return dict(ran.work)


def test_repro_url_decode_allocates_linearly() -> None:
    """Decoding a hundred times the text allocates and copies at most twice
    a hundred times the bytes: no step re-copies what came before it."""
    small = _work(_COST_SMALL)
    large = _work(_COST_SMALL * _COST_FACTOR)
    assert large["alloc_bytes"] / small["alloc_bytes"] <= 2 * _COST_FACTOR, (small, large)
    assert large["copied_bytes"] <= 2 * _COST_FACTOR * max(small["copied_bytes"], 1), (small, large)
