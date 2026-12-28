"""`Random`'s operations are the module's, over one host import of 64 random
bits (#1502, #1731).

Each host had its own rule for what an integer, a float or a boolean some
random bits make: Python's `random.randint`, a scaling of `Math.random()`
that refused bounds past 2^53, and hand-written WAT over `wasi:random`.  And
`Random.random_int(5, 2)` passed `vera verify` and stopped with each host's
own words.  A host's effect is now `Random.random_bits`, the other operations
are defined over it in `vera/library/random.vera`, and `random_int` carries
the `requires` its call owes.

Two instruments:

- **the verdicts**: a call of the operation at each place a program can write
  one, crossed with bounds a premise orders, bounds nothing orders, and
  bounds the verifier cannot state.  The statuses are spec §6.4.2's: proved,
  refused (E501), disclosed (E532).  Each cell joins its obligations with the
  checks the module holds (no E541, no W004) and runs on each side of the
  clause.
- **the values**: every width within one of a power of two, at both ends of
  `Int`, across zero and up from it, with words on each side of the first one
  the rule rejects.  Every host is fed the same words and must give what the
  oracle below gives, which is written from spec §12.4.5 and not from the
  library.

A host is given its words with no option of the product's: natively by
replacing `vera.runtime.random.random_word`, in Node by a preloaded module
that replaces `crypto.getRandomValues`, and under WASI by a component linker
whose `wasi:random/random` is the test's.
"""

from __future__ import annotations

import json
import struct
from collections.abc import Callable, Iterator
from dataclasses import dataclass
from pathlib import Path

import pytest

from tests import pipeline
from tests.node_helpers import needs_node, run_harness
from vera.builtin_domains import contract_owed
from vera.formatter import format_expr_canonical
from vera.prelude import library_operations

pytestmark = pytest.mark.matrix(decides=[
    "vera/library/random.vera",
    "vera/runtime/random.py",
    "vera/builtin_domains.py",
    "vera/obligations/table.py",
    "vera/prelude.py",
])

MIN, MAX = -(1 << 63), (1 << 63) - 1
CLAUSE = "@Int.1 <= @Int.0"


# =====================================================================
# The oracle: spec §12.4.5, over a word as the unsigned integer it is
# =====================================================================

#: The most words one draw reads.
DRAWS = 128


def draw_int(low: int, high: int, word: Callable[[], int]) -> int:
    width = high - low + 1
    for _ in range(DRAWS):
        w = word()
        if width >= 1 << 63:
            value = w - (1 << 64) if w >> 63 else w
            if low <= value <= high:
                return value
        else:
            w &= (1 << 63) - 1
            if w < first_rejected(width):
                return low + w % width
    return low


def first_rejected(width: int) -> int:
    """The least 63-bit value outside the last whole run of *width*."""
    return (1 << 63) - (1 << 63) % width


# =====================================================================
# The three hosts, each fed the same words
# =====================================================================

def _signed(word: int) -> int:
    return word - (1 << 64) if word >> 63 else word


def _native(source: str, words: list[int], tmp_path: Path,
            monkeypatch: pytest.MonkeyPatch) -> str:
    supply = iter(words)
    monkeypatch.setattr("vera.runtime.random.random_word",
                        lambda: _signed(next(supply)), raising=False)
    ran = pipeline.run(source, "main", file="random.vera")
    assert ran.trap is None, ran.trap
    assert not list(supply), "a word was left unread"
    return ran.stdout


_PRELOAD = """\
import { readFileSync } from 'node:fs';
const words = JSON.parse(readFileSync(new URL(import.meta.url + '.json'), 'utf-8'));
globalThis.crypto.getRandomValues = (out) => {
  if (!(out instanceof BigInt64Array) || out.length !== 1) throw new Error('not one word');
  if (words.length === 0) throw new Error('no word left');
  out[0] = BigInt(words.shift());
  return out;
};
process.on('exit', () => { if (words.length) process.stderr.write('WORDS LEFT'); });
"""


def _browser(source: str, words: list[int], tmp_path: Path,
             monkeypatch: pytest.MonkeyPatch) -> str:
    wasm = tmp_path / "random.wasm"
    wasm.write_bytes(pipeline.compile(source, file="random.vera").wasm_bytes)
    preload = tmp_path / "words.mjs"
    preload.write_text(_PRELOAD, encoding="utf-8")
    preload.with_name("words.mjs.json").write_text(
        json.dumps([str(_signed(w)) for w in words]), encoding="utf-8")
    proc = run_harness(wasm, "--fn", "main",
                       flags=("--import", preload.as_uri()))
    out = json.loads(proc.stdout)
    assert out["error"] is None, out
    assert "WORDS LEFT" not in proc.stderr
    return str(out["stdout"])


def _wasi(source: str, words: list[int], tmp_path: Path,
          monkeypatch: pytest.MonkeyPatch) -> str:
    from wasmtime import component

    from vera.runtime.wasi_host import execute_wasi_p2

    supply = iter(words)

    class Linker(component.Linker):  # type: ignore[misc]
        def add_wasip2(self) -> None:
            super().add_wasip2()
            self.allow_shadowing = True
            with self.root() as root:
                with root.add_instance("wasi:random/random@0.2.0") as random:
                    random.add_func(
                        "get-random-u64", lambda _store: next(supply))

    monkeypatch.setattr(component, "Linker", Linker)
    compiled = pipeline.compile(source, file="random.vera")
    result = execute_wasi_p2(compiled.result)
    assert not list(supply), "a word was left unread"
    return result.stdout


HOSTS = [
    pytest.param(_native, id="native"),
    pytest.param(_browser, id="browser", marks=needs_node),
    pytest.param(_wasi, id="wasi"),
]
Host = Callable[[str, list[int], Path, pytest.MonkeyPatch], str]


# =====================================================================
# The values
# =====================================================================

def _literal(n: int) -> str:
    return "-9223372036854775807 - 1" if n == MIN else str(n)


def _main(lines: list[str]) -> str:
    body = "\n".join(f'  IO.print({line});\n  IO.print(" ");' for line in lines)
    return ("public fn main(@Unit -> @Unit)\n  requires(true)\n  ensures(true)\n"
            f"  effects(<IO, Random>)\n{{\n{body}\n  ()\n}}\n")


#: Where a range of a given width stands.
PLACES: dict[str, Callable[[int], int]] = {
    "from the least": lambda width: MIN,
    "from zero": lambda width: 0,
    "across zero": lambda width: -(width // 2),
    "to the greatest": lambda width: MAX - width + 1,
}

WIDTHS = sorted({w for k in range(65) for w in (2**k - 1, 2**k, 2**k + 1)
                 if 1 <= w <= 1 << 64})


def _ranges(place: str) -> list[tuple[int, int]]:
    pairs = [(low, low + width - 1) for width in WIDTHS
             for low in [PLACES[place](width)]]
    return [(low, high) for low, high in pairs if MIN <= low and high <= MAX]


def _words(low: int, high: int, seed: int) -> Iterator[list[int]]:
    """The words of each draw of one range: the least and the greatest word,
    the last one accepted, and the first one rejected with one after it."""
    width = high - low + 1
    spare = (seed * 0x9E3779B97F4A7C15 + 0x1234567) & ((1 << 62) - 1)
    if width >= 1 << 63:
        inside = [low, high]
        outside = [n for n in (low - 1, high + 1) if MIN <= n <= MAX]
        yield from ([n & ((1 << 64) - 1)] for n in inside)
        yield from ([n & ((1 << 64) - 1), high & ((1 << 64) - 1)] for n in outside)
        return
    limit = first_rejected(width)
    top = (1 << 63) if seed % 2 else 0  # the bit the rule does not read
    yield [top]
    yield [limit - 1 | top]
    if limit < 1 << 63:
        # The spare word is inside the first run past zero, so it is accepted.
        yield [limit | top, spare % limit]
        yield [(1 << 63) - 1 | top, limit | top, spare % limit | top]


@pytest.mark.parametrize("place", list(PLACES))
@pytest.mark.parametrize("host", HOSTS)
def test_random_int_is_the_same_on_every_host(
    host: Host, place: str, tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    lines: list[str] = []
    words: list[int] = []
    want: list[int] = []
    for i, (low, high) in enumerate(_ranges(place)):
        for draw in _words(low, high, i):
            lines.append(f"int_to_string(Random.random_int({_literal(low)}, {_literal(high)}))")
            supply = iter(draw)
            want.append(draw_int(low, high, lambda: next(supply)))
            assert not list(supply), "the oracle left a word unread"
            words += draw
    assert len(want) > 300
    printed = host(_main(lines), words, tmp_path, monkeypatch).split()
    assert [int(n) for n in printed] == want


#: Words whose low bits, high bits and sign each differ alone.
_BIT_WORDS = [0, 1, 2, (1 << 53) - 1, 1 << 53, (1 << 53) + 1, 1 << 52, 1 << 62,
              1 << 63, (1 << 63) + 1, (1 << 64) - 1, (1 << 64) - 2,
              0x0123456789ABCDEF, 0xFEDCBA9876543210]


@pytest.mark.parametrize("host", HOSTS)
def test_random_bits_float_and_bool_are_the_same_on_every_host(
    host: Host, tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    # A float is printed as its bits' integer: times 2^53 it is one exactly.
    lines, want = [], []
    for w in _BIT_WORDS:
        lines += ["int_to_string(Random.random_bits(()))",
                  "int_to_string(float_to_int(Random.random_float(()) * 9007199254740992.0))",
                  "bool_to_string(Random.random_bool(()))"]
        want += [str(_signed(w)), str(w % (1 << 53)), "true" if w % 2 else "false"]
    words = [w for w in _BIT_WORDS for _ in range(3)]
    assert host(_main(lines), words, tmp_path, monkeypatch).split() == want


@pytest.mark.parametrize("host", HOSTS)
def test_a_draw_reads_at_most_128_words(
    host: Host, tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A source that never gives a word the rule accepts ends at the low
    bound: 128 words, then `low` (spec §12.4.5.2)."""
    width = (1 << 62) + 1
    wide = f"int_to_string(Random.random_int({_literal(MIN)}, -1))"
    narrow = f"int_to_string(Random.random_int(7, {7 + width - 1}))"
    words = [0] * DRAWS + [(1 << 63) - 1] * DRAWS
    assert host(_main([wide, narrow]), words, tmp_path, monkeypatch).split() == [
        str(MIN), "7"]


@pytest.mark.parametrize("host", HOSTS)
def test_repro_the_128th_word_can_be_accepted(
    host: Host, tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The last word a draw reads is tested as the rest are (spec
    §12.4.5.2): after 127 rejected words, one the rule accepts is the value
    it makes, not the low bound a draw that rejects all 128 ends at."""
    lines, words, want = [], [], []
    for low, high, rejected, accepted in (
            (MIN, -1, 0, (1 << 64) - 12345),  # the word itself, read as an Int
            (7, 7 + (1 << 62), (1 << 63) - 1, 54321)):  # `low` and the word
        draw = [rejected] * (DRAWS - 1) + [accepted]
        supply = iter(draw)
        want.append(draw_int(low, high, lambda: next(supply)))
        assert not list(supply), "the oracle left a word unread"
        lines.append(f"int_to_string(Random.random_int({_literal(low)}, {_literal(high)}))")
        words += draw
    assert want == [-12345, 7 + 54321]
    assert host(_main(lines), words, tmp_path, monkeypatch).split() == [
        str(n) for n in want]


def test_every_accepted_word_is_in_a_whole_run() -> None:
    """The oracle's own premise, and the reason there is no modulo bias: the
    accepted words are a whole number of runs of the width, more than half of
    all 63-bit words."""
    for width in WIDTHS:
        if width < 1 << 63:
            assert first_rejected(width) % width == 0
            assert first_rejected(width) > 1 << 62


def test_the_native_word_is_the_operating_systems(monkeypatch: pytest.MonkeyPatch) -> None:
    from vera.runtime.random import random_word

    monkeypatch.setattr("os.urandom", lambda n: bytes(range(0xF8, 0xF8 + n)))
    assert random_word() == struct.unpack("<q", bytes(range(0xF8, 0x100)))[0]


# =====================================================================
# The verdicts
# =====================================================================

@dataclass(frozen=True)
class Position:
    """A program that draws at one place.  ``CALL`` is the draw over ``LOW``
    and 5, ``PRE`` the premise; its entry is `f(@Int -> @Int)`."""

    source: str
    #: Whether the walk reads the enclosing slots there (a closure's body and
    #: a handler's clause are entered without them, so a call there is E532).
    reads: bool = True


def _fn(body: str, *, sig: str = "f(@Int -> @Int)", pre: str = "PRE",
        visibility: str = "public", tail: str = "", effects: str = "<Random>") -> str:
    return (f"{visibility} fn {sig}\n  requires({pre})\n  ensures(true)\n"
            f"  effects({effects})\n{{\n  {body}\n}}\n{tail}")


def _handled(get: str, body: str) -> str:
    return ("handle[State<Bool>](@Bool = true) { get(@Unit) -> { " + get
            + " }, put(@Bool) -> { resume(()) } } in { " + body + " }")


POSITIONS: dict[str, Position] = {
    "body": Position(_fn("CALL")),
    "statement": Position(_fn("CALL;\n  1")),
    "let": Position(_fn("let @Int = CALL;\n  @Int.0")),
    "if condition": Position(_fn("if CALL > 3 then { 1 } else { 0 }")),
    "operand": Position(_fn("CALL % 7")),
    "match scrutinee": Position(_fn(
        "match Some(CALL) { Some(@Int) -> @Int.0, None -> 0 }")),
    "argument": Position(_fn("string_length(int_to_string(CALL))")),
    "operation's argument": Position(_fn(
        "IO.print(int_to_string(CALL));\n  1", effects="<IO, Random>")),
    "array element": Position(_fn("array_length([CALL])")),
    "interpolation": Position(_fn('string_length("\\(CALL)")')),
    "handled body": Position(_fn(_handled("resume(@Bool.0)", "CALL"))),
    "handler clause": Position(_fn(_handled(
        "resume(CALL > 3)", "if get(()) then { 1 } else { 0 }")), reads=False),
    "closure body": Position(_fn(
        "apply_fn(fn(@Int -> @Int) effects(<Random>) { CALL }, @Int.0)"), reads=False),
    "where helper": Position(_fn("helper(@Int.0)", tail=(
        "where {\n  fn helper(@Int -> @Int)\n    requires(PRE)\n    ensures(true)\n"
        "    effects(<Random>)\n  {\n    CALL\n  }\n}\n"))),
    "generic function": Position(
        _fn("CALL", sig="held(@T, @Int -> @Int)", visibility="private forall<T>")
        + _fn("held(true, @Int.0)")),
}

#: What a premise says of the drawn low bound, and the status its call has
#: where the walk reads the slot.
PREMISES = {
    "ordered": ("@Int.0 <= 5", ("verified", "")),
    "unordered": ("true", ("violated", "E501")),
}


def _program(position: str, premise: str) -> str:
    return (POSITIONS[position].source
            .replace("CALL", "Random.random_int(@Int.0, 5)")
            .replace("PRE", PREMISES[premise][0]))


def _records(verified: pipeline.Verified) -> set[tuple[str, str]]:
    return {(o.status, o.error_code or "") for o in verified.obligations
            if o.kind == "call_pre" and o.expr_text == CLAUSE}


@pytest.mark.parametrize("premise", list(PREMISES))
@pytest.mark.parametrize("position", list(POSITIONS))
def test_a_draw_owes_its_clause(position: str, premise: str) -> None:
    source = _program(position, premise)
    verified = pipeline.verify(source, file="random.vera", reconcile=True)
    assert verified.checked.ok, verified.checked.errors
    want = PREMISES[premise][1] if POSITIONS[position].reads else ("tier3", "E532")
    assert _records(verified) == {want}, source
    codes = [d.error_code for d in verified.diagnostics]
    assert not {"E541", "W004"} & set(codes), codes
    assert {c for c in codes if c in ("E501", "E532")} == {want[1]} - {""}, codes

    compiled = pipeline.compile(source, file="random.vera")
    inside = pipeline.run(compiled, "f", [5])
    assert inside.trap is None, inside.trap
    outside = pipeline.run(compiled, "f", [6])
    assert outside.trap is not None and outside.trap.kind == "contract_violation"
    if premise == "unordered":
        assert str(outside.trap).startswith(MESSAGE)


#: The contract's own message, on every host.
MESSAGE = ("Precondition violation in random_int(@Int, @Int -> @Int)\n"
           f"  requires({CLAUSE}) failed")


def test_the_clause_is_the_definitions_own() -> None:
    """One operation the library defines writes a clause, and a qualified
    call of it is asked for that clause."""
    owed = {}
    for effect, op in library_operations():
        from vera import ast
        contract = contract_owed(ast.QualifiedCall(effect, op, ()))
        if contract is not None:
            owed[f"{effect}.{op}"] = format_expr_canonical(contract.requires.expr)
    assert owed == {"Random.random_int": CLAUSE}


_LITERAL = """\
public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO, Random>)
{
  IO.print(int_to_string(Random.random_int(5, 2)))
}
"""


def test_repro_a_literal_pair_the_wrong_way_round_is_refused() -> None:
    verified = pipeline.verify(_LITERAL, file="random.vera", reconcile=True)
    assert [d.error_code for d in verified.errors] == ["E501"]
    assert "Call to 'Random.random_int' in function 'main'" in verified.errors[0].description
    assert "At this call site: 5 <= 2" in verified.errors[0].description


def test_repro_a_literal_pair_in_order_is_proved() -> None:
    source = _LITERAL.replace("5, 2", "2, 5")
    verified = pipeline.verify(source, file="random.vera", reconcile=True)
    assert not verified.diagnostics
    assert _records(verified) == {("verified", "")}


#: The upper bound is what an operation gave, which the verifier cannot state.
_UNKNOWN = """\
public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO, Random>)
{
  let @Int = Random.random_int(1, 3);
  IO.print(int_to_string(Random.random_int(4, @Int.0)))
}
"""


def test_repro_a_pair_the_verifier_cannot_state_is_tier_3() -> None:
    verified = pipeline.verify(_UNKNOWN, file="random.vera", reconcile=True)
    assert verified.ok, verified.errors
    assert _records(verified) == {("verified", ""), ("tier3", "E532")}
    assert [d.error_code for d in verified.diagnostics] == ["E532"]


def test_repro_a_guard_proves_what_an_operation_gave() -> None:
    source = _UNKNOWN.replace(
        "IO.print(int_to_string(Random.random_int(4, @Int.0)))",
        "if 2 <= @Int.0 then {\n"
        "    IO.print(int_to_string(Random.random_int(2, @Int.0)))\n"
        "  } else {\n    ()\n  }")
    verified = pipeline.verify(source, file="random.vera", reconcile=True)
    assert not verified.diagnostics
    assert _records(verified) == {("verified", "")}


@pytest.mark.parametrize("source", [_LITERAL, _UNKNOWN], ids=["literal", "unknown"])
@pytest.mark.parametrize("host", [
    "native", pytest.param("browser", marks=needs_node), "wasi"])
def test_repro_the_run_stops_on_the_clause(host: str, source: str, tmp_path: Path) -> None:
    if host == "browser":
        wasm = tmp_path / "random.wasm"
        wasm.write_bytes(pipeline.compile(source, file="random.vera").wasm_bytes)
        out = json.loads(run_harness(wasm, "--fn", "main").stdout)
        assert out["trapKind"] == "contract_violation", out
        assert out["error"].startswith(MESSAGE), out
        return
    path = tmp_path / "random.vera"
    path.write_text(source, encoding="utf-8")
    target = ["--target", "wasi-p2"] if host == "wasi" else []
    envelope = json.loads(pipeline.cli("run", *target, "--json", path).stdout)
    found = envelope["diagnostics"][0]
    assert found["trap_kind"] == "contract_violation", found
    assert found["description"].startswith(MESSAGE), found
