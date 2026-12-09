"""The tail-call tripwire counts a `try_table` as a block (#1936).

THE MECHANISM.  The tripwire behind the tail-call rule (`checks_after` in
`vera/codegen/functions.py`, #1849) walks a function's emitted instructions
forward from each `return_call` and follows block structure by the first
word of each line, against a hand-kept list of the words that open a block.
The list named `block`, `loop`, `if` and the retired `try`; code generation
emits an `Exn` handler as a `try_table`, which it did not name.  So a skip
over a sibling arm holding a handler stopped one `end` early, inside that
arm, and read the rest of it as what would run had the call returned: a
valid program was refused with E699.  The other direction missed a check:
a skip that stopped early met the handler arm's own `return_call` and
answered that nothing followed, where a check stood after the whole `if`.

THE CLASS.  Every instruction that opens a block in an emitted function
body is an opener to the walk.  `try_table` is the one member today.

THE INSTRUMENT.  A differential between the walk's opener list, read from
the walk's own module, and the code generation emits: in every function
body of the module compiled from every example and conformance program and
from a range of the program generator's seeds, each `end` closes a line
whose first word is in the list (matched innermost first, none left over
and none left open), and each line that starts a block's next arm stands
directly in an `if`.  With `try_table` taken out of the list again, it
reports exactly the corpus programs that emit one
(:func:`test_the_instrument_reports_the_programs_a_missing_opener_breaks`).
Beside it, run on every pull request: the issue's program, and the walk's
own cells in both directions, each beside its `block` control.
"""

from __future__ import annotations

import functools
from pathlib import Path

import pytest

from tests import pipeline
from vera.codegen import functions
from vera.trap_registry import check_marker
from tests.corpus_helpers import parseable

pytestmark = pytest.mark.matrix(decides=["vera/codegen/functions.py"])

FILE = "try_table_block.vera"
ROOT = Path(__file__).resolve().parent.parent

#: The issue's program: the call in the `then` arm, the handler and a
#: checked subtraction in the `else` arm.
_ISSUE = """\
private fn pick(@Bool, @Int, @Int -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  if @Bool.0 then {
    @Int.1
  } else {
    @Int.0
  }
}

public fn f(@Int -> @Int)
  requires(@Int.0 >= 10 && @Int.0 <= 30)
  ensures(true)
  effects(pure)
{
  if @Int.0 > 15 then {
    pick(true, 5, 10)
  } else {
    let @Bool = handle[Exn<Nat>] {
      throw(@Nat) -> { true }
    } in {
      false
    };
    18 - 1
  }
}
"""


# =====================================================================
# The reported instance
# =====================================================================


def test_repro_a_tail_call_beside_a_handler_arm_compiles_and_runs() -> None:
    """The issue's program compiles with no E699, `f(20)` is 5 (the call's
    arm) and `f(12)` is 17 (the handler's arm, its subtraction checked)."""
    compiled = pipeline.compile(_ISSUE, file=FILE)
    assert compiled.ok, [d.format() for d in compiled.diagnostics]
    assert "return_call $:pick" in compiled.wat
    assert pipeline.run(compiled, "f", [20]).value == 5
    assert pipeline.run(compiled, "f", [12]).value == 17


# =====================================================================
# The walk's own cells, each beside its `block` control
# =====================================================================

_HANDLER = "try_table (result i32) (catch $exn_Nat $c)"
_BLOCK = "block (result i32)"


def _m() -> str:
    return "nop" + check_marker(1)


def _check_in_the_other_arm(opener: str) -> list[str]:
    """A check in the arm after the call's, behind a handler: not on the
    call's path."""
    return ["return_call $:g", "else", opener, "i32.const 0", "end", "drop",
            _m(), "end", "  )"]


def _check_after_the_if(opener: str) -> list[str]:
    """The handler's arm ends in a call of its own; the check stands after
    the whole `if`, on the first call's path."""
    return ["return_call $:g", "else", opener, "i32.const 0", "end", "drop",
            "return_call $:h", "end", _m(), "  )"]


def test_repro_the_walk_skips_a_handler_in_the_other_arm() -> None:
    """The walk skips the other arm whole, its `try_table` as its `block`:
    the check behind the handler is not on the call's path."""
    assert functions.checks_after(_check_in_the_other_arm(_BLOCK), 0) is False
    assert functions.checks_after(_check_in_the_other_arm(_HANDLER), 0) is False


def test_repro_the_walk_finds_a_check_after_an_if_whose_other_arm_holds_a_handler() -> None:
    """The direction the walk used to miss: skipping an arm that holds a
    handler and ends in a `return_call`, it reaches the check after the
    `if`, with a `try_table` as with a `block`."""
    assert functions.checks_after(_check_after_the_if(_BLOCK), 0) is True
    assert functions.checks_after(_check_after_the_if(_HANDLER), 0) is True
    # The tripwire names the first call, the one whose path holds it.
    assert functions.dead_check_tail_call(
        _check_after_the_if(_HANDLER)) == "return_call $:g"


# =====================================================================
# The instrument: the walk's openers against what code generation emits
# =====================================================================


def _bodies(wat: str) -> list[tuple[str, list[str]]]:
    """Each function of *wat*, by its name, with its body's lines (the
    header line and the closing parenthesis left out)."""
    out: list[tuple[str, list[str]]] = []
    for chunk in wat.split("\n  (func ")[1:]:
        header, *rest = chunk.splitlines()
        body: list[str] = []
        for line in rest:
            if line == "  )":
                break
            body.append(line)
        out.append((header.split(None, 1)[0], body))
    return out


def _misread(body: list[str]) -> str | None:
    """Where the walk's model of block structure parts from *body*: an
    `end` with no line the walk counts as an opener left to close, a line
    starting a block's next arm whose innermost open block is not an `if`,
    or an opener with no `end`.  ``None`` when the two agree."""
    stack: list[str] = []
    for line in body:
        word = functions._word(line)
        if word in functions._OPENERS:
            stack.append(word)
        elif word == "end":
            if not stack:
                return f"an `end` that closes no opener: {line.strip()!r}"
            stack.pop()
        elif word in functions._NEXT_ARM:
            if not stack or stack[-1] != "if":
                return (f"{line.strip()!r} not directly in an `if` "
                        f"(innermost open: {stack[-1] if stack else None})")
    if stack:
        return f"{len(stack)} opener(s) never closed: {stack}"
    return None


def _misreads(wat: str) -> list[tuple[str, str]]:
    return [(name, why) for name, body in _bodies(wat)
            if (why := _misread(body)) is not None]


def _corpus() -> list[Path]:
    return parseable(sorted((ROOT / "examples").glob("*.vera"))
                     + sorted((ROOT / "tests" / "conformance").glob("*.vera")))


@functools.cache
def _corpus_wat() -> tuple[tuple[str, str], ...]:
    """The module each corpus program compiles to, by its file name."""
    out = []
    for path in _corpus():
        compiled = pipeline.compile(path, file=str(path))
        if compiled.ok:
            out.append((path.name, compiled.wat))
    return tuple(out)


def _emits_a_try_table(wat: str) -> bool:
    return any(functions._word(ln) == "try_table" for ln in wat.splitlines())


def test_the_walk_reads_the_corpus_block_structure() -> None:
    """Every function of every example and conformance program: each `end`
    closes a line the walk counts as an opener, and each next-arm line
    stands in an `if`.  The corpus holds handlers, so the sweep covers a
    `try_table`."""
    corpus = _corpus_wat()
    assert len(corpus) > 200, "the corpus stopped compiling"
    found = [(name, fn, why) for name, wat in corpus
             for fn, why in _misreads(wat)]
    assert found == []
    assert sum(_emits_a_try_table(wat) for _, wat in corpus) >= 5


def _unclosed_last_lines(wat: str) -> list[tuple[str, str]]:
    """Each function of *wat* whose closing parenthesis shares a line with
    its last instruction, by name, with that line: the parenthesis is the
    first line at which the function's own parentheses balance."""
    out: list[tuple[str, str]] = []
    for chunk in wat.split("\n  (func ")[1:]:
        lines = chunk.splitlines()
        depth = 1  # the `(func ` the split took
        for line in lines:
            code = line.split(";;", 1)[0]
            depth += code.count("(") - code.count(")")
            if depth <= 0:
                if line != "  )":
                    out.append((lines[0].split(None, 1)[0], line.strip()))
                break
    return out


#: A `Float64` map key, so the module carries every trie helper a `Float64`
#: key's operations need, `$hamt$canon` (whose body ends in an `if`'s `end`)
#: among them.
_FLOAT_KEY = """\
public fn f(@Float64 -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Map<Float64, Int> = map_insert(map_new(), @Float64.0, 1);
  map_size(map_remove(@Map<Float64, Int>.0, 0.0))
}
"""


def test_repro_a_trie_helper_ending_in_an_end_reads_as_the_walk_reads() -> None:
    """The trie's helpers wrote a function's closing parenthesis on its last
    instruction's line, so `$hamt$canon` ended in `end)`, a first word the
    walk does not read as `end`: its `if` was never closed (#1898's
    conformance program was the first corpus program to emit it).  Every
    function closes on a line of its own, the one form the walk reads."""
    wat = pipeline.compile(_FLOAT_KEY, file=FILE).wat
    assert "(func $hamt$canon" in wat
    assert _unclosed_last_lines(wat) == []
    assert _misreads(wat) == []


def test_every_function_closes_on_a_line_of_its_own() -> None:
    """Every function of every corpus module, and of the program that
    carries every `Map` and `Set` instance, writes its closing parenthesis
    on a line of its own, so no last instruction's first word carries it."""
    from tests.test_persistent_map_set_1676 import _every_operation_program

    every = pipeline.compile(_every_operation_program(), file=FILE).wat
    found = [(name, fn, last) for name, wat in (*_corpus_wat(), ("every", every))
             for fn, last in _unclosed_last_lines(wat)]
    assert found == []


def test_the_instrument_reports_the_programs_a_missing_opener_breaks(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The instrument can fail: with `try_table` taken out of the walk's
    list again, it reports exactly the corpus programs that emit one."""
    assert "try_table" in functions._OPENERS
    monkeypatch.setattr(functions, "_OPENERS", tuple(
        w for w in functions._OPENERS if w != "try_table"))
    corpus = _corpus_wat()
    reported = {name for name, wat in corpus if _misreads(wat)}
    emitting = {name for name, wat in corpus if _emits_a_try_table(wat)}
    assert emitting
    assert reported == emitting


def test_the_module_reads_as_the_walk_reads_each_function(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The instrument reads the module, whose check markers are stripped;
    the walk reads each function as it is assembled, markers in place.  A
    marker is a trailing comment, so the two hold the same first words."""
    seen: list[list[str]] = []
    original = functions.dead_check_tail_call

    def spy(lines: list[str]) -> str | None:
        seen.append(list(lines))
        return original(lines)

    monkeypatch.setattr(functions, "dead_check_tail_call", spy)
    wat = pipeline.compile(_ISSUE, file=FILE).wat
    module = dict(_bodies(wat))
    assert seen
    for lines in seen:
        name = lines[0].split("(func ", 1)[1].split(None, 1)[0]
        assembled = [functions._word(ln) for ln in lines[1:-1]]
        assert assembled == [functions._word(ln) for ln in module[name]], name


_SEED_CHUNK = 50


@pytest.mark.parametrize(
    "first", range(0, 500, _SEED_CHUNK), ids=lambda s: f"seeds{s}")
def test_the_walk_reads_the_generator_programs_block_structure(
    first: int, tmp_path: Path,
) -> None:
    """The same over the program generator's seeds 0 to 499, fifty to a
    cell; a program with a module has it written beside it."""
    from tests import program_generator as gen
    found, compiled_any = [], False
    for seed in range(first, first + _SEED_CHUNK):
        prog = gen.generate(seed)
        if prog.module is not None:
            (tmp_path / gen.MODULE_FILE).write_text(
                gen.render_module(prog), encoding="utf-8")
        entry = tmp_path / f"gen{seed}.vera"
        entry.write_text(prog.render(), encoding="utf-8")
        compiled = pipeline.compile(entry, file=str(entry))
        assert not [d for d in compiled.errors if d.error_code == "E699"], seed
        if compiled.ok:
            compiled_any = True
            found.extend((seed, fn, why) for fn, why in _misreads(compiled.wat))
    assert compiled_any
    assert found == []
