"""#2046: the check that stands between a reused local and a wrong value.

`vera/wasm/local_reuse.py` renumbers each finished function's locals, and a
second computation refuses the numbering unless every read finds the value
it found before.  These tests break the pass, the reader and the emitters'
side of the bargain in the ways each could go wrong, and show the refusal:
one [E699] and no module.

- Seeded faults: a lifetime that ignores a loop, one that starts at the
  nearest write, a value put in a local of another type, a root's push not
  counted as a use, a reader that skips an instruction, and one that reads
  a branch as going to another block.
- The refusal: the same error, whichever text code generation finishes.
- The census: every instruction the emitters' source spells is one the
  reader's table names.
- The oracle: over generated functions, the check's verdict on a numbering
  against running the code, path by path, with both numberings.

`tests/test_locals_do_not_grow_2046.py` holds what the pass is for.
"""

from __future__ import annotations

import ast as pyast
import random
import re
import sys
from collections.abc import Callable, Iterator, Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path

import pytest
import wasmtime

from tests import pipeline
from tests.guard_emitter_scan import codegen_sources, emitter_source
from vera.skip import CodegenInvariantError
from vera.wasm import context, local_reuse
from vera.wasm.local_reuse import Form, Step

ROOT = Path(__file__).resolve().parent.parent

#: A loop that reads a value written before it, an `if` whose arms both
#: write what follows reads, two locals of every width, and roots.
_PROGRAM = """\
private data P { MkP(Int, String) }

public fn f(@Int, @Array<String> -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Int = @Int.0 * 3;
  let @Float64 = int_to_float(@Int.0) + 0.5;
  let @String = if @Int.0 > 9 then {
    string_concat(int_to_string(@Int.0), "a")
  } else {
    float_to_string(@Float64.0)
  };
  let @Array<Int> = array_map(@Array<String>.0,
    fn(@String -> @Int) effects(pure) { string_length(@String.0) * 2 });
  let @P = MkP(array_length(@Array<Int>.0), @String.0);
  string_concat(show(@P.0), string_join(@Array<String>.0, @String.0))
}
"""


def _refused(source: str = _PROGRAM) -> str:
    """The one error *source* compiles to, an [E699], and no module."""
    compiled = pipeline.compile(source)
    assert [d.error_code for d in compiled.errors] == ["E699"], [
        d.format() for d in compiled.errors]
    assert not compiled.ok
    assert "f" not in compiled.exports
    return compiled.errors[0].description


def test_the_program_the_faults_break_compiles_and_runs() -> None:
    compiled = pipeline.compile(_PROGRAM)
    assert compiled.ok, [d.format() for d in compiled.errors]


# =====================================================================
# Seeded faults in the pass and the reader
# =====================================================================

_Lifetimes = dict[int, tuple[int, int]]


def _occurrences(steps: Sequence[Step]) -> dict[int, list[int]]:
    found: dict[int, list[int]] = {}
    for at, step in enumerate(steps):
        if step.form is Form.LOCAL:
            found.setdefault(step.local, []).append(at)
    return found


def _ordered(lives: _Lifetimes) -> _Lifetimes:
    return dict(sorted(lives.items(), key=lambda item: item[1]))


def test_a_lifetime_that_ends_inside_its_loop_is_refused(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """A value read on every turn is live to the loop's end."""
    monkeypatch.setattr(local_reuse, "lifetimes", lambda steps: {
        v: (at[0], at[-1]) for v, at in _occurrences(steps).items()})
    assert "a read of local" in _refused()


def test_a_lifetime_that_starts_at_the_nearest_write_is_refused(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """Where two arms write a value, it is live from the first arm's write:
    counted from the second's, the first arm's is overwritten on its way."""
    real = local_reuse.lifetimes

    def nearest(steps: Sequence[Step]) -> _Lifetimes:
        lives = real(steps)
        for v, at in _occurrences(steps).items():
            writes = [i for i in at if steps[i].word != "local.get"
                      and i < at[-1]]
            if writes and steps[at[-1]].word == "local.get":
                lives[v] = (writes[-1], lives[v][1])
        return _ordered(lives)

    monkeypatch.setattr(local_reuse, "lifetimes", nearest)
    source = _PROGRAM.replace(
        "    float_to_string(@Float64.0)\n",
        "    string_concat(int_to_string(@Int.0 + 1), string_concat("
        "\"b\", int_to_string(@Int.0 * 5)))\n")
    assert "a read of local" in _refused(source)


def test_a_value_in_a_local_of_another_type_is_refused(
        monkeypatch: pytest.MonkeyPatch) -> None:
    real = local_reuse.plan
    monkeypatch.setattr(
        local_reuse, "plan", lambda steps, n_params, types: real(
            steps, n_params, dict.fromkeys(types, "i32")))
    assert "of another type" in _refused()


def test_a_value_still_to_be_rooted_is_not_overwritten(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """The reads of a shadow-stack push are uses: with them left out, the
    local is given away before its value is pushed."""
    real = local_reuse.lifetimes

    def unrooted(steps: Sequence[Step]) -> _Lifetimes:
        pushed = {
            at for i, step in enumerate(steps)
            if step.names == ("$gc_push_slow",) for at in (i - 1, i - 3)}
        assert pushed and all(
            steps[at].word == "local.get" for at in pushed)
        lives = real(steps)
        for v, at in _occurrences(steps).items():
            kept = [i for i in at if i not in pushed]
            if kept and len(kept) < len(at):
                lives[v] = (kept[0], kept[-1])
        return _ordered(lives)

    monkeypatch.setattr(local_reuse, "lifetimes", unrooted)
    # Nothing reads the first string but its push, after the second is read.
    source = """\
private data Q { MkQ(String, String) }

public fn f(@Q -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  let MkQ<@String, @String> = @Q.0;
  int_to_string(string_length(@String.0))
}
"""
    assert "a read of local" in _refused(source)


def test_a_reader_that_skips_a_write_is_refused(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """The pass and the check share the reader, so neither can see it: the
    plain search of the text does."""
    real = local_reuse._read_line
    monkeypatch.setattr(local_reuse, "_read_line", lambda line: tuple(
        s for s in real(line) if s.word != "local.tee"))
    assert "a plain search of the function disagree" in _refused()


def test_a_reader_that_skips_a_branch_is_refused(
        monkeypatch: pytest.MonkeyPatch) -> None:
    real = local_reuse._read_line
    monkeypatch.setattr(local_reuse, "_read_line", lambda line: tuple(
        s for s in real(line) if s.word != "br_if"))
    assert "a plain search of the function disagree" in _refused()


def test_an_instruction_the_reader_does_not_know_is_refused(
        monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.delitem(local_reuse.INSTRUCTIONS, "i32.load")
    local_reuse._read_line.cache_clear()
    try:
        assert "unknown instruction 'i32.load'" in _refused()
    finally:
        local_reuse._read_line.cache_clear()


#: Targets read wrong, by the instruction whose operand is misread: each
#: label as another block that is open there, so the structure still holds.
_ELSEWHERE = {"$a": "$b", "$b": "$a", "0": "1", "1": "0"}
_TARGETS = """\
block $a
block $b
block
local.get 0
br_if $a
local.get 0
br_if 1
try_table (catch $e $a) (catch_all $b)
call $g
end
local.get 0
br_table $b $a 0
end
br $a
end
end
local.get 0
drop"""


def _misread(step: Step, word: str) -> Step:
    if word == "catch" and step.catches:
        return step._replace(catches=tuple(
            (tag, _ELSEWHERE[label]) for tag, label in step.catches))
    if word == "one target" and step.word == "br_table":
        return step._replace(names=step.names[:1])
    if step.word == word:
        return step._replace(names=tuple(_ELSEWHERE[n] for n in step.names))
    return step


@pytest.mark.parametrize(
    "word", ["br", "br_if", "br_table", "one target", "catch", "block"])
def test_a_reader_that_misreads_a_target_is_refused(
        word: str, monkeypatch: pytest.MonkeyPatch) -> None:
    """The pass and the check believe the reader about where a branch goes,
    so a target misread as another open block is one the check alone
    accepts: the plain search compares every label."""
    body = _TARGETS.split("\n")
    assert local_reuse.finish_function(1, [], body)
    real = local_reuse._read_line

    def misread(line: str) -> tuple[Step, ...]:
        if word == "block":
            # A block's own label, and so where every branch by it goes.
            return tuple(
                s._replace(names=tuple(_ELSEWHERE[n] for n in s.names))
                if s.word == "block" else s for s in real(line))
        return tuple(_misread(s, word) for s in real(line))

    monkeypatch.setattr(local_reuse, "_read_line", misread)
    with pytest.raises(local_reuse.LocalReuseRefusal,
                       match="a plain search of the function disagree"):
        local_reuse.finish_function(1, [], body)
    monkeypatch.setattr(local_reuse, "_hold", lambda *args: None)
    assert local_reuse.finish_function(1, [], body)


@dataclass(frozen=True)
class _Text:
    """One of the texts code generation finishes."""

    #: What only this text of the program holds.
    word: str
    #: The function of the compiler that finishes it, and the name it has
    #: there where that function finishes two.
    caller: str
    name: str
    source: str


_SPLIT = """\
public fn f(@Int -> @Int)
  requires(@Int.0 >= 0)
  ensures(@Int.result != 77)
  decreases(@Int.0)
  effects(pure)
{ if @Int.0 == 0 then { 4242 } else { f(@Int.0 - 1) } }
"""


def _derived(op: str, ret: str) -> str:
    return f"""\
private data L {{ Nil, Cons(Int, L) }}

public fn f(@Int, @L -> @{ret})
  requires(true) ensures(true) effects(pure)
{{ {op}(@L.0) }}
"""


#: A function in each text, with a word no other text of its program holds.
_TEXTS: dict[str, _Text] = {
    "a declaration": _Text("i64.const 4242", "_compile_fn", "whole", """\
public fn f(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ @Int.0 + 4242 }
"""),
    "a split function's entry": _Text(
        "local.get 0\ncall $:f@body", "_compile_fn", "entry", _SPLIT),
    "a split function's body": _Text(
        "i64.const 4242", "_compile_fn", "whole", _SPLIT),
    "a closure": _Text("i64.const 4242", "_compile_lifted_closure", "", """\
public fn f(@Int -> @Int)
  requires(true) ensures(true) effects(pure)
{ apply_fn(fn(@Int -> @Int) effects(pure) { @Int.0 + 4242 }, @Int.0) }
"""),
    # `f` renders the first level itself, in the helper's own words, but its
    # value is parameter 1, and nothing in it reads parameter 0.
    "a derived `show`": _Text(
        "\nlocal.get 0\n", "_generate_show_hash_helper_body", "",
        _derived("show", "String")),
    "a derived `hash`": _Text(
        "\nlocal.get 0\n", "_generate_show_hash_helper_body", "",
        _derived("hash", "Int")),
}


def _refuse_the_text(word: str, monkeypatch: pytest.MonkeyPatch) -> list[str]:
    """Refuse each text that holds *word*; returns those met from here on."""
    real = context.finish_function
    met: list[str] = []

    def refuse(n_params: int, allocated: Sequence[tuple[str, str]],
               body: Sequence[str]) -> list[str]:
        text = "\n".join(
            ["", *(ln.strip() for ln in "\n".join(body).split("\n")), ""])
        if word in text:
            met.append(text)
            raise local_reuse.LocalReuseRefusal("refused by the test")
        return real(n_params, allocated, body)

    monkeypatch.setattr(context, "finish_function", refuse)
    return met


@pytest.mark.parametrize("text", _TEXTS)
def test_a_refusal_in_every_text_is_one_error_and_no_module(
        text: str, monkeypatch: pytest.MonkeyPatch) -> None:
    """Whichever text it is found in, the error says what the pass says: the
    program is valid, the compiler is at fault, and what to do."""
    row = _TEXTS[text]
    assert pipeline.compile(row.source).ok
    met = _refuse_the_text(row.word, monkeypatch)
    compiled = pipeline.compile(row.source)
    assert len(met) == 1
    assert not compiled.ok and "f" not in compiled.exports
    [error] = compiled.errors
    assert error.error_code == "E699"
    assert error.description == (
        "Internal compiler error while compiling 'f': the compiler's check "
        "of its own output refused it: refused by the test")
    assert error.rationale == local_reuse.LocalReuseRefusal.rationale
    assert error.fix == local_reuse.LocalReuseRefusal.fix
    assert error.rationale.startswith("The program is valid")
    assert "file a bug report" in error.fix


@pytest.mark.parametrize("text", _TEXTS)
def test_every_text_s_row_sees_its_own_text_alone(
        text: str, monkeypatch: pytest.MonkeyPatch) -> None:
    """With the one text of a row written as it was emitted, never finished,
    nothing is left for the row to refuse, so the test above fails for it."""
    row = _TEXTS[text]
    real = context.WasmContext.finish_function
    bypassed: list[str] = []

    def bypass(self: context.WasmContext, body: list[str]) -> list[str]:
        caller = sys._getframe(1)
        if caller.f_code.co_name == row.caller and (
                not row.name or caller.f_locals[row.name] is body):
            bypassed.append(row.caller)
            return [*(f"    (local {name} {ty})"
                      for name, ty in self._locals), *body]
        return real(self, body)

    monkeypatch.setattr(context.WasmContext, "finish_function", bypass)
    met = _refuse_the_text(row.word, monkeypatch)
    compiled = pipeline.compile(row.source)
    assert compiled.ok, [d.format() for d in compiled.errors]
    assert bypassed and not met


def test_the_rows_name_every_place_a_text_is_finished() -> None:
    """The functions of the code-generation layer that call
    `finish_function` are the ones the rows name."""
    callers = set()
    for path in codegen_sources():
        for node in pyast.walk(pyast.parse(path.read_text(encoding="utf-8"))):
            if isinstance(node, pyast.FunctionDef) and any(
                    isinstance(n, pyast.Call)
                    and isinstance(n.func, pyast.Attribute)
                    and n.func.attr == "finish_function"
                    for n in pyast.walk(node)):
                callers.add(node.name)
    assert callers == {row.caller for row in _TEXTS.values()}


def test_nothing_but_the_operand_of_a_local_changes(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """Every other word of the function, and so every load, store, call and
    global and their order, is the text that went in."""
    real = context.finish_function
    reused = []

    def compare(n_params: int, allocated: Sequence[tuple[str, str]],
                body: Sequence[str]) -> list[str]:
        out = real(n_params, allocated, body)
        kept = [line for line in out if not line.startswith("    (local ")]
        before, after = (
            re.sub(r"(local\.\w+) \d+", r"\1 _", "\n".join(lines)).split()
            for lines in (body, kept))
        assert before == after
        reused.append(len(allocated) - (len(out) - len(kept)))
        return out

    monkeypatch.setattr(context, "finish_function", compare)
    assert pipeline.compile(_PROGRAM).ok
    assert max(reused) > 20


def test_a_function_named_like_an_instruction_is_only_a_name(
        tmp_path: Path) -> None:
    """`$:local.get` is a call's operand, to the reader and to the search."""
    entry = pipeline.write_tree(tmp_path, {
        "local.vera": (
            "public fn get(@Int -> @Int)\n  requires(true)\n  ensures(true)\n"
            "  effects(pure)\n{ @Int.0 + 1 }\n"),
        "main.vera": (
            "import local;\n\npublic fn f(@Int -> @Int)\n  requires(true)\n"
            "  ensures(true)\n  effects(pure)\n{ local::get(@Int.0) + 2 }\n")})
    compiled = pipeline.compile(entry)
    assert compiled.ok, [d.format() for d in compiled.errors]
    assert pipeline.run(compiled, "f", [4]).value == 7
    text = "local.get 0\ncall $:local.get\ncall $if"
    assert local_reuse.searched(text) == ["local.get 0", "call", "call"]
    assert [s.word for s in local_reuse.read(text)] == [
        "local.get", "call", "call"]


# =====================================================================
# The census: what the emitters' source spells
# =====================================================================

#: What starts a line of WAT, or of anything else.
_FIRST = re.compile(r"\s*([a-z][a-z0-9_.]*)(?=(\s?))(?!\S)")
#: An instruction's dotted name wherever it stands, by its family, so that a
#: name no instruction has is reported too.
_DOTTED = re.compile(
    r"(?<![\w$.:/`-])((?:i32|i64|f32|f64|v128|i8x16|i16x8|i32x4|i64x2|f32x4|"
    r"f64x2|local|global|memory|table|ref|data|elem|i31|struct|array|any|"
    r"extern)(?:\.[a-z][a-z0-9_]*)+)(?![\w.(])")
_HOLE = "\x00"
#: The namespaces an emitter may compute a name in: every instruction of each.
_WHOLE = {"global.": ("global.get", "global.set"),
          "local.": ("local.get", "local.set", "local.tee")}
#: The value types an emitter writes in front of an instruction's name.
_TYPES = ("i32", "i64", "f64")


def _refusal(word: str) -> str:
    """What wasmtime's parser says of *word* as a function's whole body:
    nothing, where it is an instruction that needs no operand."""
    try:
        wasmtime.wat2wasm(f"(module (func {word}))")
    except wasmtime.WasmtimeError as refused:
        return str(refused).split("\n")[0]
    return ""


def _is_instruction(word: str, operand: bool) -> bool:
    """Whether *word*, with something after it or not, is an instruction.

    WebAssembly's names are the parser's to say, the retired `try` family
    and the proposals' included.  A word is no name where the parser says of
    it what it says of a word that is none, or of a number (`inf`).  A name
    that needs an operand and has none is a word and not a line."""
    said = _refusal(word)
    return not said or (
        operand and said not in (_refusal("nonsense"), _refusal("0")))


def _strings(tree: pyast.AST) -> Iterator[str]:
    """Every string of *tree* that is no docstring and is not compared with
    something, each part an f-string computes shown as :data:`_HOLE`."""
    skipped = {id(n.value) for n in pyast.walk(tree)
               if isinstance(n, pyast.Expr)}
    for node in pyast.walk(tree):
        if isinstance(node, pyast.Compare):
            for side in (node.left, *node.comparators):
                skipped.add(id(side))
                if isinstance(side, (pyast.Tuple, pyast.List, pyast.Set)):
                    skipped.update(id(item) for item in side.elts)
    for node in pyast.walk(tree):
        if isinstance(node, pyast.JoinedStr):
            skipped.update(id(part) for part in node.values)
            yield "".join(
                str(part.value) if isinstance(part, pyast.Constant) else _HOLE
                for part in node.values)
    for node in pyast.walk(tree):
        if isinstance(node, pyast.Constant) and isinstance(node.value, str) \
                and id(node) not in skipped:
            yield node.value


def spelled(source: str) -> set[str]:
    """Every instruction a string of the Python *source* spells."""
    words: set[str] = set()
    for text in _strings(pyast.parse(source)):
        for raw in text.split("\n"):
            line = raw.split(";;")[0]
            # `{type}.load`: the name with each type in front.
            for suffix in re.findall(rf"{_HOLE}\.([a-z][a-z0-9_]*)", line):
                if re.match(rf"\s*{_HOLE}\.", line):
                    words.update(f"{ty}.{suffix}" for ty in _TYPES)
            # `global.{access}`: every name there is.  `i64.{op}`: one no
            # reader of the source can know.
            for start in re.findall(
                    rf"\b((?:i32|i64|f64|local|global|memory)\.\w*){_HOLE}",
                    line):
                words.update(_WHOLE.get(start, (start + _HOLE,)))
            words.update(_DOTTED.findall(line))
            first = _FIRST.match(line.replace(_HOLE, " "))
            if first and _is_instruction(first[1], bool(first[2])):
                words.add(first[1])
    return words


def _census(root: Path = ROOT / "vera") -> set[str]:
    """Every instruction the emitters of the `vera` package at *root*
    spell."""
    words: set[str] = set()
    for path in codegen_sources(root):
        words |= spelled(emitter_source(path, root))
    return words


def test_every_instruction_an_emitter_spells_is_one_the_reader_knows() -> None:
    census = _census()
    assert not census - set(local_reuse.INSTRUCTIONS)
    # The census sees each way the emitters write a name.
    assert {"i64.const", "br_if", "try_table", "throw_ref", "return_call",
            "call_indirect", "memory.copy", "f64.store", "local.tee",
            "unreachable"} <= census


def test_the_census_reports_an_emitter_with_a_new_instruction() -> None:
    new = '''
def emit(ty, op):
    """A docstring may say i32.atomic.rmw or ref.cast."""
    return ["i32.popcnt", "ref.is_null", f"{ty}.load16_s offset=4",
            f"  br_on_null {op}", f"i64.{op}", "a\\n  rethrow 0"]
'''
    assert spelled(new) - set(local_reuse.INSTRUCTIONS) == {
        "ref.is_null", "f64.load16_s", "br_on_null", "i64." + _HOLE,
        "rethrow"}


@pytest.mark.parametrize("line", [
    "try", "try $t (result i32)", "catch $e", "  catch {tag}", "catch_all",
    "resume $k", "atomic.fence", "cont.new $k",
    "local.get 0 i32.atomic.rmw.add"])
def test_the_census_knows_every_name_webassembly_has(line: str) -> None:
    """The reader knows none of these, and a line of any is reported."""
    new = f"def emit(tag):\n    return [f{line!r}]\n"
    assert spelled(new) - set(local_reuse.INSTRUCTIONS) == {
        line.replace("local.get 0", "").split()[0]}


def test_a_name_compared_with_or_alone_without_its_operand_is_not_a_line(
        ) -> None:
    assert not spelled(
        'def read(word):\n    if word == "catch_all" or word in ("try", "x"):'
        '\n        return {"catch", "resume"}\n')


def test_the_census_sees_a_new_instruction_in_every_module(
        tmp_path: Path) -> None:
    """Each module of the layer with one added to its end, the one that
    holds the reader's tables among them."""
    missed = []
    for path in codegen_sources():
        rel = path.relative_to(ROOT / "vera")
        copy = tmp_path / rel.with_suffix("") / rel
        copy.parent.mkdir(parents=True)
        copy.write_text(
            path.read_text(encoding="utf-8")
            + '\n\ndef _planted():\n    return ["ref.is_null"]\n',
            encoding="utf-8")
        if "ref.is_null" not in _census(tmp_path / rel.with_suffix("")):
            missed.append(rel.as_posix())
    assert not missed
    assert (tmp_path / "wasm/local_reuse/wasm/local_reuse.py").exists()


# =====================================================================
# The reader
# =====================================================================


def test_the_reader_reads_every_control_form() -> None:
    steps = local_reuse.read(
        "try_table $t (result i32 i32) (catch $e $a) (catch_ref $e 1)"
        " (catch_all 0) (catch_all_ref $b)\n"
        "  br_table 0 $a 2\n"
        "  call_indirect $table (type $sig) (param i32) (result i64)\n"
        "  i32.load offset=4 align=2 local.tee 7 (;vera-check:3;) ;; end\n"
        "  throw $e\nend")
    assert steps[0] == Step("try_table", Form.TRY, names=("$t",), catches=(
        ("$e", "$a"), ("$e", "1"), (None, "0"), (None, "$b")))
    assert steps[1].names == ("0", "$a", "2")
    assert [s.word for s in steps[2:]] == [
        "call_indirect", "local.tee", "throw", "end"]
    assert steps[3].local == 7


@pytest.mark.parametrize("line", [
    "local.get", "local.get $x", "br", "i64.const", "(i32.const 1)",
    "try_table (delegate 0)", "block (result", "if (then)", "local.frob 1",
    "call_indirect (local i32)"])
def test_the_reader_refuses_what_it_cannot_read(line: str) -> None:
    with pytest.raises(CodegenInvariantError, match="cannot read"):
        local_reuse.read(line)


@pytest.mark.parametrize("body", [
    "end", "block", "if\nelse\nelse\nend", "block\nelse\nend",
    "block $a\nbr $b\nend", "br 1"])
def test_code_with_no_structure_is_refused(body: str) -> None:
    with pytest.raises(CodegenInvariantError):
        local_reuse.finish_function(0, [], body.split("\n"))


# =====================================================================
# The check, form by form
# =====================================================================


def _verdict(body: str, index: Mapping[int, int], n_params: int = 0) -> bool:
    """Whether the check accepts numbering *index* of *body*."""
    size = max(index.values(), default=-1) + 1
    index = {**{p: p for p in range(n_params)}, **index}
    try:
        local_reuse.check(
            local_reuse.read(body), index, n_params,
            dict.fromkeys(index, "i32"), ["i32"] * max(0, size - n_params))
    except CodegenInvariantError:
        return False
    return True


#: Bodies in which locals 0 and 1 may share, or may not, each with why.
_FORMS: dict[str, tuple[bool, str]] = {
    "one after the other": (
        True, "local.set 0\nlocal.get 0\nlocal.set 1\nlocal.get 1"),
    "overlapping": (
        False, "local.set 0\nlocal.set 1\nlocal.get 0"),
    "never written": (False, "local.get 0"),
    "written in one arm": (
        False, "if\nlocal.set 0\nend\nlocal.get 0"),
    "written in both arms": (
        True, "if\nlocal.set 0\nelse\nlocal.set 0\nend\nlocal.get 0"),
    "overwritten in one arm": (
        False, "local.set 0\nif\nlocal.set 1\nend\nlocal.get 0"),
    "overwritten in an arm that leaves": (
        True, "local.set 0\nif\nlocal.set 1\nreturn\nend\nlocal.get 0"),
    "overwritten in an arm that transfers": (
        True, "local.set 0\nif\nlocal.set 1\nreturn_call $g\nend\n"
              "local.get 0"),
    "overwritten in an arm that traps": (
        True, "local.set 0\nif\nlocal.set 1\nunreachable\nend\nlocal.get 0"),
    "carried round a loop": (
        False, "local.set 0\nloop $l\nlocal.get 0\nlocal.set 1\nbr_if $l\n"
               "end"),
    "carried round the outer of two loops": (
        False, "local.set 0\nloop $o\nlocal.get 0\nloop $i\nlocal.set 1\n"
               "br_if $i\nend\nbr_if $o\nend"),
    "a loop that does not turn": (
        True, "local.set 0\nloop $l\nlocal.get 0\nlocal.set 1\nend"),
    "a turn that writes it first": (
        True, "loop $l\nlocal.set 0\nlocal.get 0\nlocal.set 1\nlocal.get 1\n"
              "br_if $l\nend"),
    "a branch past the write": (
        False, "block $b\nbr_if $b\nlocal.set 0\nend\nlocal.get 0"),
    "a branch by depth past an overwrite": (
        True, "local.set 0\nblock\nblock\nbr 1\nend\nlocal.set 1\nend\n"
              "local.get 0"),
    "a table with one target past an overwrite": (
        False, "local.set 0\nblock $a\nblock $b\nbr_table $a $b\nend\n"
               "local.set 1\nend\nlocal.get 0"),
    "a branch by depth to the block it stands in": (
        False, "local.set 0\nblock\nblock\nbr 0\nend\nlocal.set 1\nend\n"
               "local.get 0"),
    "a branch by a name two open blocks have": (
        False, "local.set 0\nblock $b\nblock $b\nbr $b\nend\nlocal.set 1\n"
               "end\nlocal.get 0"),
    "dead code": (True, "return\nlocal.get 0"),
    "a throw after an overwrite": (
        False, "local.set 0\nblock $c\ntry_table (catch $e $c)\nlocal.set 1\n"
               "call $g\nend\nreturn\nend\nlocal.get 0"),
    "a throw before an overwrite": (
        True, "local.set 0\nblock $c\ntry_table (catch $e $c)\ncall $g\n"
              "local.set 1\nend\nreturn\nend\nlocal.get 0"),
    "a throw no clause here catches": (
        True, "local.set 0\nblock $c\ntry_table (catch $e $c)\nlocal.set 1\n"
              "throw $other\nend\nreturn\nend\nlocal.get 0"),
    "a throw an inner clause catches first": (
        True, "local.set 0\nblock $o\ntry_table (catch_all $o)\nblock $i\n"
              "try_table (catch_all $i)\nlocal.set 1\ncall $g\nend\nreturn\n"
              "end\nreturn\nend\nreturn\nend\nlocal.get 0"),
    "a throw past an inner clause of another tag": (
        False, "local.set 0\nblock $o\ntry_table (catch_all $o)\nblock $i\n"
               "try_table (catch $e $i)\nlocal.set 1\ncall $g\nend\nreturn\n"
               "end\nreturn\nend\nreturn\nend\nlocal.get 0"),
    "a rethrow after an overwrite": (
        False, "local.set 0\nblock $o\ntry_table (catch_all $o)\n"
               "local.set 1\nthrow_ref\nend\nreturn\nend\nlocal.get 0"),
}


@pytest.mark.parametrize("form", _FORMS)
def test_the_check_decides_every_control_form(form: str) -> None:
    allowed, body = _FORMS[form]
    assert _verdict(body, {0: 0, 1: 0}) is allowed


def test_a_parameter_is_written_at_entry_and_keeps_its_local() -> None:
    assert _verdict("local.get 0", {}, n_params=1)
    assert not _verdict("local.set 1\nlocal.get 0", {1: 0}, n_params=1)


# =====================================================================
# The oracle: running the code
# =====================================================================


def _generate(rng: random.Random, n_locals: int) -> str:
    """A structured body: writes, reads (most of a local some line above
    writes), blocks, loops, `if`s with and without an `else`, handlers, and
    branches of every kind."""
    written = [v for v in range(n_locals) if rng.random() < 0.5]
    lines = [f"local.set {v}" for v in written]

    def block(depth: int, labels: int) -> None:
        for _ in range(rng.randint(2, 5) if depth else 6):
            kind = rng.choices(
                ("set", "get", "open", "br_if", "call", "leave"),
                (5, 4, 3 if depth < 4 else 0, 2, 2, 1))[0]
            if kind == "set":
                written.append(rng.randrange(n_locals))
                lines.append(f"{rng.choice(('local.set', 'local.tee'))} "
                             f"{written[-1]}")
            elif kind == "get" and written:
                lines.append(f"local.get {rng.choice(written)}")
            elif kind == "br_if" and labels:
                lines.append(f"br_if {rng.randrange(labels)}")
            elif kind == "leave" and depth:
                lines.append(rng.choice(
                    ("return", "throw $e", "unreachable",
                     f"br {rng.randrange(labels)}",
                     f"br_table {rng.randrange(labels)} "
                     f"{rng.randrange(labels)}")))
                return
            elif kind == "call":
                lines.append("call $g")
            elif kind == "open":
                opener = rng.choice(("block", "loop", "loop", "if", "if-else",
                                     "try"))
                if opener == "try":
                    # The clause lands at the end of the block around it.
                    lines.append("block")
                    lines.append("try_table "
                                 + rng.choice(("(catch $e 0)", "(catch_all 0)")))
                    block(depth + 1, labels + 2)
                    lines.append("end")
                    block(depth + 1, labels + 1)
                else:
                    lines.append(opener.split("-")[0])
                    block(depth + 1, labels + 1)
                    if opener == "if-else":
                        lines.append("else")
                        block(depth + 1, labels + 1)
                lines.append("end")

    block(0, 0)
    return "\n".join(lines)


def _walk(steps: Sequence[Step], index: Mapping[int, int],
          rng: random.Random, turns: int = 120) -> bool:
    """Run *steps* once, each choice drawn from *rng*, holding in every new
    local the old one written last.  False when a read finds another."""
    ends: dict[int, int] = {}
    arms: dict[int, int] = {}
    stack: list[int] = []
    for at, step in enumerate(steps):
        if step.form in (Form.OPEN, Form.TRY):
            stack.append(at)
        elif step.form is Form.ELSE:
            arms[stack[-1]] = at
        elif step.form is Form.END:
            ends[stack.pop()] = at
    held: dict[int, int] = {}
    openers: list[int] = []
    at = 0

    def branch(depth: int) -> int:
        """Where a branch *depth* blocks out goes on, or past the end."""
        if depth >= len(openers):
            return len(steps)
        to = openers[len(openers) - 1 - depth]
        if steps[to].word == "loop":
            del openers[len(openers) - depth:]
            return to + 1
        del openers[len(openers) - 1 - depth:]
        return ends[to] + 1

    def throw(tag: str) -> int:
        while openers:
            catches = steps[openers.pop()].catches
            for caught, label in catches:
                if caught in (None, tag):
                    return branch(int(label))
        return len(steps)

    while at < len(steps) and turns:
        turns -= 1
        step = steps[at]
        if step.word == "local.get":
            if held.get(index[step.local]) != step.local:
                return False
        elif step.form is Form.LOCAL:
            held[index[step.local]] = step.local
        elif step.form in (Form.OPEN, Form.TRY):
            openers.append(at)
            if step.word == "if" and rng.random() < 0.5:
                if at in arms:
                    at = arms[at]
                else:
                    openers.pop()
                    at = ends[at]
        elif step.form is Form.ELSE:
            at = ends[openers.pop()]
        elif step.form is Form.END:
            openers.pop()
        elif step.form in (Form.BRANCH, Form.TABLE):
            if step.word != "br_if" or rng.random() < 0.5:
                at = branch(int(rng.choice(step.names)))
                continue
        elif step.form is Form.THROW:
            at = throw("$e")
            continue
        elif step.form is Form.CALL:
            if rng.random() < 0.5:
                at = throw(rng.choice(("$e", "$other")))
                continue
        else:
            return True
        at += 1
    return True


def _agrees(steps: Sequence[Step], index: Mapping[int, int],
            rng: random.Random, walks: int) -> bool:
    return all(_walk(steps, index, rng) for _ in range(walks))


def test_the_check_and_the_code_agree_on_generated_functions() -> None:
    """What the check accepts, no walk refutes; what it refuses, a walk
    refutes in all but a few (a path the draws did not take), the pass's own
    numbering with one value moved among them; and the pass's numbering is
    accepted wherever the function reads nothing unwritten,
    which its old numbering decides."""
    n_locals = 6
    accepted = refused = unrefuted = planned = shared = near = 0
    for seed in range(1500):
        rng = random.Random(seed)
        steps = local_reuse.read(_generate(rng, n_locals))
        types = dict.fromkeys(range(n_locals), "i32")

        def verdict(index: Mapping[int, int]) -> bool:
            try:
                local_reuse.check(steps, index, 0, types, ["i32"] * n_locals)
            except CodegenInvariantError:
                return False
            return True

        own = {v: v for v in range(n_locals)}
        drawn = {v: rng.randrange(4) for v in range(n_locals)}
        candidates = [own, drawn]
        if verdict(own):
            planned += 1
            index, declared = local_reuse.plan(steps, 0, types)
            local_reuse.check(steps, index, 0, types, declared)
            assert _agrees(steps, index, rng, 60), seed
            shared += len(declared) < len(index)
            if len(declared) > 1:
                # The pass's numbering with one value moved.
                moved = rng.choice(sorted(index))
                candidates.append({**index, moved: (
                    index[moved] + 1) % len(declared)})
                near += not verdict(candidates[-1])
        for index in candidates:
            if verdict(index):
                accepted += 1
                assert _agrees(steps, index, rng, 60), (seed, index)
            else:
                refused += 1
                unrefuted += _agrees(steps, index, rng, 400)
    assert min(accepted, refused, planned, shared, near) > 100, (
        accepted, refused, planned, shared, near)
    assert unrefuted <= refused // 50, (unrefuted, refused)


def _mutated(name: str, change: Callable[..., None],
             monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(local_reuse._Check, name, change)


def test_the_oracle_reports_a_check_that_forgets_a_throw(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """The oracle is worth its agreement: a check with one rule taken out
    accepts what a walk refutes."""
    _mutated("_throw", lambda self, tag: None, monkeypatch)
    with pytest.raises(AssertionError):
        test_the_check_and_the_code_agree_on_generated_functions()
