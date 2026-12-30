"""Appending to the newest version of a string or an array is amortised O(1).

`string_concat` (and so interpolation), `array_append`, `array_concat` and
`string_pad_end` copied the left value into a new block on every call, so a
value built from n pieces copied O(n^2) bytes.  They now extend it through
the runtime's one `$extend` (`vera/codegen/assembly.py`, spec §12.5.2): in
place when the left value is the newest value of an extendable block with
room, else into a new block, with twice the room when the left value was
the newest of a full one.  Values stay immutable: the block's used length
is the longest value any holder has, and an in-place write lands past it.

The class this file holds: any program whose strings and arrays are built
by extension, with older versions kept, extended again, passed through
functions and closures, stored in data structures, sliced, compared and
hashed, prints what a model of immutable values prints.  The instrument is
a generator: each cell is one element type and one seed, compiled to one
program (a sequence of operations over many named values, every one printed
at the end), run under wasmtime and under the browser harness, with the
ordinary collector and with every allocation collecting
(`VERA_EAGER_GC=1`), and compared with the model, a Python program over
Python values.

Beside it, the runtime's own decisions are pinned in a harness module that
exports `$extend` (`_Runtime`): when it extends in place and when it copies,
the capacity it gives, that the collector never scans the spare capacity,
and that no block `$alloc` hands out (a host's included) is extendable.  The
red-first pins count, with the runtime's work counters (`VERA_WORK_COUNTERS`),
the bytes allocated and the bytes `$copy`, the module's one byte copy,
copies while a `String`, an `Array<Int>` and an `Array<String>` are built
by n appends, at two sizes eight times apart, through the programs and the
runner of `tests/test_gc_heap_growth_1731.py`.
"""

from __future__ import annotations

import functools
import json
import os
import gc
import random
import subprocess
import weakref
from collections.abc import Callable, Iterator
from contextlib import contextmanager
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

import pytest
import wasmtime

from tests import pipeline
from tests.gc_cap_sequences import extend_request
from tests.guard_emitter_scan import codegen_sources, emitter_source
from tests.node_helpers import HAS_EXNREF, harness_command, needs_node
from tests.test_gc_heap_growth_1731 import (
    FACTOR, GC_PER_ALLOC, SIZES, _collector_per_alloc, _compile, _run,
)
from vera.heap_layout import (
    ALLOC_REQUEST_LIMIT,
    EXTEND_GROWTH,
    EXTEND_TRAILER,
    HEADER_EXTENDABLE,
    HEAP_CEILING,
    header_size,
)
from vera.trap_registry import TRAP_KINDS

pytestmark = pytest.mark.matrix(decides=[
    "vera/codegen/assembly.py",
    "vera/heap_layout.py",
    "vera/wasm/calls_arrays.py",
    "vera/wasm/calls_strings.py",
    "vera/wasm/helpers.py",
])


@contextmanager
def _eager_gc(eager: bool) -> Iterator[None]:
    """`VERA_EAGER_GC` as *eager* while a module compiles (it is read then)."""
    saved = os.environ.get("VERA_EAGER_GC")
    if eager:
        os.environ["VERA_EAGER_GC"] = "1"
    else:
        os.environ.pop("VERA_EAGER_GC", None)
    try:
        yield
    finally:
        if saved is None:
            os.environ.pop("VERA_EAGER_GC", None)
        else:
            os.environ["VERA_EAGER_GC"] = saved


# ---------------------------------------------------------------------------
# The model: element types, their literals, their printing
# ---------------------------------------------------------------------------

_LETTERS = "abcxyz"


@dataclass(frozen=True)
class Kind:
    """One element type the generator builds values of.

    ``ty`` is the value's Vera type (``String`` or ``Array<E>``), ``elem``
    the type one append adds (a piece for ``String``), ``literal`` writes
    a Python value of that type in Vera, ``show`` is the Vera function
    printing a value and ``render`` the model's printing of one."""

    name: str
    ty: str
    elem: str
    piece: Callable[[random.Random], Any]
    literal: Callable[[Any], str]
    show: str
    render: Callable[[Any], str]

    @property
    def is_string(self) -> bool:
        return self.ty == "String"

    def empty(self) -> Any:
        return "" if self.is_string else []

    def value_literal(self, value: Any) -> str:
        if self.is_string:
            return self.literal(value)
        return "[" + ", ".join(self.literal(x) for x in value) + "]"

    def extend(self, value: Any, piece: Any) -> Any:
        return value + piece if self.is_string else [*value, piece]


def _word(rng: random.Random, low: int = 0) -> str:
    return "".join(rng.choice(_LETTERS) for _ in range(rng.randint(low, 3)))


def _str_lit(s: str) -> str:
    return json.dumps(s)


def _int_lit(n: int) -> str:
    return str(n)


def _float_lit(x: float) -> str:
    return repr(x)


def _opt_lit(o: int | None) -> str:
    return "None" if o is None else f"Some({o})"


def _ints_lit(xs: list[int]) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]"


def _show_fn(name: str, ty: str, body: str) -> str:
    return (f"private fn {name}(@{ty} -> @String)\n"
            "  requires(true) ensures(true) effects(pure)\n"
            "{\n  " + body + "\n}\n")


_SHOW_DEFS = {
    "show_s": _show_fn("show_s", "String", "@String.0"),
    "show_i": _show_fn("show_i", "Array<Int>",
                       "string_join(array_map(@Array<Int>.0, fn(@Int -> @String) "
                       "effects(pure) { int_to_string(@Int.0) }), \",\")"),
    "show_f": _show_fn("show_f", "Array<Float64>",
                       "string_join(array_map(@Array<Float64>.0, fn(@Float64 -> @String) "
                       "effects(pure) { float_to_string(@Float64.0) }), \",\")"),
    "show_ss": _show_fn("show_ss", "Array<String>",
                        "string_join(@Array<String>.0, \",\")"),
    "show_o": _show_fn("show_o", "Array<Option<Int>>",
                       "string_join(array_map(@Array<Option<Int>>.0, fn(@Option<Int> -> @String) "
                       "effects(pure) { match @Option<Int>.0 { Some(@Int) -> int_to_string(@Int.0), "
                       "None -> \"N\" } }), \",\")"),
    "show_ii": _show_fn("show_ii", "Array<Array<Int>>",
                        "string_join(array_map(@Array<Array<Int>>.0, fn(@Array<Int> -> @String) "
                        "effects(pure) { string_join(array_map(@Array<Int>.0, fn(@Int -> @String) "
                        "effects(pure) { int_to_string(@Int.0) }), \",\") }), \";\")"),
}

KINDS = {k.name: k for k in (
    Kind("string", "String", "String", lambda r: _word(r), _str_lit, "show_s",
         lambda v: v),
    Kind("ints", "Array<Int>", "Int", lambda r: r.randint(-50, 50), _int_lit,
         "show_i", lambda v: ",".join(str(x) for x in v)),
    Kind("floats", "Array<Float64>", "Float64",
         lambda r: r.randint(-40, 40) / 4, _float_lit, "show_f",
         lambda v: ",".join(repr(x) for x in v)),
    Kind("strings", "Array<String>", "String", lambda r: _word(r, 1), _str_lit,
         "show_ss", lambda v: ",".join(v)),
    Kind("options", "Array<Option<Int>>", "Option<Int>",
         lambda r: None if r.random() < 0.3 else r.randint(-9, 9), _opt_lit,
         "show_o", lambda v: ",".join("N" if x is None else str(x) for x in v)),
    Kind("arrays", "Array<Array<Int>>", "Array<Int>",
         lambda r: [r.randint(0, 9) for _ in range(r.randint(1, 3))], _ints_lit,
         "show_ii", lambda v: ";".join(",".join(str(y) for y in x) for x in v)),
)}


# ---------------------------------------------------------------------------
# The generator
# ---------------------------------------------------------------------------

#: The operations a program is made of (`Program.step`), each with its
#: weight.  Every one but the reads binds new values of the kind's type.
OPS = {
    "append_newest": 6, "append_older": 4, "extend_twice": 2, "concat": 3,
    "concat_literal": 2, "through_fn": 2, "returned_twice": 1, "closure": 2,
    "store_option": 2, "store_array": 2, "slice": 3, "fold": 2,
    "interpolate": 2, "pad_end": 1, "compare": 2, "hash": 1,
}

#: The operations only a string takes; an array cell appends instead.
STRING_ONLY = frozenset({"interpolate", "pad_end"})


@dataclass
class Program:
    """A generated program and its model: ``values`` holds every binding of
    the kind's type, oldest first, as the model computes it; ``lines`` the
    statements of `main`; ``expected`` what it prints."""

    kind: Kind
    rng: random.Random
    values: list[Any] = field(default_factory=list)
    lines: list[str] = field(default_factory=list)
    expected: list[str] = field(default_factory=list)
    taken: set[str] = field(default_factory=set)

    def at(self, k: int) -> str:
        """The slot of ``values[k]``: the newest binding is ``.0``."""
        return f"@{self.kind.ty}.{len(self.values) - 1 - k}"

    def bind(self, expr: str, value: Any) -> None:
        self.lines.append(f"let @{self.kind.ty} = {expr};")
        self.values.append(value)

    def pick(self) -> int:
        return self.rng.randrange(len(self.values))

    def append_expr(self, slot: str, piece: Any) -> str:
        fn = "string_concat" if self.kind.is_string else "array_append"
        return f"{fn}({slot}, {self.kind.literal(piece)})"

    def concat_expr(self, a: str, b: str) -> str:
        fn = "string_concat" if self.kind.is_string else "array_concat"
        return f"{fn}({a}, {b})"

    def step(self, op: str) -> None:
        k, rng = self.kind, self.rng
        if op in STRING_ONLY and not k.is_string:
            op = "append_newest"
        self.taken.add(op)
        if op == "append_newest" or op == "append_older":
            src = len(self.values) - 1 if op == "append_newest" else self.pick()
            piece = k.piece(rng)
            self.bind(self.append_expr(self.at(src), piece),
                      k.extend(self.values[src], piece))
        elif op == "extend_twice":
            src = self.pick()
            for _ in range(2):
                piece = k.piece(rng)
                self.bind(self.append_expr(self.at(src), piece),
                          k.extend(self.values[src], piece))
        elif op == "concat":
            a, b = self.pick(), self.pick()
            self.bind(self.concat_expr(self.at(a), self.at(b)),
                      self.values[a] + self.values[b])
        elif op == "concat_literal":
            a = self.pick()
            lit = (_word(rng) if k.is_string
                   else [k.piece(rng) for _ in range(rng.randint(1, 3))])
            self.bind(self.concat_expr(self.at(a), k.value_literal(lit)),
                      self.values[a] + lit)
        elif op == "through_fn":
            src, piece = self.pick(), k.piece(rng)
            self.bind(f"ext({self.at(src)}, {k.literal(piece)})",
                      k.extend(self.values[src], piece))
        elif op == "returned_twice":
            # One value, returned by a function to two callers, each of
            # which extends it.
            src = self.pick()
            self.bind(f"same({self.at(src)})", self.values[src])
            mid = len(self.values) - 1
            for _ in range(2):
                piece = k.piece(rng)
                self.bind(self.append_expr(self.at(mid), piece),
                          k.extend(self.values[mid], piece))
        elif op == "closure":
            src, piece = self.pick(), k.piece(rng)
            self.lines.append(
                f"let @Array<{k.ty}> = array_map([0, 1], fn(@Int -> @{k.ty}) "
                f"effects(pure) {{ {self.append_expr(self.at(src), piece)} }});")
            value = k.extend(self.values[src], piece)
            self.bind(f"@Array<{k.ty}>.0[1]", value)
            self.bind(f"@Array<{k.ty}>.0[0]", value)
        elif op in ("store_option", "store_array"):
            # Store a value, extend it while stored, read the stored copy.
            src = self.pick()
            stored = self.values[src]
            if op == "store_option":
                self.lines.append(f"let @Option<{k.ty}> = Some({self.at(src)});")
            else:
                self.lines.append(f"let @Array<{k.ty}> = [{self.at(src)}];")
            piece = k.piece(rng)
            self.bind(self.append_expr(self.at(src), piece), k.extend(stored, piece))
            if op == "store_option":
                read = (f"match @Option<{k.ty}>.0 {{ Some(@{k.ty}) -> @{k.ty}.0, "
                        f"None -> @{k.ty}.0 }}")
            else:
                read = f"@Array<{k.ty}>.0[0]"
            self.bind(read, stored)
            piece = k.piece(rng)
            self.bind(self.append_expr(self.at(len(self.values) - 1), piece),
                      k.extend(stored, piece))
        elif op == "slice":
            src = self.pick()
            n = len(self.values[src])
            lo = rng.randint(0, n)
            hi = rng.randint(lo, n)
            fn = "string_slice" if k.is_string else "array_slice"
            self.bind(f"{fn}({self.at(src)}, {lo}, {hi})", self.values[src][lo:hi])
        elif op == "fold":
            src, m = self.pick(), rng.randint(1, 40)
            pieces = [k.piece(rng) for _ in range(3)]
            body = self.kind_fold_body(pieces)
            value = self.values[src]
            for i in range(m):
                value = k.extend(value, pieces[i % 3])
            self.bind(f"array_fold(array_range(0, {m}), {self.at(src)}, "
                      f"fn(@{k.ty}, @Int -> @{k.ty}) effects(pure) {{ {body} }})", value)
        elif op == "interpolate":
            src, piece = self.pick(), _word(rng)
            self.bind(f'"\\({self.at(src)}){piece}"', self.values[src] + piece)
        elif op == "pad_end":
            src = self.pick()
            n = len(self.values[src])
            target, fill = n + rng.randint(0, 4), rng.choice(_LETTERS)  # one ASCII character (#509)
            pad = (fill * (target - n + 1))[:max(target - n, 0)]
            self.bind(f"string_pad_end({self.at(src)}, {target}, {_str_lit(fill)})",
                      self.values[src] + pad)
        elif op in ("compare", "hash"):
            a, b = self.pick(), self.pick()
            sa, sb = (f"{k.show}({self.at(a)})", f"{k.show}({self.at(b)})")
            ra, rb = k.render(self.values[a]), k.render(self.values[b])
            if op == "compare":
                self.lines.append(f'IO.print("\\({sa} == {sb})\\n");')
                self.expected.append(f"{'true' if ra == rb else 'false'}\n")
            else:
                self.lines.append(
                    f'IO.print("\\(map_size(map_insert(map_insert(map_new(), '
                    f'{sa}, 1), {sb}, 2)))\\n");')
                self.expected.append(f"{1 if ra == rb else 2}\n")
        else:  # pragma: no cover — OPS names every branch
            raise AssertionError(op)

    def kind_fold_body(self, pieces: list[Any]) -> str:
        """Append ``pieces[i % 3]`` to the accumulator ``@T.0``."""
        k = self.kind
        lits = [k.literal(p) for p in pieces]
        pick = (f"if @Int.0 % 3 == 0 then {{ {lits[0]} }} else {{ "
                f"if @Int.0 % 3 == 1 then {{ {lits[1]} }} else {{ {lits[2]} }} }}")
        if k.is_string:
            return f"string_concat(@String.0, {pick})"
        return f"array_append(@{k.ty}.0, {pick})"

    def source(self) -> str:
        k = self.kind
        if k.is_string:
            ext = "string_concat(@String.1, @String.0)"
            params = "@String, @String"
        else:
            ext = f"array_append(@{k.ty}.0, @{k.elem}.0)"
            params = f"@{k.ty}, @{k.elem}"
        prints = [f"IO.print({k.show}({self.at(i)}));\n  IO.print(\"\\n\");"
                  for i in range(len(self.values))] + ['IO.print("")']
        return (
            _SHOW_DEFS[k.show] + "\n"
            + f"private fn ext({params} -> @{k.ty})\n"
            "  requires(true) ensures(true) effects(pure)\n"
            "{\n  " + ext + "\n}\n\n"
            + f"private fn same(@{k.ty} -> @{k.ty})\n"
            "  requires(true) ensures(true) effects(pure)\n"
            "{\n  @" + k.ty + ".0\n}\n\n"
            "public fn main(@Unit -> @Unit)\n"
            "  requires(true) ensures(true) effects(<IO>)\n{\n  "
            + "\n  ".join(self.lines + prints) + "\n}\n")

    def stdout(self) -> str:
        return "".join(self.expected) + "".join(
            self.kind.render(v) + "\n" for v in self.values)


def generate(kind: Kind, seed: int, ops: int = 28) -> Program:
    rng = random.Random(f"{kind.name}-{seed}")
    prog = Program(kind, rng)
    first = (_word(rng, 1) if kind.is_string
             else [kind.piece(rng) for _ in range(rng.randint(0, 2))])
    # The first value is a literal, which the data segment holds or `$alloc`
    # builds, and never an extendable block: the first extension copies.
    if kind.is_string or first:
        prog.bind(kind.value_literal(first), first)
    else:
        prog.bind(f"array_slice({kind.value_literal([kind.piece(rng)])}, 0, 0)", [])
    names, weights = zip(*OPS.items())
    for _ in range(ops):
        prog.step(rng.choices(names, weights)[0])
    return prog


# ---------------------------------------------------------------------------
# Running a program on both hosts
# ---------------------------------------------------------------------------


def _node_stdout(wasm: bytes, tmp_path: Path) -> str:
    path = tmp_path / "cell.wasm"
    path.write_bytes(wasm)
    proc = subprocess.run(
        harness_command(path),
        capture_output=True, text=True, encoding="utf-8", timeout=120, check=False)
    assert proc.returncode == 0, proc.stderr
    out = json.loads(proc.stdout)
    assert not out.get("error"), out
    return str(out["stdout"])


def _run_cell(prog: Program, eager: bool, tmp_path: Path, node: bool) -> None:
    source = prog.source()
    with _eager_gc(eager):
        compiled = pipeline.compile(source, file="cell.vera").result
    assert compiled.ok, (compiled.diagnostics, source)
    assert ("VERA_EAGER_GC=1" in (compiled.wat or "")) == eager
    expected = prog.stdout()
    native = pipeline.run(compiled).stdout
    assert native == expected, source
    if node:
        assert _node_stdout(compiled.wasm_bytes, tmp_path) == expected, source


SEEDS = range(20)


@pytest.mark.parametrize("eager", [False, True], ids=["ordinary", "eager"])
@pytest.mark.parametrize("seed", SEEDS)
@pytest.mark.parametrize("kind", sorted(KINDS))
def test_programs_print_what_the_model_prints(
        kind: str, seed: int, eager: bool, tmp_path: Path) -> None:
    """One generated program per cell, natively and in the browser harness
    (where Node can run it), against the model of immutable values."""
    _run_cell(generate(KINDS[kind], seed), eager, tmp_path, HAS_EXNREF)


def test_the_generator_reaches_every_operation() -> None:
    """The cells' programs, over every kind and seed, take every operation,
    and every kind takes each that applies to it: a generator that stopped
    choosing one would leave its part of the class untested."""
    for kind in KINDS.values():
        seen: set[str] = set()
        for seed in SEEDS:
            seen |= generate(kind, seed).taken
        want = set(OPS) if kind.is_string else set(OPS) - STRING_ONLY
        assert seen == want, (kind.name, want - seen)


@needs_node
def test_repro_older_versions_survive_extension(tmp_path: Path) -> None:
    """The reported shape, by hand: an accumulator's older versions kept,
    extended twice, and read after the newest grew in place."""
    kind = KINDS["string"]
    prog = Program(kind, random.Random(0))
    prog.bind('"ab"', "ab")
    for piece in ("cd", "ef"):
        prog.bind(prog.append_expr(prog.at(len(prog.values) - 1), piece),
                  prog.values[-1] + piece)
    prog.bind(prog.append_expr(prog.at(1), "XY"), "abcdXY")
    prog.bind(prog.append_expr(prog.at(1), "ZZ"), "abcdZZ")
    prog.bind(prog.append_expr(prog.at(2), "gh"), "abcdefgh")
    _run_cell(prog, False, tmp_path, True)
    _run_cell(prog, True, tmp_path, True)


# ---------------------------------------------------------------------------
# The runtime's decisions, in a harness module that exports `$extend`
# ---------------------------------------------------------------------------

_HARNESS_SRC = """\
public fn main(-> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{ string_length(string_concat(int_to_string(1), "x")) }
"""

_EXPORTS = (
    '  (export "dbg_extend" (func $extend))\n'
    '  (export "dbg_collect" (func $gc_collect))\n'
    '  (export "dbg_free_head" (global $gc_free_head))\n'
    '  (export "dbg_stack_base" (global $gc_stack_base))\n'
    '  (export "dbg_heap_start" (global $gc_heap_start))\n'
)


@functools.cache
def _harness_module() -> tuple[wasmtime.Engine, wasmtime.Module]:
    with _eager_gc(False):
        wat = pipeline.compile(_HARNESS_SRC, file="harness.vera").result.wat or ""
    assert wat.rstrip().endswith(")")
    engine = wasmtime.Engine()
    return engine, wasmtime.Module(engine, wat.rstrip()[:-1] + _EXPORTS + ")")


class _Runtime:
    """The harness module's `$alloc`, `$extend`, collector and memory."""

    def __init__(self) -> None:
        engine, module = _harness_module()
        self.store = wasmtime.Store(engine)
        linker = wasmtime.Linker(engine)
        trapped: list[int] = []
        self.trapped = trapped  # the callback holds the list, not the store
        linker.define_func(
            "vera", "trap", wasmtime.FuncType([wasmtime.ValType.i32()] * 3, []),
            lambda code, _ptr, _len: trapped.append(code))
        e = linker.instantiate(self.store, module).exports(self.store)
        self.e = e
        self.mem = e["vera.memory"]

    def u32(self, addr: int) -> int:
        return int.from_bytes(self.mem.read(self.store, addr, addr + 4), "little")

    def w32(self, addr: int, value: int) -> None:
        self.mem.write(self.store, value.to_bytes(4, "little"), addr)

    def alloc(self, n: int) -> int:
        return int(self.e["vera.alloc"](self.store, n))

    def extend(self, p: int, n: int, k: int) -> int:
        return int(self.e["dbg_extend"](self.store, p, n, k))

    def header(self, p: int) -> int:
        return self.u32(p - 4)

    def extendable(self, p: int) -> bool:
        return bool(self.header(p) & HEADER_EXTENDABLE)

    def capacity(self, p: int) -> int:
        return header_size(self.header(p)) - EXTEND_TRAILER

    def used(self, p: int) -> int:
        return self.u32(p + self.capacity(p))

    def keep(self, *roots: int) -> None:
        base = int(self.e["dbg_stack_base"].value(self.store)) + 8
        for i, root in enumerate(roots):
            self.w32(base + 4 * i, root)
        self.e["vera.gc_sp"].set_value(self.store, base + 4 * len(roots))

    def collect(self) -> None:
        self.e["dbg_collect"](self.store)

    def free_list(self) -> list[int]:
        out, node = [], int(self.e["dbg_free_head"].value(self.store))
        while node:
            out.append(node)
            node = self.u32(node)
        return out

    def built(self, n: int) -> int:
        """A full extendable block of *n* bytes: a plain block extended."""
        p = self.alloc(4)
        self.mem.write(self.store, b"abcd", p)
        q = self.extend(p, 4, n - 4)
        assert q != p and self.capacity(q) == ((n + 3) & -4)
        return q


@pytest.mark.parametrize("request_size", range(65))
def test_no_block_alloc_hands_out_is_extendable(request_size: int) -> None:
    """A host builds every value it passes with the exported `alloc`, and
    `$extend` takes no block for extendable unless it set the flag; the
    header rounds the size to a word, so no request's size sets it."""
    rt = _Runtime()
    p = rt.alloc(request_size)
    assert not rt.extendable(p)
    assert header_size(rt.header(p)) == (request_size + 3) & -4


def test_repro_extending_a_plain_block_copies_exactly() -> None:
    rt = _Runtime()
    p = rt.alloc(7)
    rt.mem.write(rt.store, b"abcdefg", p)
    q = rt.extend(p, 7, 3)
    assert q != p and rt.extendable(q)
    assert rt.capacity(q) == 12 and rt.used(q) == 10
    assert rt.mem.read(rt.store, q, q + 7) == b"abcdefg"


def test_repro_the_newest_value_extends_in_place_and_once_only() -> None:
    """In place when the value's length is the used length and the room
    holds the extension; the used length then moves, so the same value
    extended a second time (an older version now) copies."""
    rt = _Runtime()
    p = rt.built(8)
    q = rt.extend(p, 8, 4)  # full: a new block with twice the room
    assert q != p and rt.capacity(q) == EXTEND_GROWTH * 12 and rt.used(q) == 12
    r = rt.extend(q, 12, 5)
    assert r == q and rt.used(q) == 17
    s = rt.extend(q, 12, 2)  # q's 12-byte value again: no longer the newest
    assert s != q and rt.used(q) == 17 and rt.capacity(s) == 16
    assert rt.mem.read(rt.store, s, s + 12) == rt.mem.read(rt.store, q, q + 12)


def test_repro_a_value_shorter_than_the_used_length_copies() -> None:
    rt = _Runtime()
    p = rt.extend(rt.built(8), 8, 0)
    p = rt.extend(p, 8, 4)  # full: a new block, used 12 of 24
    assert rt.used(p) == 12
    for n in (0, 4, 8, 11):
        assert rt.extend(p, n, 1) != p, n
    assert rt.used(p) == 12


def test_repro_no_room_copies_with_twice_the_room() -> None:
    rt = _Runtime()
    p = rt.extend(rt.built(8), 8, 0)
    cap = rt.capacity(p)
    used = rt.used(p)
    q = rt.extend(p, used, cap - used + 1)
    assert q != p and rt.used(q) == cap + 1
    assert rt.capacity(q) == (EXTEND_GROWTH * (cap + 1) + 3) & -4
    assert rt.used(p) == used


def test_repro_an_address_outside_the_heap_copies() -> None:
    """A literal's bytes are in the data segment, below the heap."""
    rt = _Runtime()
    q = rt.extend(16, 4, 4)
    assert q != 16 and rt.extendable(q)


def test_repro_the_spare_capacity_is_never_scanned() -> None:
    """The collector scans an extendable block to its used length: a word
    in its spare capacity naming another block keeps nothing alive."""
    rt = _Runtime()
    p = rt.extend(rt.built(8), 8, 4)
    assert rt.capacity(p) - rt.used(p) >= 4
    other = rt.alloc(16)
    rt.w32(p + rt.used(p), other)  # spare capacity
    rt.keep(p)
    rt.collect()
    assert other in rt.free_list()
    # Below the used length, the same word keeps it.
    rt2 = _Runtime()
    p2 = rt2.built(8)
    other2 = rt2.alloc(16)
    rt2.w32(p2 + 4, other2)
    rt2.keep(p2)
    rt2.collect()
    assert other2 not in rt2.free_list()
    assert rt2.extendable(p2) and rt2.used(p2) == 8


def test_repro_a_word_straddling_an_unaligned_used_length_is_never_scanned() -> None:
    """With 13 bytes used, the word at offset 12 holds one byte of the
    value and three of spare capacity: the scan reads only words wholly
    inside the used length, so that word, naming another block, keeps
    nothing alive.  A value's pointer is a whole word at a word offset,
    all of it below the used length, so no pointer a value holds is in
    such a word."""
    rt = _Runtime()
    p = rt.extend(rt.built(8), 8, 5)
    assert rt.used(p) == 13 and rt.capacity(p) >= 16
    other = rt.alloc(16)
    rt.w32(p + 12, other)
    rt.keep(p)
    rt.collect()
    assert other in rt.free_list()
    # The same word below an aligned used length keeps it.
    rt2 = _Runtime()
    p2 = rt2.extend(rt2.built(8), 8, 8)
    assert rt2.used(p2) == 16
    other2 = rt2.alloc(16)
    rt2.w32(p2 + 12, other2)
    rt2.keep(p2)
    rt2.collect()
    assert other2 not in rt2.free_list()


def _near_the_ceiling(room: int, k: int) -> tuple[_Runtime, int, int]:
    """A full 8-byte extendable block extended by *k* bytes with *room*
    bytes left between `$heap_ptr` and the heap's ceiling: the runtime,
    the result, and the bytes the cap oracle predicts `$alloc` is asked
    for (`tests/gc_cap_sequences.extend_request`)."""
    rt = _Runtime()
    p = rt.built(8)
    heap_start = int(rt.e["dbg_heap_start"].value(rt.store))
    top = HEAP_CEILING - room
    # Memory holds the heap to the ceiling and the mark bitmap's room for
    # it, so `$alloc` bumps without collecting.
    want = HEAP_CEILING + (HEAP_CEILING >> 5)
    rt.mem.grow(rt.store, (want - rt.mem.data_len(rt.store)) // 65536 + 1)
    rt.e["vera.heap_ptr"].set_value(rt.store, top)
    request = extend_request(rt.u32, (heap_start, top), p, 8, k)
    q = rt.extend(p, 8, k)
    assert not rt.trapped and q == top + 4, (q, top)
    assert rt.used(q) == 8 + k
    return rt, q, request


def test_repro_doubling_near_the_ceiling_when_the_grown_block_fits() -> None:
    """Spec §12.5.2: the doubled capacity is used exactly when the grown
    block, bumped from `$heap_ptr`, ends below the ceiling.  With 40
    bytes left, 9 bytes double to a capacity of 20, a span of 32."""
    rt, q, request = _near_the_ceiling(40, 1)
    assert rt.capacity(q) == 20 and request == 20 + EXTEND_TRAILER


def test_repro_doubling_near_the_ceiling_when_the_grown_block_does_not_fit() -> None:
    """With 32 bytes left, a span of 32 would end at the ceiling: the
    capacity is the exact one, 12."""
    rt, q, request = _near_the_ceiling(32, 1)
    assert rt.capacity(q) == 12 and request == 12 + EXTEND_TRAILER


def test_repro_doubling_near_the_ceiling_takes_no_slack_past_the_span() -> None:
    """With 40 bytes left, 12 bytes double to a capacity of 24, a span of
    32, which fits: the rule is the span itself, not a bound on it."""
    rt, q, request = _near_the_ceiling(40, 4)
    assert rt.capacity(q) == 24 and request == 24 + EXTEND_TRAILER


def test_the_grown_span_fits_an_i32() -> None:
    """`$extend` computes the grown capacity of the longest value it takes,
    and that capacity's span, in an i32: neither wraps."""
    from vera.codegen.assembly import _EXTEND_LIMIT, _SPAN_OVER_CAPACITY
    grown = (EXTEND_GROWTH * (_EXTEND_LIMIT - 1) + 3) // 4 * 4
    assert grown + _SPAN_OVER_CAPACITY < 2 ** 32


def test_repro_doubling_stops_short_of_the_request_limit() -> None:
    """Near the request limit the capacity is the exact one: twice
    `2^30` bytes would be a request past the limit, a trap."""
    rt = _Runtime()
    p = rt.built(8)
    k = ALLOC_REQUEST_LIMIT // 2 - 8
    q = rt.extend(p, 8, k)
    assert not rt.trapped
    assert rt.capacity(q) == 8 + k and rt.used(q) == 8 + k


def test_a_finished_runtime_frees_its_memory() -> None:
    """A callback that refers to its own store is never freed: the store
    holds it from outside Python, where the garbage collector cannot see."""
    store = weakref.ref(_Runtime().store)
    gc.collect()
    assert store() is None


def test_repro_an_extension_past_the_limit_traps() -> None:
    """The named trap, `heap_exhausted`, not a bare `unreachable`."""
    rt = _Runtime()
    p = rt.built(8)
    assert not rt.trapped
    with pytest.raises(wasmtime.Trap):
        rt.extend(p, 8, ALLOC_REQUEST_LIMIT - 16)
    assert rt.trapped == [TRAP_KINDS["heap_exhausted"].code]


# ---------------------------------------------------------------------------
# A left operand extended inside its own call's right operand
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("name", ["string", "ints"])
def test_repro_the_left_operand_extended_by_its_own_right_operand(
        name: str, tmp_path: Path) -> None:
    """``f(x, f(x, e))``, with ``x`` the newest value of a block with room:
    the inner call extends ``x`` in place, so when the outer call runs,
    ``x``'s length is no longer the used length and the outer call
    copies.  The result is ``x`` twice and ``e``, and ``x`` still reads as
    its own bytes."""
    kind = KINDS[name]
    prog = Program(kind, random.Random(0))
    first, pieces = (("ab", ["cd", "e"]) if kind.is_string else ([1, 2], [3, 4]))
    prog.bind(kind.value_literal(first), first)
    for piece in pieces:  # a full block, then a doubled one: room to spare
        prog.bind(prog.append_expr(prog.at(len(prog.values) - 1), piece),
                  kind.extend(prog.values[-1], piece))
    x = len(prog.values) - 1
    extra = "!" if kind.is_string else 9
    inner = prog.append_expr(prog.at(x), extra)
    prog.bind(prog.concat_expr(prog.at(x), inner),
              prog.values[x] + kind.extend(prog.values[x], extra))
    # ``x`` extended again: a copy, which leaves the nested result whole.
    again = "?" if kind.is_string else 7
    prog.bind(prog.append_expr(prog.at(x), again), kind.extend(prog.values[x], again))
    _run_cell(prog, False, tmp_path, HAS_EXNREF)
    _run_cell(prog, True, tmp_path, HAS_EXNREF)


# ---------------------------------------------------------------------------
# Every run of bytes copied unchanged goes through `$copy`
# ---------------------------------------------------------------------------

#: A built-in that copies a run of bytes unchanged, in a program returning
#: an `Int`, and the bytes it copies.  Literals are in the data segment and
#: an array literal is built by stores, so the built-in's are the only
#: bytes the program copies.
COPIES = {
    "string_repeat": ('string_length(string_repeat("abc", 5))', 15),
    # The fill is one character (#509): copied once and then doubled, 1 + 1
    # + 2 + 1 bytes, beside the text's 2, as the three-byte fill's were.
    "string_pad_start": ('string_length(string_pad_start("ab", 7, "x"))', 7),
    "string_pad_end": ('string_length(string_pad_end("ab", 7, "x"))', 7),
    "string_replace": ('string_length(string_replace("a-bc-d", "-", "+"))', 6),
    "string_slice": ('string_length(string_slice("abcdef", 1, 4))', 3),
    # The library's `string_chars` (#509): each `string_slice` copies its
    # character (3 bytes), and the array it builds by `array_append` moves
    # its one element (8 bytes) once, when it first grows; 3 at 0282b860,
    # when an emitter copied the three bytes alone.
    "string_chars": ('array_length(string_chars("abc"))', 11),
    "array_sort_by": (
        "array_sort_by([3, 1, 2], fn(@Int, @Int -> @Ordering) effects(pure) "
        "{ if @Int.1 < @Int.0 then { Less } else { Greater } })[0]", 24),
}


def _memory_copies(root: Path) -> list[str]:
    """Where the emitters of the `vera` package at *root* write
    `memory.copy`."""
    return [
        f"{path.relative_to(root).as_posix()}:{n}"
        for path in sorted(codegen_sources(root))
        if path.name != "wasi.py"
        for n, line in enumerate(emitter_source(path, root).splitlines(), 1)
        if "memory.copy" in line.split("#")[0]
    ]


def test_the_module_holds_one_memory_copy() -> None:
    """The emitters write `memory.copy` once, in `$copy`: a copy written
    any other way with that instruction would not be counted.  (A copy
    written as a loop of loads and stores cannot be told by its text from
    the reversals, the encoders' table lookups and a sort's moves, which
    have the same shape, so `COPIES` holds the built-ins that copy by
    their counts instead.)  The WASI adapter is a module of its own."""
    sites = _memory_copies(Path(__file__).resolve().parent.parent / "vera")
    assert len(sites) == 1 and sites[0].startswith("codegen/assembly.py:"), sites


def test_a_second_memory_copy_is_seen_wherever_it_is_written(
        tmp_path: Path) -> None:
    """Each module of the layer with a copy added to its end, the one that
    holds the local-reuse reader's table (#2046) among them."""
    root = Path(__file__).resolve().parent.parent / "vera"
    planted = ["def _planted():", '    return ["memory.copy"]', ""]
    expected = _memory_copies(root)
    for path in codegen_sources(root):
        rel = path.relative_to(root)
        text = path.read_text(encoding="utf-8").rstrip("\n")
        copy = tmp_path / rel
        copy.parent.mkdir(exist_ok=True)
        copy.write_text("\n".join([text, *planted]), encoding="utf-8")
        if path.name != "wasi.py":
            expected.append(f"{rel.as_posix()}:{text.count(chr(10)) + 3}")
    assert "wasm/local_reuse.py" in {at.split(":")[0] for at in expected}
    assert sorted(_memory_copies(tmp_path)) == sorted(expected)


@pytest.mark.parametrize("builtin", sorted(COPIES))
def test_repro_every_run_copied_unchanged_is_counted(builtin: str) -> None:
    """`copied_bytes` counts every byte `$copy` copies, and every built-in
    that copies a run of bytes unchanged copies it through `$copy`."""
    expr, copied = COPIES[builtin]
    source = ("public fn main(-> @Int)\n  requires(true)\n  ensures(true)\n"
              f"  effects(pure)\n{{ {expr} }}\n")
    from vera.codegen.api import execute
    work = execute(_compile(source), "main").work
    assert work["copied_bytes"] == copied, (builtin, work)


# ---------------------------------------------------------------------------
# Red-first: the work done while a value is built by n appends
# ---------------------------------------------------------------------------

#: The programs of `tests/test_gc_heap_growth_1731.py` that build a value
#: by appends to its newest version: a `String` from n pieces, and an
#: `Array<Int>` and an `Array<String>` from n elements.  Their collector
#: work per allocated byte is held there; their allocated and copied bytes
#: here.
APPENDS = ("string_appends", "int_array_appends", "string_array_appends")

#: How much more work the larger size may do than the smaller: linear is
#: FACTOR, quadratic FACTOR squared.  Measured: 8.0 to 8.4 (allocated and
#: copied bytes); 63.6 to 63.9 allocated bytes before `$extend`.
WORK_GROWTH = 2 * FACTOR


@pytest.mark.parametrize("program", APPENDS)
def test_repro_building_by_appends_allocates_and_copies_linear_bytes(program: str) -> None:
    """Eight times the appends allocate and copy at most sixteen times the
    bytes (the work counters `alloc_bytes` and `copied_bytes`), and the
    collector walks and marks at most GC_PER_ALLOC bytes for each byte
    allocated."""
    small = _run(program, SIZES[program])
    large = _run(program, SIZES[program] * FACTOR)
    for counter in ("alloc_bytes", "copied_bytes"):
        assert small[counter] > 0, (program, counter, small)
        growth = large[counter] / small[counter]
        assert growth <= WORK_GROWTH, (program, counter, growth, small, large)
    assert _collector_per_alloc(large) <= GC_PER_ALLOC, (program, large)
