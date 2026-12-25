"""#1502: the size of a built-in's result is computed in one place, in 64 bits.

The class: a built-in that allocates its result worked out the byte size
itself, in 32-bit arithmetic (`len * size`, `len_a + len_b`, a count summed
over a loop), so a size of 2^32 or more was reduced modulo 2^32.  `$alloc`
then handed out a block smaller than the elements the built-in went on to
write, the writes ran over the heap above it, and the run stopped at the end
of memory with an unnamed out-of-bounds trap, `vera verify` clean.
`string_chars(string_repeat("a", 536870913))` asked for 8 bytes for
536,870,913 eight-byte elements.  Where the elements can share a block
(`array_flatten`'s inner arrays, `string_join`'s strings) or a product of
two lengths is the size (`string_replace`), the wrap needs a few megabytes.

The rule: every built-in sizes its result through `$alloc_n(count, size)`
(`vera/codegen/assembly.py`), which forms the product in i64 and hands
`$alloc` any request of 2^31 bytes or more as exactly 2^31, which `$alloc`
refuses as `heap_exhausted` (spec §12.5.2).  A count that is a sum of
lengths is summed in i64 (`vera.wasm.helpers.widen_count`).  A result too
large for the heap stops with the allocator's own named trap, never with an
out-of-bounds access.

The instrument:

- run cells: every element size class crossed with the producers whose
  count a program can drive past 2^32 / size within a few megabytes (by
  sharing), at 2^32 / size - 1, exactly, and + 1; each stops with
  `heap_exhausted`;
- structural cells: every built-in the registry says returns an `Array` or
  a `String`, at each element size class, compiled, its module scanned: no
  `call $alloc` takes a size formed by 32-bit arithmetic;
- the scan over the corpus's modules, and a planted site it catches;
- `$alloc_n` itself, called directly, with the work counters read back;
- the producers that need half a gibibyte or more, in the stress lane.
"""

from __future__ import annotations

import functools
import os
import re
import struct
from collections.abc import Iterator
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path

import pytest
import wasmtime

from tests import pipeline
from tests.corpus_helpers import parseable
from tests.gc_cap_sequences import HEAP_EXHAUSTED, PAGE, harness_source
from vera.builtins import BUILTINS
from vera.codegen import assembly
from vera.heap_layout import ALLOC_REQUEST_LIMIT, header_size
from vera.runtime import runtime_export
from vera.types import AdtType, FunctionType, PrimitiveType, Type, TypeVar

pytestmark = pytest.mark.matrix(decides=[
    "vera/codegen/assembly.py",
    "vera/codegen/wasi.py",
    "vera/wasm/helpers.py",
    "vera/wasm/calls_arrays.py",
    "vera/wasm/calls_strings.py",
    "vera/wasm/calls_encoding.py",
    "vera/wasm/hamt.py",
])

ROOT = Path(__file__).resolve().parent.parent
FILE = "checked_sizes.vera"
SPAN = 2 ** 32

_PURE = "  requires(true)\n  ensures(true)\n  effects(pure)\n"


def _fn(signature: str, body: str) -> str:
    return f"public fn {signature}\n{_PURE}{{\n  {body}\n}}\n"


def _trap_kind(source: str, fn: str, args: list[int] | None = None) -> str | None:
    """The trap kind the call ends in, or None when it returns."""
    ran = pipeline.run(source, fn, args, file=FILE)
    assert ran.compiled is None or ran.compiled.ok, ran.compiled
    return None if ran.trap is None else ran.trap.kind


def _value(source: str, fn: str, args: list[int] | None = None) -> object:
    ran = pipeline.run(source, fn, args, file=FILE)
    assert ran.trap is None, ran.trap
    return ran.value


# =====================================================================
# The repros: a few megabytes each, red on main as out-of-bounds accesses
# =====================================================================

# 65,536 "a"s, each replaced by 65,537 "b"s: 2^32 + 65,536 bytes, which
# was reduced to 65,536.
_REPLACE = _fn("replace_wrap(@Unit -> @Int)", (
    'string_length(string_replace(string_repeat("a", 65536), "a", '
    'string_repeat("b", 65537)))'))

# 65,537 empty strings joined by 65,536 "x"s: 2^32 bytes, which was 0.
_JOIN = _fn("join_wrap(@Unit -> @Int)", (
    'let @Array<String> = array_map(array_range(0, 65537), '
    'fn(@Int -> @String) effects(pure) { "" });\n'
    '  string_length(string_join(@Array<String>.0, string_repeat("x", 65536)))'))

# 8,193 views of one 65,536-element `Array<Int>`: 2^29 + 2^16 elements of
# 8 bytes, which was 2^19 bytes.
_FLATTEN = _fn("flatten_wrap(@Unit -> @Int)", (
    'let @Array<Int> = array_range(0, 65536);\n'
    '  let @Array<Array<Int>> = array_map(array_range(0, 8193), '
    'fn(@Int -> @Array<Int>) effects(pure) { @Array<Int>.0 });\n'
    '  array_length(array_flatten(@Array<Array<Int>>.0))'))


def test_repro_string_replace_past_2_32_bytes_is_heap_exhausted() -> None:
    assert _trap_kind(_REPLACE, "replace_wrap") == "heap_exhausted"


def test_repro_string_join_of_shared_strings_past_2_32_is_heap_exhausted() -> None:
    assert _trap_kind(_JOIN, "join_wrap") == "heap_exhausted"


def test_repro_array_flatten_of_shared_arrays_past_2_32_is_heap_exhausted() -> None:
    assert _trap_kind(_FLATTEN, "flatten_wrap") == "heap_exhausted"


# --- Controls beside them: what fits is exact, and a size between 2^31 and
# 2^32 stopped with `heap_exhausted` before and after -----------------------

_CONTROLS = "".join([
    _fn("replace_small(@Unit -> @String)",
        'string_replace("abcab", "ab", "xyz")'),
    _fn("replace_empty_needle(@Unit -> @String)",
        'string_replace("abc", "", "xyz")'),
    _fn("join_small(@Unit -> @String)",
        'string_join(["a", "", "bc"], "--")'),
    _fn("join_none(@Unit -> @String)",
        'string_join(array_filter(["a"], fn(@String -> @Bool) effects(pure) '
        '{ false }), "--")'),
    _fn("flatten_small(@Unit -> @Int)",
        'let @Array<Int> = [1, 2, 3];\n'
        '  let @Array<Int> = array_flatten([@Array<Int>.0, [], @Array<Int>.0]);\n'
        '  array_length(@Array<Int>.0) * 100 + @Array<Int>.0[4]'),
    _fn("url_encode_small(@Unit -> @String)", 'url_encode("a b/c")'),
    _fn("url_join_small(@Unit -> @String)",
        'url_join(UrlParts("https", "h", "/p", "q=1", "f"))'),
    _fn("base64_small(@Unit -> @String)", 'base64_encode("hello")'),
    _fn("concat_small(@Unit -> @String)", 'string_concat("ab", "cde")'),
    _fn("append_small(@Unit -> @Int)",
        'let @Array<Int> = array_append(array_concat([1], [2, 3]), 4);\n'
        '  array_length(@Array<Int>.0) * 10 + @Array<Int>.0[3]'),
    # 32,769 views of 65,536 bytes: 2^31 + 2^16 bytes, past the limit
    # without passing 2^32, so `$alloc`'s own bit-31 test refused it on main
    _fn("join_past_2_31(@Unit -> @Int)",
        'let @String = string_repeat("x", 65536);\n'
        '  let @Array<String> = array_map(array_range(0, 32769), '
        'fn(@Int -> @String) effects(pure) { @String.0 });\n'
        '  string_length(string_join(@Array<String>.0, ""))'),
])


@pytest.mark.parametrize(("fn", "expected"), [
    ("replace_small", "xyzcxyz"),
    ("replace_empty_needle", "abc"),
    ("join_small", "a----bc"),
    ("join_none", ""),
    ("flatten_small", 602),
    ("url_encode_small", "a%20b%2Fc"),
    ("url_join_small", "https://h/p?q=1#f"),
    ("base64_small", "aGVsbG8="),
    ("concat_small", "abcde"),
    ("append_small", 44),
])
def test_control_a_result_that_fits_is_exact(fn: str, expected: object) -> None:
    assert _value(_CONTROLS, fn) == expected


def test_control_a_size_past_2_31_below_2_32_is_heap_exhausted() -> None:
    assert _trap_kind(_CONTROLS, "join_past_2_31") == "heap_exhausted"


# =====================================================================
# Run cells: element size class x producer x count around 2^32 / size
# =====================================================================

#: The element types, by size class (`_element_mem_size`): one byte, a
#: four-byte pointer (a data type, and one shaped like a tuple), an
#: eight-byte scalar, and an eight-byte pair.  The second item makes a
#: 65,536-element `Array<T>` of it; the third is its size.
_DATA = ("private data Box { Box(Int) }\n"
         "private data Duo { Duo(Int, Bool) }\n")
_INNER = 65536
ELEMENTS: dict[str, tuple[str, int]] = {
    "Byte": (f'string_to_bytes(string_repeat("a", {_INNER}))', 1),
    "Bool": (f'array_map(string_to_bytes(string_repeat("a", {_INNER})), '
             'fn(@Byte -> @Bool) effects(pure) { true })', 1),
    "Box": (f'array_map(array_range(0, {_INNER}), '
            'fn(@Int -> @Box) effects(pure) { Box(@Int.0) })', 4),
    "Duo": (f'array_map(array_range(0, {_INNER}), '
            'fn(@Int -> @Duo) effects(pure) { Duo(@Int.0, true) })', 4),
    "Int": (f'array_range(0, {_INNER})', 8),
    "String": (f'array_map(array_range(0, {_INNER}), '
               'fn(@Int -> @String) effects(pure) { "s" })', 8),
    "Array<Int>": (f'array_map(array_range(0, {_INNER}), '
                   'fn(@Int -> @Array<Int>) effects(pure) { [1] })', 8),
}
OFFSETS = (-1, 0, 1)


def _flatten_cell(elem: str) -> str:
    """`array_flatten` of k views of one 65,536-element array and a slice
    of it of length r: k * 65,536 + r elements."""
    make, _ = ELEMENTS[elem]
    return _DATA + _fn("cell(@Int, @Int -> @Int)", (
        f"let @Array<{elem}> = {make};\n"
        f"  let @Array<Array<{elem}>> = array_append(array_map("
        f"array_range(0, @Int.1), fn(@Int -> @Array<{elem}>) effects(pure) "
        f"{{ @Array<{elem}>.0 }}), array_slice(@Array<{elem}>.0, 0, @Int.0));\n"
        f"  array_length(array_flatten(@Array<Array<{elem}>>.0))"))


@pytest.mark.parametrize("offset", OFFSETS)
@pytest.mark.parametrize("elem", list(ELEMENTS))
def test_flatten_past_2_32_bytes_is_heap_exhausted(elem: str, offset: int) -> None:
    count = SPAN // ELEMENTS[elem][1] + offset
    views, rest = divmod(count, _INNER)
    assert _trap_kind(_flatten_cell(elem), "cell", [views, rest]) == "heap_exhausted"


_JOIN_CELL = _fn("cell(@Int, @Nat -> @Int)", (
    f'let @String = string_repeat("a", {_INNER});\n'
    "  let @Array<String> = array_append(array_map(array_range(0, @Int.0), "
    "fn(@Int -> @String) effects(pure) { @String.0 }), "
    'string_repeat("b", @Nat.0));\n'
    '  string_length(string_join(@Array<String>.0, ""))'))

_REPLACE_CELL = _fn("cell(@Nat, @Nat -> @Int)", (
    'string_length(string_replace(string_repeat("a", @Nat.1), "a", '
    'string_repeat("b", @Nat.0)))'))

#: `m * r` for each offset: 65,535 * 65,537 = 2^32 - 1, 2^16 * 2^16 = 2^32,
#: 641 * 6,700,417 = 2^32 + 1.
_FACTORS = {-1: (65535, 65537), 0: (65536, 65536), 1: (641, 6700417)}


@pytest.mark.parametrize("offset", OFFSETS)
def test_join_past_2_32_bytes_is_heap_exhausted(offset: int) -> None:
    views, rest = divmod(SPAN + offset, _INNER)
    assert _trap_kind(_JOIN_CELL, "cell", [views, rest]) == "heap_exhausted"


@pytest.mark.parametrize("offset", OFFSETS)
def test_replace_past_2_32_bytes_is_heap_exhausted(offset: int) -> None:
    m, r = _FACTORS[offset]
    assert m * r == SPAN + offset
    assert _trap_kind(_REPLACE_CELL, "cell", [m, r]) == "heap_exhausted"


# =====================================================================
# The scan: no `call $alloc` takes a size formed by 32-bit arithmetic
# =====================================================================

#: The instructions a size the module multiplied or added itself ends in.
_ARITHMETIC = frozenset({"i32.mul", "i32.add", "i32.shl"})
_ALLOC_CALL = re.compile(r"^(?:return_)?call \$alloc$")


def _bodies(wat: str) -> Iterator[tuple[str, list[str]]]:
    """Each function of *wat*, by name, as its instructions, one a line
    (comments and blank lines dropped)."""
    for chunk in wat.split("\n  (func ")[1:]:
        header, *rest = chunk.splitlines()
        body: list[str] = []
        for line in rest:
            if line == "  )":
                break
            text = line.split(";;", 1)[0].strip()
            if text:
                body.append(text)
        yield header.split(None, 1)[0], body


def _producer(body: list[str], at: int) -> str:
    """The instruction that made the value `body[at]` reads: through a
    `local.get` to the instruction before that local's last write."""
    prev = body[at - 1] if at else ""
    if prev.startswith("local.get "):
        name = prev.split()[1]
        for j in range(at - 2, -1, -1):
            if body[j] in (f"local.set {name}", f"local.tee {name}"):
                return body[j - 1] if j else ""
    return prev


def unrouted_sizes(wat: str) -> list[tuple[str, str]]:
    """Every `call $alloc` whose size the function multiplied or added in
    32 bits, by function, with the instruction that formed it."""
    found = []
    for name, body in _bodies(wat):
        for i, line in enumerate(body):
            if _ALLOC_CALL.match(line):
                op = _producer(body, i)
                if op.split(None, 1)[0] in _ARITHMETIC:
                    found.append((name, op))
    return found


def test_the_scan_finds_a_planted_site() -> None:
    """A size multiplied in 32 bits before `call $alloc`, directly and
    through a local, is found; a constant, a length and `$alloc_n`'s own
    hand-off are not."""
    planted = (
        "(module\n"
        "  (func $direct (param $n i32) (result i32)\n"
        "    local.get $n\n    i32.const 8\n    i32.mul\n    call $alloc\n  )\n"
        "  (func $through (param $n i32) (result i32)\n"
        "    (local $b i32)\n"
        "    local.get $n\n    local.get $n\n    i32.add\n    local.set $b\n"
        "    i32.const 4\n    drop\n    local.get $b\n    call $alloc\n  )\n"
        "  (func $fine (param $n i32) (result i32)\n"
        "    i32.const 16\n    call $alloc\n    drop\n"
        "    local.get $n\n    call $alloc\n  )\n"
        ")\n")
    assert unrouted_sizes(planted) == [("$direct", "i32.mul"), ("$through", "i32.add")]
    every = pipeline.compile(_FLATTEN, file=FILE).wat
    assert "call $alloc_n" in every
    assert unrouted_sizes(every) == []


def test_the_scan_finds_a_producer_that_bypasses_the_routine(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The array built-ins forming their old 32-bit product: the scan
    finds it, and the flatten repro is an out-of-bounds access again."""
    from vera.wasm import calls_arrays

    def old(count: list[str], size: list[str] | int) -> list[str]:
        return [*count, "i32.wrap_i64", f"i32.const {size}", "i32.mul",
                "call $alloc"]

    monkeypatch.setattr(calls_arrays, "alloc_elements", old)
    wat = pipeline.compile(_FLATTEN, file=FILE).wat
    assert [op for _, op in unrouted_sizes(wat)] and all(
        op == "i32.mul" for _, op in unrouted_sizes(wat))
    assert _trap_kind(_FLATTEN, "flatten_wrap") == "out_of_bounds"


def _corpus() -> list[Path]:
    return parseable(sorted((ROOT / "examples").glob("*.vera"))
                     + sorted((ROOT / "tests" / "conformance").glob("*.vera")))


def test_no_corpus_module_sizes_an_allocation_in_32_bits() -> None:
    from tests.test_persistent_map_set_1676 import _every_operation_program

    found: dict[str, list[tuple[str, str]]] = {}
    compiled = 0
    for path in _corpus():
        result = pipeline.compile(path, file=str(path))
        if result.ok:
            compiled += 1
            if hits := unrouted_sizes(result.wat):
                found[path.name] = hits
    assert compiled > 100
    every_map_op = pipeline.compile(_every_operation_program(), file=FILE).wat
    if hits := unrouted_sizes(every_map_op):
        found["every map and set operation"] = hits
    assert found == {}


# --- Structural cells: every registry producer, at every size class -------

#: The value types a type variable is read at: one per size class, as
#: `ELEMENTS` has them.
STRUCTURAL_TYPES: dict[str, Type] = {
    "Byte": PrimitiveType("Byte"),
    "Bool": PrimitiveType("Bool"),
    "Box": AdtType("Box", ()),
    "Int": PrimitiveType("Int"),
    "String": PrimitiveType("String"),
    "Array<Int>": AdtType("Array", (PrimitiveType("Int"),)),
}


def _is_producer(ret: Type) -> bool:
    return (isinstance(ret, AdtType) and ret.name == "Array") or ret == PrimitiveType("String")


PRODUCERS = sorted(name for name, spec in BUILTINS.items()
                   if _is_producer(spec.signature.ret))


def _spell(ty: Type, subst: dict[str, Type]) -> str:
    if isinstance(ty, TypeVar):
        return _spell(subst[ty.name], subst)
    if isinstance(ty, PrimitiveType):
        return ty.name
    if isinstance(ty, AdtType):
        if not ty.type_args:
            return ty.name
        return f"{ty.name}<{', '.join(_spell(a, subst) for a in ty.type_args)}>"
    raise AssertionError(f"no spelling for {ty!r}")


def _structural_program(name: str, class_name: str) -> str | None:
    """A function taking each of *name*'s argument types as a parameter
    (its type variables read at *class_name*) and returning the call, or
    None for a monomorphic built-in at any class but the first."""
    sig = BUILTINS[name].signature
    if not sig.forall and class_name != next(iter(STRUCTURAL_TYPES)):
        return None
    subst = {v: STRUCTURAL_TYPES[class_name] for v in (sig.forall or ())}
    if name == "map_values":
        # The result holds the values, and a key is one of few types (E135).
        subst["K"] = PrimitiveType("Int")
    value_params: list[str] = []
    for p in sig.params:
        if isinstance(p, FunctionType):
            value_params.append(_spell(p.return_type, subst))
        else:
            value_params.append(_spell(p, subst))
    # Slot indices: the last parameter of a type is its `.0`.
    seen: dict[str, int] = {}
    slots: list[str] = []
    for spelled in reversed(value_params):
        slots.append(f"@{spelled}.{seen.get(spelled, 0)}")
        seen[spelled] = seen.get(spelled, 0) + 1
    slots.reverse()
    args: list[str] = []
    for p, slot in zip(sig.params, slots):
        if isinstance(p, FunctionType):
            binders = ", ".join(f"@{_spell(q, subst)}" for q in p.params)
            ret = _spell(p.return_type, subst)
            body = {"Bool": "true", "Ordering": "Less"}.get(ret, f"@{ret}.0")
            args.append(f"fn({binders} -> @{ret}) effects(pure) {{ {body} }}")
        else:
            args.append(slot)
    ret = _spell(sig.ret, subst)
    return _DATA + _fn(f"cell({', '.join('@' + t for t in value_params)} -> @{ret})",
                       f"{name}({', '.join(args)})")


def _refused(name: str, class_name: str) -> bool:
    """A cell the checker refuses as a program (E135): a `Map`'s key and a
    `Set`'s element are a primitive (spec §9.4.3, #1732), and a `Map`'s
    value is no `Array`."""
    if name in ("map_keys", "set_to_array"):
        return class_name in ("Box", "Array<Int>")
    return name == "map_values" and class_name == "Array<Int>"


@pytest.mark.parametrize("class_name", list(STRUCTURAL_TYPES))
@pytest.mark.parametrize("name", PRODUCERS)
def test_every_producer_sizes_its_result_through_the_routine(
    name: str, class_name: str,
) -> None:
    source = _structural_program(name, class_name)
    if source is None:
        return  # a monomorphic built-in has one cell, at the first class
    compiled = pipeline.compile(source, file=FILE)
    if _refused(name, class_name):
        assert {e.error_code for e in compiled.errors} == {"E135"}
        return
    assert compiled.ok, (source, compiled.errors)
    assert unrouted_sizes(compiled.wat) == []


def test_every_producer_is_a_registry_producer() -> None:
    """The cells cover what the registry lists, and the registry lists
    the producers the survey found."""
    for name in ("array_map", "array_flatten", "string_chars", "string_join",
                 "string_replace", "url_encode", "url_join", "map_keys"):
        assert name in PRODUCERS


# =====================================================================
# `$alloc_n` itself, called directly, with the work counters read back
# =====================================================================


@dataclass
class _Probe:
    trap: int | None
    calls: int
    header_size: int | None


@contextmanager
def _counters() -> Iterator[None]:
    saved = os.environ.get("VERA_WORK_COUNTERS")
    os.environ["VERA_WORK_COUNTERS"] = "1"
    try:
        yield
    finally:
        if saved is None:
            os.environ.pop("VERA_WORK_COUNTERS", None)
        else:
            os.environ["VERA_WORK_COUNTERS"] = saved


#: `$alloc_n` as `vera/codegen/assembly.py` writes it, read when this file
#: is imported, before any test can patch it.
_AS_WRITTEN = assembly._ALLOC_N


@dataclass(frozen=True)
class _Compiled:
    wat: str
    engine: wasmtime.Engine
    module: wasmtime.Module


def _compile_probe() -> _Compiled:
    """The module of a program that allocates, with the work counters,
    compiled from whatever `assembly._ALLOC_N` holds now."""
    with _counters():
        wat = pipeline.compile(harness_source(0), file=FILE).wat
    config = wasmtime.Config()
    config.wasm_exceptions = True
    engine = wasmtime.Engine(config)
    return _Compiled(wat, engine, wasmtime.Module(engine, wat))


_probe_module = functools.cache(_compile_probe)


def _baseline() -> _Compiled:
    """The probe module, shown to hold `$alloc_n` exactly as written.  The
    cache is filled by whichever test asks first, so a mutant test that
    patched the routine before asking would otherwise compare the mutant
    with itself."""
    compiled = _probe_module()
    assert _AS_WRITTEN in compiled.wat, "the baseline holds a mutated $alloc_n"
    return compiled


def _probe(count: int, size: int, compiled: _Compiled | None = None) -> _Probe:
    """`$alloc_n(count, size)` on a fresh instance whose memory may grow by
    one page: what it trapped with, how many requests reached `$alloc`'s
    count (made after its bit-31 refusal, before it looks for room), and
    the block's header size when it returned.  *count* is read as
    unsigned, as `$alloc_n` reads it.  Without *compiled*, the baseline."""
    compiled = compiled or _baseline()
    engine, module = compiled.engine, compiled.module
    count = count - 2 ** 64 if count >= 2 ** 63 else count  # wasmtime: signed
    size = size - 2 ** 32 if size >= 2 ** 31 else size
    store = wasmtime.Store(engine)
    linker = wasmtime.Linker(engine)
    signals: list[int] = []
    linker.define_func(
        "vera", "trap", wasmtime.FuncType([wasmtime.ValType.i32()] * 3, []),
        lambda code, _ptr, _len: signals.append(code))
    exports = linker.instantiate(store, module).exports(store)
    memory = exports[runtime_export("memory")]
    store.set_limits(memory_size=memory.data_len(store) + PAGE)
    calls = exports[runtime_export("work.alloc_calls")]
    try:
        ptr = exports[runtime_export("alloc_n")](store, count, size)
    except wasmtime.Trap:
        return _Probe(signals[0] if signals else None, calls.value(store), None)
    header = struct.unpack("<I", memory.read(store, ptr - 4, ptr))[0]
    return _Probe(None, calls.value(store), header_size(header))


@pytest.mark.parametrize(("count", "size", "expected"), [
    # Small products are exact, and a zero size asks for nothing.
    (3, 8, _Probe(None, 1, 24)),
    (12, 1, _Probe(None, 1, 12)),
    (0, 8, _Probe(None, 1, 0)),
    (2 ** 40, 0, _Probe(None, 1, 0)),
    # Below the limit: handed to `$alloc`, which counts it and finds no room.
    (ALLOC_REQUEST_LIMIT - 1, 1, _Probe(HEAP_EXHAUSTED, 1, None)),
    (ALLOC_REQUEST_LIMIT // 8 - 1, 8, _Probe(HEAP_EXHAUSTED, 1, None)),
    # At or past it: refused by `$alloc`'s bit-31 test, before its count.
    (ALLOC_REQUEST_LIMIT, 1, _Probe(HEAP_EXHAUSTED, 0, None)),
    (ALLOC_REQUEST_LIMIT // 8, 8, _Probe(HEAP_EXHAUSTED, 0, None)),
    (SPAN // 8, 8, _Probe(HEAP_EXHAUSTED, 0, None)),
    (SPAN // 8 + 1, 8, _Probe(HEAP_EXHAUSTED, 0, None)),
    (SPAN // 4, 4, _Probe(HEAP_EXHAUSTED, 0, None)),
    (SPAN, 1, _Probe(HEAP_EXHAUSTED, 0, None)),
    (2 ** 63, 8, _Probe(HEAP_EXHAUSTED, 0, None)),
    (2 ** 64 - 1, 1, _Probe(HEAP_EXHAUSTED, 0, None)),
    (3, 2 ** 32 - 1, _Probe(HEAP_EXHAUSTED, 0, None)),
])
def test_repro_the_routine_refuses_exactly_what_cannot_fit(
    count: int, size: int, expected: _Probe,
) -> None:
    assert _probe(count, size) == expected


# --- Mutants of the routine: each is caught by a probe above ---------------

_LIMIT = f"i64.const {ALLOC_REQUEST_LIMIT:#x}\n    i64.lt_u"


def _mutant(monkeypatch: pytest.MonkeyPatch, old: str, new: str,
            nth: int) -> _Compiled:
    """The probe module with the *nth* occurrence of *old* in `$alloc_n`
    replaced by *new*.  The baseline is compiled first, from the routine
    as written, so the result of a mutant test does not depend on which
    test filled the cache."""
    _baseline()
    text = _AS_WRITTEN
    at = -1
    for _ in range(nth + 1):
        at = text.index(old, at + 1)
    mutated = text[:at] + new + text[at + len(old):]
    monkeypatch.setattr(assembly, "_ALLOC_N", mutated)
    compiled = _compile_probe()
    assert mutated in compiled.wat and _AS_WRITTEN not in compiled.wat
    return compiled


@pytest.mark.parametrize("nth", [0, 1], ids=["count", "request"])
def test_mutant_a_limit_one_lower_is_caught(
    monkeypatch: pytest.MonkeyPatch, nth: int,
) -> None:
    """The largest request that fits (2^31 - 1 bytes, in either
    comparison) would be refused before `$alloc` counted it."""
    lower = f"i64.const {ALLOC_REQUEST_LIMIT - 1:#x}\n    i64.lt_u"
    mutant = _mutant(monkeypatch, _LIMIT, lower, nth)
    assert _probe(ALLOC_REQUEST_LIMIT - 1, 1) == _Probe(HEAP_EXHAUSTED, 1, None)
    assert _probe(ALLOC_REQUEST_LIMIT - 1, 1, mutant) == _Probe(HEAP_EXHAUSTED, 0, None)


@pytest.mark.parametrize("nth", [0, 1], ids=["count", "request"])
def test_mutant_a_limit_one_higher_hands_alloc_the_same_request(
    monkeypatch: pytest.MonkeyPatch, nth: int,
) -> None:
    """Equivalent, and why: the one request it lets through unclamped is
    2^31 itself, whose narrowing is the clamp value, so `$alloc`'s bit-31
    test refuses both.  The boundary's other side is `$alloc`'s own."""
    higher = f"i64.const {ALLOC_REQUEST_LIMIT + 1:#x}\n    i64.lt_u"
    mutant = _mutant(monkeypatch, _LIMIT, higher, nth)
    for count, size in ((ALLOC_REQUEST_LIMIT, 1), (ALLOC_REQUEST_LIMIT + 1, 1),
                        (ALLOC_REQUEST_LIMIT - 1, 1), (SPAN // 8, 8)):
        assert _probe(count, size, mutant) == _probe(count, size)


def test_mutant_a_32_bit_product_is_caught(monkeypatch: pytest.MonkeyPatch) -> None:
    """The product formed in 32 bits: 2^29 eight-byte elements ask for 0."""
    mutant = _mutant(
        monkeypatch,
        "local.get $count\n      local.get $size\n      i64.extend_i32_u\n      i64.mul",
        "local.get $count\n      i32.wrap_i64\n      local.get $size\n"
        "      i32.mul\n      i64.extend_i32_u", 0)
    assert _probe(SPAN // 8, 8) == _Probe(HEAP_EXHAUSTED, 0, None)
    assert _probe(SPAN // 8, 8, mutant) == _Probe(None, 1, 0)


# =====================================================================
# The Python host's own requests
# =====================================================================


def test_repro_the_python_host_never_reduces_a_size_modulo_2_32(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A host size of 2^32 or more reaches `$alloc` with bit 31 set (which
    it refuses), never as its remainder: wasmtime passes a Python int to an
    i32 parameter modulo 2^32."""
    from vera.runtime import heap

    engine = wasmtime.Engine()
    store = wasmtime.Store(engine)
    module = wasmtime.Module(engine, (
        '(module (func (export "echo") (param i32) (result i32) local.get 0))'))
    echo = wasmtime.Instance(store, module, []).exports(store)["echo"]
    monkeypatch.setattr(heap, "runtime_item", lambda _caller, _name: echo)
    assert heap._call_alloc(store, 24) == 24
    for size in (SPAN - 1, SPAN, SPAN + 8, 2 ** 40):
        assert heap._call_alloc(store, size) & ALLOC_REQUEST_LIMIT, size


# =====================================================================
# The producers whose wrap needs half a gibibyte or more: the stress lane
# =====================================================================

_BIG = 2 ** 29 + 1

_HEAVY = "".join([
    _fn("map_bytes(@Unit -> @Int)", (
        f'array_length(array_map(string_to_bytes(string_repeat("a", {_BIG})), '
        'fn(@Byte -> @Int) effects(pure) { 1 }))')),
    _fn("mapi_bytes(@Unit -> @Int)", (
        f'array_length(array_mapi(string_to_bytes(string_repeat("a", {_BIG})), '
        'fn(@Byte, @Nat -> @Int) effects(pure) { 1 }))')),
    _fn("chars(@Unit -> @Int)",
        f'array_length(string_chars(string_repeat("a", {_BIG})))'),
    _fn("lines(@Unit -> @Int)",
        f'array_length(string_lines(string_repeat("\\n", {_BIG})))'),
    _fn("words(@Unit -> @Int)",
        f'array_length(string_words(string_repeat("a ", {_BIG})))'),
    _fn("split(@Unit -> @Int)",
        f'array_length(string_split(string_repeat(",", {_BIG}), ","))'),
    # 3 * 1,431,655,766 = 2^32 + 2
    _fn("url_encode_big(@Unit -> @Int)",
        'string_length(url_encode(string_repeat(" ", 1431655766)))'),
    # 5 * 858,993,459 + 5 = 2^32 + 4
    _fn("url_join_big(@Unit -> @Int)", (
        'let @String = string_repeat("a", 858993459);\n'
        '  string_length(url_join(UrlParts(@String.0, @String.0, @String.0, '
        '@String.0, @String.0)))')),
])


@pytest.mark.stress
@pytest.mark.parametrize("fn", [
    "map_bytes", "mapi_bytes", "chars", "lines", "words", "split",
    "url_encode_big", "url_join_big",
])
def test_repro_a_large_producer_is_heap_exhausted(fn: str) -> None:
    """Before the routine, `array_map`, `array_mapi`, `string_chars` and
    both URL builders stopped out of bounds, and `string_split` at an
    `unreachable` the overrun reached.  `string_lines` and
    `string_words` wrapped too, but stopped with `heap_exhausted` all the
    same: each segment is a block of its own, at least as large as its
    element, so the heap ran out before the overrun left memory.  Their
    red cell is the structural one."""
    assert _trap_kind(_HEAVY, fn) == "heap_exhausted"
