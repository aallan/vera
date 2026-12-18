"""#1502: the verifier knows how long an array can be.

An array that is not empty lies in one block the allocator handed out (an
empty one has length 0), every producer asks for at least
``length * size`` bytes for it,
and `$alloc` refuses a request of ``ALLOC_REQUEST_LIMIT`` bytes or more
(spec §12.5.2), so an array whose elements take ``size`` bytes each holds
fewer than ``length_limit(size)`` of them (`vera.heap_layout`).  The
verifier states that bound once, where it mints the length symbol of an
array sort (``SmtContext._get_length_fn``), with the size
``element_bytes`` gives, the function code generation lays an array out
with.  A sort that does not say how large its elements are (a data
type's, which a ``Future<T>`` of any payload is, and the symbol an array
of an element with no sort is modelled at, a parameter ``Array<Byte>`` or
``Array<Array<Int>>`` among them) takes the smallest size any element has,
the weakest true bound.

Before it, ``array_length`` was any non-negative integer, so a built-in
whose domain bounds a size refused every call fed the length of a
parameter: ``array_range(0, array_length(@Array<Int>.0))`` was ``E501``.

The instrument:

- the repro, the controls that must stay refused, and the mutant killers,
  unparametrised or ``repro``-named;
- the matrix: element types across every size class, crossed with every
  parameter a length can be passed to of every built-in whose declared
  domain bounds a size (read from the registry), crossed with the offset
  (the length, one more, twice).  The expected verdict is the domain
  clause RUN at the lengths the layout allows, computed here from
  `vera.heap_layout`;
- the differential: for each element type, code generation's element size
  read off a compiled module, the allocator's boundary at that size probed
  (``$alloc_n``), and the verifier asked for the largest length it admits:
  it never states a bound below the allocator's, and states exactly the
  allocator's where its sort fixes the size; a program that builds one
  element past the bound stops with ``heap_exhausted``; generated producer
  chains run under a memory cap hold no array longer than the memory under
  them holds; and a map's projections stay inside the bound because each
  entry is a block of its own.
"""

from __future__ import annotations

import functools
import random
import re

import pytest

from tests import pipeline
from tests.gc_cap_sequences import HEAP_EXHAUSTED, PAGE
from tests.test_checked_sizes_1502 import (
    ELEMENTS,
    _flatten_cell,
    _Probe,
    _probe,
    _trap_kind,
)
from tests.test_gc_cap_contract_1731 import _native
from vera.builtins import BUILTINS
from vera.heap_layout import (
    ALLOC_REQUEST_LIMIT,
    HEAP_CEILING,
    MIN_ELEMENT_BYTES,
    element_bytes,
    is_pair_name,
    length_limit,
)
from vera.types import PrimitiveType
from vera.wasm import hamt

pytestmark = pytest.mark.matrix(decides=[
    "vera/smt.py",
    "vera/heap_layout.py",
    "vera/wasm/inference.py",
])

FILE = "array_length_bound.vera"

_DATA = ("private data Box { Box(Int) }\n"
         "private data Duo { Duo(Int, Bool) }\n")


def _fn(signature: str, body: str, *, ensures: str = "true",
        effects: str = "pure") -> str:
    return (f"public fn {signature}\n  requires(true)\n  ensures({ensures})\n"
            f"  effects({effects})\n{{\n  {body}\n}}\n")


def _verified(source: str) -> pipeline.Verified:
    return pipeline.verify(_DATA + source, file=FILE)


def _codes(source: str) -> set[str]:
    return {d.error_code for d in _verified(source).errors}


#: Every element type the instrument crosses: a byte, a `Bool`, the
#: eight-byte scalars, a pair (`String`, a nested array), pointers (a data
#: type, one shaped like a tuple, a `Tuple`, a prelude type), and futures,
#: whose cells are their payload's.
TYPES = ("Byte", "Bool", "Int", "Nat", "Float64", "String", "Box", "Duo",
         "Tuple<Int, Bool>", "Option<Int>", "Array<Int>", "Future<Bool>",
         "Future<Int>")

#: The primitives a parameter array's sort fixes the element size of: each
#: has a sort of its own (`Int` and `Nat` share one, of one size).  Any
#: other parameter array is modelled where the size is not known.
_SORTED = ("Int", "Nat", "Bool", "Float64", "String")


def assumed_bytes(elem: str) -> int:
    """The element size the verifier's bound on a parameter `Array<elem>`
    is stated with: the policy, written here from the layout."""
    if elem in _SORTED:
        return element_bytes(elem, pair=is_pair_name(elem))
    return MIN_ELEMENT_BYTES


# =====================================================================
# The repro, the controls that must stay refused, the projections
# =====================================================================

_REPRO = _fn("range_of(@Array<Int> -> @Array<Int>)",
             "array_range(0, array_length(@Array<Int>.0))")


def test_repro_a_range_as_long_as_an_int_array_verifies() -> None:
    verified = _verified(_REPRO)
    assert verified.ok, verified.errors
    statuses = {o.status for o in verified.obligations}
    assert statuses == {"verified"}, statuses


_CONTROLS = {
    # A byte array can be eight times longer than an `Int` array.
    "byte": ("@Array<Byte>", "array_range(0, array_length(@Array<Byte>.0))"),
    "plus-one": ("@Array<Int>",
                 "array_range(0, array_length(@Array<Int>.0) + 1)"),
    "twice": ("@Array<Int>", "array_range(0, array_length(@Array<Int>.0) * 2)"),
    # A pointer-element array: four bytes, but its sort does not say so.
    "data-type": ("@Array<Box>", "array_range(0, array_length(@Array<Box>.0))"),
    # A future of a `Bool` is one byte a cell, as a `Bool` is.
    "future-twice": ("@Array<Future<Bool>>", (
        'string_repeat("a", array_length(@Array<Future<Bool>>.0) * 2)')),
}


@pytest.mark.parametrize("name", list(_CONTROLS))
def test_repro_a_length_past_what_an_array_can_be_stays_refused(name: str) -> None:
    assert _control_refused(name)


def _proves_below(elem_or_expr: str, bound: int, param: str | None = None) -> bool:
    """Whether the verifier proves the length below *bound*: of a parameter
    `Array<elem>`, or of the expression *elem_or_expr* over *param*."""
    if param is None:
        param = f"@Array<{elem_or_expr}>"
        expr = f"array_length({param}.0)"
    else:
        expr = elem_or_expr
    verified = _verified(_fn(f"f({param} -> @Int)", expr,
                             ensures=f"@Int.result < {bound}"))
    return verified.ok and not verified.warnings


def test_repro_a_nested_array_the_verifier_cannot_name_is_a_pair() -> None:
    """A mapped array of arrays is a stand-in at its own `Array_` sort,
    whose element is an array: eight bytes."""
    expr = ("array_length(array_map(@Array<Int>.0, "
            "fn(@Int -> @Array<Int>) effects(pure) { [@Int.0] }))")
    size = element_bytes("Array", pair=True)
    assert _proves_below(expr, length_limit(size), "@Array<Int>")
    assert not _proves_below(expr, length_limit(size) - 1, "@Array<Int>")


@pytest.mark.parametrize("projection", ["map_keys", "map_values"])
def test_repro_a_maps_projection_is_bounded_as_an_array_is(projection: str) -> None:
    expr = f"array_length({projection}(@Map<Int, Bool>.0))"
    elem = "Int" if projection == "map_keys" else "Bool"
    size = element_bytes(elem, pair=False)
    assert _proves_below(expr, length_limit(size), "@Map<Int, Bool>")
    assert not _proves_below(expr, length_limit(size) - 1, "@Map<Int, Bool>")


def test_repro_a_projection_holds_its_bound_because_entries_are_blocks() -> None:
    """The bound on a projection's sort is stated of `map_keys(m)` whether
    the program builds that array or not.  It is true of every map: each
    entry is a block of `ENTRY_SIZE` bytes of its own, every block lies below
    the heap's ceiling, and no cell is larger than an entry, so a map has
    fewer entries than any projection of it is long."""
    assert max(hamt.CELL.values()) <= hamt.ENTRY_SIZE
    assert HEAP_CEILING <= ALLOC_REQUEST_LIMIT
    for size in set(hamt.CELL.values()):
        assert HEAP_CEILING // hamt.ENTRY_SIZE < length_limit(size)


def _map_of(entries: int) -> str:
    return _fn("main(-> @Int)", (
        "let @Map<Int, Int> = map_new();\n  "
        f"map_size(array_fold(array_range(0, {entries}), @Map<Int, Int>.0, "
        "fn(@Map<Int, Int>, @Int -> @Map<Int, Int>) effects(pure) "
        "{ map_insert(@Map<Int, Int>.0, @Int.0, @Int.0) }))"))


@pytest.mark.parametrize("entries", [1000, 4000, 16000, 64000])
def test_a_map_under_a_cap_has_no_more_entries_than_blocks_fit(entries: int) -> None:
    """A map's entries, each a block of its own, fit in the memory the run
    ended with, and a map too large for the cap stops with `heap_exhausted`."""
    compiled = pipeline.compile(_map_of(entries), file=FILE)
    assert compiled.ok, compiled
    value, ended = _native(compiled.result, 16)
    if isinstance(value, int):
        assert value == entries
        assert value * hamt.ENTRY_SIZE <= ended * PAGE
    else:
        assert "heap_exhausted" in str(value) or "Heap exhausted" in str(value)


# =====================================================================
# The matrix: element type x size-bounded domain x offset
# =====================================================================

_LIMITS = {str(ALLOC_REQUEST_LIMIT)} | {
    str(length_limit(s)) for s in range(1, 9)}


def _size_domains() -> list[tuple[str, int]]:
    """Each built-in whose declared domain bounds a size (its clause names
    the request limit or a length limit), with each `Int` or `Nat`
    parameter a length can be passed to."""
    out = []
    for name, spec in BUILTINS.items():
        if spec.domain is None:
            continue
        if not _LIMITS & set(re.findall(r"\d+", spec.domain.requires)):
            continue
        for i, p in enumerate(spec.signature.params):
            if p in (PrimitiveType("Int"), PrimitiveType("Nat")):
                out.append((name, i))
    return out


SIZE_DOMAINS = _size_domains()
OFFSETS = {"length": (1, 0), "plus-one": (1, 1), "twice": (2, 0)}


def _args(name: str, at: int, value: str) -> list[str]:
    """The call's arguments: *value* at *at*, a fixed value elsewhere."""
    fixed = {PrimitiveType("Int"): "0", PrimitiveType("Nat"): "0",
             PrimitiveType("String"): '"a"'}
    return [value if i == at else fixed[p]
            for i, p in enumerate(BUILTINS[name].signature.params)]


def _spell(ty: object) -> str:
    assert isinstance(ty, PrimitiveType), ty
    return ty.name


@functools.cache
def _clause_holds(name: str, at: int, value: int) -> bool:
    """The built-in's declared clause, compiled and RUN at the call's
    arguments with *value* at *at*: the oracle's own reading of it."""
    spec = BUILTINS[name]
    params = ", ".join(f"@{_spell(p)}" for p in spec.signature.params)
    source = (
        _fn(f"clause({params} -> @Bool)", spec.domain.requires)
        + _fn("probe(@Int -> @Bool)",
              f"clause({', '.join(_args(name, at, '@Int.0'))})"))
    ran = pipeline.run(source, "probe", [value], file=FILE)
    assert ran.trap is None, ran.trap
    return bool(ran.value)


@pytest.mark.parametrize("offset", list(OFFSETS))
@pytest.mark.parametrize(("name", "at"), SIZE_DOMAINS,
                         ids=[f"{n}-{a}" for n, a in SIZE_DOMAINS])
@pytest.mark.parametrize("elem", TYPES)
def test_a_length_meets_a_size_domain_exactly_where_every_array_does(
    elem: str, name: str, at: int, offset: str,
) -> None:
    times, plus = OFFSETS[offset]
    longest = length_limit(assumed_bytes(elem)) - 1
    expected = all(_clause_holds(name, at, length * times + plus)
                   for length in (0, longest))
    value = f"array_length(@Array<{elem}>.0)"
    value = f"{value} * {times}" if times != 1 else value
    value = f"{value} + {plus}" if plus else value
    ret = BUILTINS[name].signature.ret
    spelled = "@Array<Int>" if "Array" in repr(ret) else f"@{_spell(ret)}"
    source = _fn(f"call(@Array<{elem}> -> {spelled})",
                 f"{name}({', '.join(_args(name, at, value))})")
    verified = _verified(source)
    assert verified.ran, verified.checked.errors
    if expected:
        assert verified.ok, verified.errors
    else:
        assert "E501" in {d.error_code for d in verified.errors}


def test_the_matrix_reaches_every_size_domain() -> None:
    names = {name for name, _ in SIZE_DOMAINS}
    assert {"array_range", "string_repeat"} <= names, names


# =====================================================================
# The differential: the verifier's bound against the allocator's
# =====================================================================

_SIZE = re.compile(r"i32\.const (\d+)\s+call \$alloc_n")


@functools.cache
def laid_out_bytes(elem: str) -> int:
    """The bytes code generation lays one `elem` out in: the size a
    reversal of an `Array<elem>` hands `$alloc_n`, read off its module."""
    compiled = pipeline.compile(_DATA + _fn(
        f"f(@Array<{elem}> -> @Array<{elem}>)",
        f"array_reverse(@Array<{elem}>.0)"), file=FILE)
    assert compiled.ok, compiled
    sizes = {int(s) for s in _SIZE.findall(compiled.wat)}
    assert len(sizes) == 1, sizes
    return sizes.pop()


def differential(elem: str) -> None:
    """The longest array of `elem` the allocator hands a block to is one
    shorter than `length_limit` of the laid-out size: `$alloc_n` passes
    that request on, and refuses one more element at the request limit.
    The verifier must not prove any such array shorter, and where its sort
    fixes the size it states exactly that bound."""
    size = laid_out_bytes(elem)
    longest = length_limit(size) - 1
    assert _probe(longest, size) == _Probe(HEAP_EXHAUSTED, 1, None)
    assert _probe(longest + 1, size) == _Probe(HEAP_EXHAUSTED, 0, None)
    assert not _proves_below(elem, longest)
    if elem in _SORTED:
        assert assumed_bytes(elem) == size
        assert _proves_below(elem, longest + 1)


@pytest.mark.parametrize("elem", TYPES)
def test_the_verifier_never_bounds_a_length_below_what_the_allocator_allows(
    elem: str,
) -> None:
    differential(elem)


@pytest.mark.parametrize("elem", list(ELEMENTS))
def test_one_element_past_the_bound_is_heap_exhausted(elem: str) -> None:
    """`array_flatten` of views of one array builds an array of any length
    within a few megabytes; one element past the bound stops with the
    allocator's trap and never returns an array."""
    size = ELEMENTS[elem][1]
    assert size == laid_out_bytes(elem)
    views, rest = divmod(length_limit(size), 65536)
    assert _trap_kind(_flatten_cell(elem), "cell", [views, rest]) == "heap_exhausted"


# --- Generated producer chains under a cap ---------------------------------

#: Producers from `Array<T>` to `Array<T>`, over `@Array<T>.0`.
_STEPS = (
    "array_concat({x}, {x})",
    "array_append({x}, {one})",
    "array_reverse({x})",
    "array_slice({x}, 0, array_length({x}))",
    "array_filter({x}, fn(@{t} -> @Bool) effects(pure) {{ true }})",
    "array_map({x}, fn(@{t} -> @{t}) effects(pure) {{ @{t}.0 }})",
    "array_flatten([{x}, {x}, {x}])",
    "array_sort_by({x}, fn(@{t}, @{t} -> @Ordering) effects(pure) {{ Equal }})",
)
#: Each element type's seed array of `@Int.0` elements and one element.
_SEEDS = {
    "Int": ("array_range(0, @Int.0)", "7"),
    "Bool": ("array_map(array_range(0, @Int.0), "
             "fn(@Int -> @Bool) effects(pure) { true })", "false"),
    "String": ("array_map(array_range(0, @Int.0), "
               'fn(@Int -> @String) effects(pure) { "s" })', '"t"'),
    "Box": ("array_map(array_range(0, @Int.0), "
            "fn(@Int -> @Box) effects(pure) { Box(@Int.0) })", "Box(1)"),
}


def _chain(seed: int) -> tuple[str, str, int]:
    """A drawn element type, a program that builds an array of it by a
    drawn chain of producers and returns its length, and the seed count."""
    rng = random.Random(seed)
    elem = rng.choice(sorted(_SEEDS))
    make, one = _SEEDS[elem]
    lets = [f"let @Array<{elem}> = {make};"]
    for _ in range(rng.randint(3, 9)):
        step = rng.choice(_STEPS).format(x=f"@Array<{elem}>.0", t=elem, one=one)
        lets.append(f"let @Array<{elem}> = {step};")
    body = "\n  ".join([*lets, f"array_length(@Array<{elem}>.0)"])
    return elem, _DATA + _fn("main(@Int -> @Int)", body), rng.choice(
        (1000, 8000, 30000))


@pytest.mark.parametrize("seed", range(24))
def test_every_array_a_capped_run_returns_fits_the_memory_under_it(seed: int) -> None:
    """Every array a run returns lies in a block of the memory it ran in,
    so its length times its element's size is at most that memory: the
    bound the verifier states, at the scale of a cap, where a producer that
    asked for fewer bytes than it wrote would be seen."""
    elem, source, count = _chain(seed)
    compiled = pipeline.compile(source.replace(
        "main(@Int -> @Int)", "main(-> @Int)").replace(
        "@Int.0)", f"{count})", 1), file=FILE)
    assert compiled.ok, compiled
    value, pages = _native(compiled.result, 24)
    if not isinstance(value, int):
        assert "heap" in str(value).lower(), value
        return
    size = laid_out_bytes(elem)
    assert value * size <= pages * PAGE
    assert value < length_limit(size)


# =====================================================================
# The mutants: each is caught above
# =====================================================================


def _with_limit(monkeypatch: pytest.MonkeyPatch, shift: int) -> None:
    import vera.smt as smt
    monkeypatch.setattr(smt, "length_limit",
                        lambda size: length_limit(size) + shift)


def test_repro_a_bound_one_element_looser_is_caught(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Sound, but not the allocator's: the differential's exactness."""
    _with_limit(monkeypatch, 1)
    with pytest.raises(AssertionError):
        differential("Int")


def test_repro_a_bound_one_element_tighter_is_caught(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Unsound by one element: the differential."""
    _with_limit(monkeypatch, -1)
    with pytest.raises(AssertionError):
        differential("Int")


def _control_refused(name: str) -> bool:
    param, body = _CONTROLS[name]
    ret = "@String" if "string_repeat" in body else "@Array<Int>"
    return "E501" in _codes(_fn(f"too_long({param} -> {ret})", body))


def test_repro_a_bound_with_the_wrong_element_size_is_caught(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The unknown element size taken as an `Int`'s: the byte control
    verifies, and the differential sees a byte array bounded too short."""
    import vera.smt as smt
    monkeypatch.setattr(smt, "MIN_ELEMENT_BYTES", 8)
    assert not _control_refused("byte")
    with pytest.raises(AssertionError):
        differential("Byte")


def test_repro_a_bound_stated_for_a_type_it_is_not_true_of_is_caught(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A data type's sort given a pointer's four bytes: a `Future<Bool>`'s
    cells are one byte, so the bound is false of it."""
    import vera.smt as smt
    real = smt.SmtContext._element_bytes_of

    def pointer(self, sort):  # type: ignore[no-untyped-def]
        element = self._get_element_sort_for_array(sort)
        if element is not None and str(element).startswith("Future"):
            return 4
        return real(self, sort)

    monkeypatch.setattr(smt.SmtContext, "_element_bytes_of", pointer)
    assert not _control_refused("future-twice")
    with pytest.raises(AssertionError):
        differential("Future<Bool>")
