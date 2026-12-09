"""A `Map` or `Set` store does not change the `Float64` it stores (#1898).

A `Float64` key or `Set` element is compared and hashed in its canonical
form (SameValueZero: `-0.0` and `0.0` are one key, every NaN is one key) and
stored as given (spec §9.4.3).  Before the fix the trie stored the canonical
word as the entry's only copy of the key, so `-0.0` went in and `0.0` came
back out of `map_keys` and `set_to_array`; at a refinement that tells the
zeros apart (`{ @Float64 | 1.0 / @Float64.0 < 0.0 }`) a slot of that type
then held a value its predicate rejects, with every gate green.

The class is every store that reaches the trie's entry: a `Set` element
(`set_add`), a `Map` key (`map_insert`), and a host's `map_from_arrays`;
from a slot already at the refined type, a parameter, and a literal written
in place; of `-0.0`, `0.0` and NaN; under a predicate that divides by the
value and one that compares it.  Each cell verifies clean (its premise: the
gates are green) and asserts the sign the run reads back.  The `0.0` and NaN
cells are controls: they held before the fix and hold an over-correction (a
store that always writes `-0.0`, or a NaN read back as a number) to account.

The unparametrised `repro` tests are the issue's reproduction and the lookup
rule the fix keeps, which every pull request runs.
"""

from __future__ import annotations

import json
import math
import re
import shutil
import struct
import subprocess
from functools import lru_cache
from pathlib import Path

import pytest
import wasmtime

from tests import pipeline
from vera.codegen import CompileResult

# A class instrument (tests/matrix_sample.py): a pull request runs a sample of
# its parametrised cells, and every cell when it changes this file or a module
# that decides the class.
pytestmark = pytest.mark.matrix(decides=["vera/wasm/hamt.py"])

ROOT = Path(__file__).resolve().parent.parent
HARNESS = ROOT / "vera" / "browser" / "harness.mjs"
NODE = shutil.which("node")


def _node_supports_exnref() -> bool:
    """Whether the Node.js on PATH runs the browser harness's modules."""
    if NODE is None:
        return False
    try:
        proc = subprocess.run(
            [NODE, "--experimental-wasm-exnref", "-e", "0"],
            capture_output=True, timeout=5, check=False)
    except (OSError, subprocess.SubprocessError):
        return False
    return proc.returncode == 0


_needs_node = pytest.mark.skipif(
    not _node_supports_exnref(),
    reason="Node.js with --experimental-wasm-exnref is not available")


@lru_cache(maxsize=128)
def _compiled(source: str) -> CompileResult:
    result = pipeline.compile(source, file="cell.vera").result
    assert result.ok, result.diagnostics
    return result


def _native(source: str) -> str:
    ran = pipeline.run(_compiled(source))
    assert ran.trap is None, ran.trap
    return ran.execution.stdout


def _browser(source: str, tmp_path: Path) -> str:
    wasm = tmp_path / "cell.wasm"
    wasm.write_bytes(_compiled(source).wasm_bytes)
    proc = subprocess.run(
        [NODE or "node", "--experimental-wasm-exnref", str(HARNESS), str(wasm)],
        capture_output=True, text=True, encoding="utf-8", timeout=600, check=False)
    assert proc.returncode == 0, proc.stderr
    out = json.loads(proc.stdout)
    assert out.get("error") is None, out["error"]
    return str(out["stdout"])


# =====================================================================
# The matrix
# =====================================================================

#: Each value: the expression that makes it, and what `float_to_string(1.0
#: / x)` prints for it, which tells the zeros apart.
VALUES: dict[str, tuple[str, str]] = {
    "neg_zero": ("0.0 * (0.0 - 1.0)", "-inf"),
    "zero": ("0.0", "inf"),
    "nan": ("0.0 / 0.0", "nan"),
}

#: Each predicate, at each value: one the value satisfies, so the store is
#: a refined one the verifier accepts.  A dividing predicate tells the zeros
#: apart; a comparing one holds of both.
PREDICATES: dict[str, dict[str, str]] = {
    "dividing": {
        "neg_zero": "1.0 / @Float64.0 < 0.0",
        "zero": "1.0 / @Float64.0 > 0.0",
        "nan": "float_is_nan(1.0 / @Float64.0)",
    },
    "comparing": {
        "neg_zero": "@Float64.0 == 0.0",
        "zero": "@Float64.0 == 0.0",
        "nan": "@Float64.0 != @Float64.0",
    },
}

#: Each container: how a value reaches the trie's entry, and how the
#: refined slot reads it back.
CONTAINERS: dict[str, tuple[str, str]] = {
    "set": ("let @Set<P> = set_add(set_new(), {x});",
            "let @P = set_to_array(@Set<P>.0)[0];"),
    "map": ("let @Map<P, Int> = map_insert(map_new(), {x}, 1);",
            "let @P = map_keys(@Map<P, Int>.0)[0];"),
}

#: Each source: the statements before the store, and the store's argument.
SOURCES = ("slot", "param", "literal")


def cell_program(container: str, source: str, value: str, predicate: str) -> str:
    """The program of one cell: `go` stores the value at a refined element
    or key type, reads it back into a slot of that type, and returns `1.0 /`
    it; `main` prints that."""
    expr, _ = VALUES[value]
    pred = PREDICATES[predicate][value]
    store, read = CONTAINERS[container]
    before, arg = {
        "slot": (f"let @P = {expr};", "@P.0"),
        "param": ("", "@Float64.0"),
        "literal": ("", expr),
    }[source]
    requires = pred if source == "param" else "true"
    call_arg = expr if source == "param" else "1.0"
    return f"""\
type P = {{ @Float64 | {pred} }};

public fn go(@Float64 -> @Float64)
  requires({requires})
  ensures(true)
  effects(pure)
{{
  {before}
  {store.format(x=arg)}
  {read}
  1.0 / @P.0
}}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{{
  IO.print(float_to_string(go({call_arg})));
  IO.print("\\n")
}}
"""


CELLS = [(c, s, v, p) for c in CONTAINERS for s in SOURCES for v in VALUES
         for p in PREDICATES]


@pytest.mark.parametrize("cell", CELLS, ids=["-".join(c) for c in CELLS])
def test_a_store_keeps_the_value_it_was_given(cell: tuple[str, str, str, str]) -> None:
    container, source, value, predicate = cell
    program = cell_program(container, source, value, predicate)
    verified = pipeline.verify(program, file="cell.vera", reconcile=True)
    assert verified.ok, verified.errors
    assert _native(program) == VALUES[value][1] + "\n"


# A host's `map_from_arrays`: no program calls it, so the cell builds the
# instance a host would export at a `Float64` key and calls it directly.

_MAP_HOST = """\
public fn go(@Float64 -> @Int)
  requires(true)
  ensures(true)
  effects(pure)
{
  map_size(map_insert(map_new(), @Float64.0, 1))
}
"""

#: The two functions the cell exports from the module: a host's builder at
#: a `Float64` key and an `Int` value, and the key enumeration.
_FROM_ARRAYS = "map_from_arrays$kf_vi"
_KEYS = "map_keys$kf"


def _with_exports(wat: str) -> str:
    """*wat* with the two functions and every helper they call that it does
    not carry already, each exported under its own name."""
    from vera.wasm import hamt

    added: list[str] = []
    for name in (_FROM_ARRAYS, _KEYS):
        for needed in hamt.closure(name):
            if re.search(r"\(func \$" + re.escape(needed) + r"[\s)]", wat + "\n".join(added)):
                continue
            added.append(hamt.helper(needed)[0])
    exports = [f'  (export "{n}" (func ${n}))' for n in (_FROM_ARRAYS, _KEYS)]
    body = wat.rstrip()
    assert body.endswith(")")
    return body[:-1] + "\n" + "\n".join(added + exports) + "\n)\n"


def _from_arrays_read_back(value: float) -> float:
    """The key `map_keys` reads back from a map a host built from one key,
    *value*, with `map_from_arrays`."""
    wat = _with_exports(_compiled(_MAP_HOST).wat)
    engine = wasmtime.Engine()
    store = wasmtime.Store(engine)
    module = wasmtime.Module(engine, wat)
    linker = wasmtime.Linker(engine)
    for imported in module.imports:
        def refuse(*args: object, _name: str = imported.name) -> None:
            raise AssertionError(f"the module called the host import {_name} {args}")
        assert isinstance(imported.type, wasmtime.FuncType), imported.name
        linker.define_func(imported.module, imported.name, imported.type, refuse)
    exports = linker.instantiate(store, module).exports(store)
    alloc, build, keys = exports["vera.alloc"], exports[_FROM_ARRAYS], exports[_KEYS]
    memory = exports["vera.memory"]
    assert isinstance(alloc, wasmtime.Func)
    assert isinstance(build, wasmtime.Func)
    assert isinstance(keys, wasmtime.Func)
    assert isinstance(memory, wasmtime.Memory)
    # One block holds both arrays, so the builder's root of the keys array
    # roots the values array too.
    block = alloc(store, 16)
    assert isinstance(block, int)
    memory.write(store, struct.pack("<dq", value, 1), block)
    built = build(store, block, 1, block + 8, 1)
    ptr, n = keys(store, built)
    assert n == 1
    return float(struct.unpack("<d", memory.read(store, ptr, ptr + 8))[0])


@pytest.mark.parametrize("value", list(VALUES))
def test_a_host_built_map_keeps_the_key_it_was_given(value: str) -> None:
    given = {"neg_zero": -0.0, "zero": 0.0, "nan": math.nan}[value]
    back = _from_arrays_read_back(given)
    if value == "nan":
        assert math.isnan(back)
    else:
        assert (back, math.copysign(1.0, back)) == (given, math.copysign(1.0, given))


# =====================================================================
# The reported instance, and the lookup rule the fix keeps
# =====================================================================

_REPRO = """\
type Neg = { @Float64 | 1.0 / @Float64.0 < 0.0 };

public fn go(@Float64 -> @Float64)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Neg = 0.0 * (0.0 - 1.0);
  let @Set<Neg> = set_add(set_new(), @Neg.0);
  let @Neg = set_to_array(@Set<Neg>.0)[0];
  1.0 / @Neg.0
}

public fn by_key(@Float64 -> @Float64)
  requires(true)
  ensures(true)
  effects(pure)
{
  let @Neg = 0.0 * (0.0 - 1.0);
  let @Map<Neg, Int> = map_insert(map_new(), @Neg.0, 1);
  let @Neg = map_keys(@Map<Neg, Int>.0)[0];
  1.0 / @Neg.0
}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  IO.print(float_to_string(go(1.0)));
  IO.print(" ");
  IO.print(float_to_string(by_key(1.0)));
  IO.print("\\n")
}
"""


def test_repro_1898_the_issue_program_verifies_and_reads_back_negative_zero() -> None:
    """The issue's program: `vera verify` is clean, and at 51836d46 `vera
    run --fn go -- 1.0` printed `inf`, the `Set<Neg>` handing back `0.0`."""
    verified = pipeline.verify(_REPRO, file="repro.vera", reconcile=True)
    assert verified.ok, verified.errors
    assert pipeline.run(_compiled(_REPRO), fn="go", args=[1.0]).value == -math.inf
    assert pipeline.run(_compiled(_REPRO), fn="by_key", args=[1.0]).value == -math.inf
    assert _native(_REPRO) == "-inf -inf\n"


@_needs_node
def test_repro_1898_the_browser_reads_back_negative_zero(tmp_path: Path) -> None:
    assert _browser(_REPRO, tmp_path) == "-inf -inf\n"


def test_repro_1898_a_host_built_map_reads_back_negative_zero() -> None:
    back = _from_arrays_read_back(-0.0)
    assert math.copysign(1.0, back) == -1.0


_LOOKUP = """\
public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  let @Float64 = 0.0 * (0.0 - 1.0);
  let @Set<Float64> = set_add(set_new(), @Float64.0);
  IO.print(bool_to_string(set_contains(@Set<Float64>.0, 0.0)));
  IO.print(" ");
  IO.print(bool_to_string(set_contains(set_add(set_new(), 0.0), @Float64.0)));
  IO.print(" ");
  let @Map<Float64, Int> = map_insert(map_new(), @Float64.0, 7);
  IO.print(match map_get(@Map<Float64, Int>.0, 0.0) { Some(@Int) -> int_to_string(@Int.0), None -> "none" });
  IO.print(" ");
  IO.print(match map_get(map_insert(map_new(), 0.0, 8), @Float64.0) { Some(@Int) -> int_to_string(@Int.0), None -> "none" });
  IO.print(" ");
  IO.print(bool_to_string(set_contains(set_add(set_new(), nan()), 0.0 / 0.0)));
  IO.print(match map_get(map_insert(map_new(), 0.0 / 0.0, 9), nan()) { Some(@Int) -> int_to_string(@Int.0), None -> "none" });
  IO.print(" ");
  let @Map<Float64, Int> = map_insert(map_insert(map_insert(map_new(), @Float64.0, 1), 5.0, 2), 0.0, 3);
  IO.print(int_to_string(map_size(@Map<Float64, Int>.0)));
  IO.print(" ");
  IO.print(string_join(array_map(map_keys(@Map<Float64, Int>.0), fn(@Float64 -> @String) effects(pure) { float_to_string(1.0 / @Float64.0) }), ","));
  IO.print(" ");
  IO.print(string_join(array_map(map_values(@Map<Float64, Int>.0), fn(@Int -> @String) effects(pure) { int_to_string(@Int.0) }), ","));
  IO.print(" ");
  let @Map<Float64, Int> = map_insert(map_insert(map_insert(map_new(), 0.0, 1), 5.0, 2), @Float64.0, 3);
  IO.print(string_join(array_map(map_keys(@Map<Float64, Int>.0), fn(@Float64 -> @String) effects(pure) { float_to_string(1.0 / @Float64.0) }), ","));
  IO.print(" ");
  let @Set<Float64> = set_add(set_add(set_add(set_new(), @Float64.0), 5.0), 0.0);
  IO.print(int_to_string(set_size(@Set<Float64>.0)));
  IO.print(string_join(array_map(set_to_array(@Set<Float64>.0), fn(@Float64 -> @String) effects(pure) { float_to_string(1.0 / @Float64.0) }), ","));
  IO.print(" ");
  let @Map<Float64, Int> = map_insert(map_remove(map_insert(map_new(), 0.0, 1), @Float64.0), @Float64.0, 2);
  IO.print(int_to_string(map_size(@Map<Float64, Int>.0)));
  IO.print(string_join(array_map(map_keys(@Map<Float64, Int>.0), fn(@Float64 -> @String) effects(pure) { float_to_string(1.0 / @Float64.0) }), ","));
  IO.print("\\n")
}
"""

#: What `_LOOKUP` prints: each zero finds the other in a set and a map; a
#: NaN finds another NaN; a key inserted again keeps the size, its position
#: and its first value, and takes the new value; a key removed and inserted
#: again holds the value it was given then.
_LOOKUP_OUT = "true true 7 8 true9 2 -inf,0.2 3,2 inf,0.2 2-inf,0.2 1-inf\n"


def test_repro_1898_lookup_compares_the_zeros_and_nans_as_one_key() -> None:
    assert _native(_LOOKUP) == _LOOKUP_OUT


def test_repro_1898_lookup_on_one_hash_compares_the_zeros_and_nans_as_one_key(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The same, with every key on one hash, so each comparison is a
    collision node's scan rather than a branch's hit."""
    from vera.wasm import hamt

    monkeypatch.setattr(hamt, "_hash_body", lambda cls: ["i64.const 7"])
    result = pipeline.compile(_LOOKUP, file="one_hash.vera").result
    assert result.ok, result.diagnostics
    assert re.search(r"\(func \$hamt_hash\$w \(param \$w i64\) \(result i64\)\n\s*i64\.const 7\n  \)",
                     result.wat), "the module does not carry the forced hash"
    ran = pipeline.run(result)
    assert ran.trap is None, ran.trap
    assert ran.execution.stdout == _LOOKUP_OUT


@_needs_node
def test_repro_1898_the_browser_compares_the_zeros_and_nans_as_one_key(
    tmp_path: Path,
) -> None:
    assert _browser(_LOOKUP, tmp_path) == _LOOKUP_OUT
