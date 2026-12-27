"""#509: no pure built-in returns a `String` that is not UTF-8 (spec §2.2).

A `String` is well-formed UTF-8.  The class is every pure built-in that can
return, or put inside a value it returns, a `String` that is not: a byte
operation that cuts a character in two, or makes a string of bytes that no
character is.

The instrument reads the registry (`vera.builtins.BUILTINS`): every pure
built-in whose result type holds a `String`, alone or at any depth of an
`Array`, an `Option`, a `Result`, a `Map` or a data type (the data types'
fields are read from the checker's own declarations).  A result that holds
a `String` only through a type variable is not a member: a parametric
built-in returns only values it was handed.

Each member is called with every combination of generated arguments:

- a `String` from texts that put a two-, three- and four-byte character at
  the start, the middle and the end (and texts a decoder or parser reads,
  such as base64 that decodes to a byte no character is);
- a `Nat` or `Int` beside a `String`: every offset of the longest string in
  the call, both ends and one past the end, so every offset inside every
  character; without a `String`: the values either side of 128 and 192 and
  256, the edges of a byte's ranges;
- the other types from a few values each, the data types built by their
  parsers or constructors from the same texts.

A type the instrument cannot generate a value of is an error naming the
built-in, never a skip.  A call its declared `requires` refuses stops
(`tests/test_builtin_domain_differential.py` holds every such call to the
stop), so it returns no `String` and is not run here.

Every `String` in every result is held, inside the module, to the round
trip through the one validator, `bytes_to_string(string_to_bytes(s)) ==
Ok(s)`, on the native runtime, the browser runtime (Node) and a WASI 0.2
component.

The reported instances are unparametrised (`test_repro_*`).
"""

from __future__ import annotations

import functools
import json
import re
import subprocess
from collections.abc import Callable, Iterator
from itertools import product
from pathlib import Path

import pytest

from tests import pipeline
from tests.node_helpers import harness_command, needs_node
from vera.builtins import BUILTINS
from vera.codegen import CompileResult
from vera.environment import TypeEnv
from vera.runtime.wasi_host import execute_wasi_p2
from vera.runtime.traps import WasmTrapError
from vera.types import AdtType, PrimitiveType, PureEffectRow, Type, TypeVar

pytestmark = pytest.mark.matrix(decides=[
    "vera/builtins.py",
    "vera/builtin_domains.py",
    "vera/library/string.vera",
    "vera/typed.py",
    "vera/wasm/calls_encoding.py",
    "vera/wasm/calls_strings.py",
])


# ---------------------------------------------------------------------------
# The members, from the registry
# ---------------------------------------------------------------------------

@functools.cache
def _data_types() -> dict[str, list[tuple[str, tuple[Type, ...]]]]:
    """Each data type's constructors and their fields, as the checker
    declares them."""
    env = TypeEnv()
    return {name: [(ctor, tuple(info.field_types or ()))
                   for ctor, info in adt.constructors.items()]
            for name, adt in env.data_types.items()}


def holds_string(t: Type, seen: frozenset[str] = frozenset()) -> bool:
    """Whether a value of *t* can hold a `String`."""
    if isinstance(t, PrimitiveType):
        return t.name == "String"
    if isinstance(t, TypeVar):
        return False
    if isinstance(t, AdtType):
        if any(holds_string(a, seen) for a in t.type_args):
            return True
        if t.type_args or t.name in seen:
            return False
        ctors = _data_types().get(t.name, [])
        return any(holds_string(f, seen | {t.name})
                   for _ctor, fields in ctors for f in fields)
    return False


MEMBERS: tuple[str, ...] = tuple(sorted(
    name for name, spec in BUILTINS.items()
    if isinstance(spec.signature.effect, PureEffectRow)
    and holds_string(spec.signature.ret)))


# ---------------------------------------------------------------------------
# The arguments
# ---------------------------------------------------------------------------

#: The texts a call's first `String` is drawn from: one-, two-, three- and
#: four-byte characters at either end and between, and texts a decoder or
#: a parser reads.
TEXTS: tuple[str, ...] = (
    "", "a", "é", "€", "\U0001F600",
    "aé€\U0001F600b", "é x", "\U0001F600€é",
    "a.b", "/w==", "w6k=", "%FF", "%C3%A9",
    "# hé\n\n`€` *\U0001F600*", "<p title=\"é\">€</p>",
    "{\"é\": [\"€\", 1]}", "http://é.x/€?q=\U0001F600#f",
)
#: The texts any further `String` argument is drawn from.
OTHERS: tuple[str, ...] = ("", "é", "€\U0001F600", ".", "a")
#: The values of a `Nat` or `Int` no `String` beside it gives offsets to.
CODES: tuple[int, ...] = (0, 1, 65, 127, 128, 129, 191, 192, 255, 256)
BYTES: tuple[int, ...] = (0, 65, 127, 128, 195, 255)
BYTE_ARRAYS: tuple[tuple[int, ...], ...] = (
    (), (97,), (195, 169), (255,), (97, 255, 98), (226, 130, 172),
    (226, 130), (240, 159, 152, 128))
STRING_ARRAYS: tuple[tuple[str, ...], ...] = (
    (), ("a",), ("é", "€"), ("\U0001F600", "a", ""))


def _lit(s: str) -> str:
    return json.dumps(s, ensure_ascii=False)


def _u8(s: str) -> int:
    return len(s.encode("utf-8"))


#: An argument: the expression, and the value where the type is primitive.
Arg = tuple[str, object]


def _non_string(t: Type) -> list[Arg] | None:
    """The values of a parameter of type *t* that is neither a `String` nor
    an offset, or None where the instrument has no generator for *t*."""
    if isinstance(t, PrimitiveType):
        if t.name == "Bool":
            return [("true", True), ("false", False)]
        if t.name == "Float64":
            return [("1.5", 1.5), ("0.0 - 2.0", -2.0), ("nan()", None),
                    ("infinity()", None)]
        if t.name == "Byte":
            return [(f"to_byte({b})", b) for b in BYTES]
        return None
    if not isinstance(t, AdtType):
        return None
    if t.name == "Array" and t.type_args == (PrimitiveType("Byte"),):
        return [(f"bytes_of([{', '.join(map(str, a))}])", None)
                for a in BYTE_ARRAYS]
    if t.name == "Array" and t.type_args == (PrimitiveType("String"),):
        return [("[" + ", ".join(_lit(s) for s in a) + "]", None)
                if a else ("string_split(\"\", \".\")", None)
                for a in STRING_ARRAYS]
    if t.type_args:
        return None
    if t.name == "Decimal":
        return [("decimal_from_int(12)", None),
                ("decimal_from_float(0.5)", None)]
    if t.name == "UrlParts":
        return [(f"UrlParts({', '.join(_lit(s) for s in parts)})", None)
                for parts in (("http", "é.x", "/€", "q=\U0001F600", ""),
                              ("", "", "", "", ""))]
    if t.name in _PARSED:
        return [(f"{_PARSED[t.name][0]}({_lit(s)})", None) for s in TEXTS]
    return None


#: A data type a parser builds, by the helper that parses a text into one
#: (a text it refuses gives the helper's fallback); `md_parse` refuses none,
#: so it is its own.
_PARSED: dict[str, tuple[str, str]] = {
    "MdBlock": ("md_parse", "md_parse"),
    "HtmlNode": ("html_of", "html_parse"),
    "Json": ("json_of", "json_parse"),
}
_FALLBACK = {"HtmlNode": "HtmlText(\"\")",
             "Json": "JString(\"é\")"}

#: A call: the argument expressions, and their values (None where the
#: type is not primitive).
Cell = tuple[tuple[str, ...], tuple[object, ...]]


class NoGenerator(Exception):
    """A member has a parameter type the instrument cannot generate."""


def _offsets(t: Type, longest: int) -> list[Arg] | None:
    if not isinstance(t, PrimitiveType) or t.name not in ("Nat", "Int"):
        return None
    if longest >= 0:
        values = list(range(longest + 2))
    else:
        values = list(CODES)
    return [(str(v), v) for v in values]


def _string_axes(params: tuple[Type, ...]) -> list[list[Arg]]:
    axes: list[list[Arg]] = []
    first = True
    for t in params:
        if t == PrimitiveType("String"):
            pool = TEXTS if first else OTHERS
            first = False
            axes.append([(_lit(s), s) for s in pool])
        else:
            axes.append([("", None)])
    return axes


@functools.cache
def cells(name: str) -> tuple[Cell, ...]:
    """Every call of *name* the instrument makes, in order."""
    params = BUILTINS[name].signature.params
    has_string = PrimitiveType("String") in params
    others: dict[int, list[Arg]] = {}
    for i, t in enumerate(params):
        if t == PrimitiveType("String") or _offsets(t, 0) is not None:
            continue
        values = _non_string(t)
        if values is None:
            raise NoGenerator(f"{name}: no generator for a parameter of {t}")
        others[i] = values
    out: list[Cell] = []
    for strings in product(*_string_axes(params)):
        longest = max((_u8(v) for (_e, v) in strings if isinstance(v, str)),
                      default=0) if has_string else -1
        axes: list[list[Arg]] = []
        for i, t in enumerate(params):
            if t == PrimitiveType("String"):
                axes.append([strings[i]])
            elif i in others:
                axes.append(others[i])
            else:
                offsets = _offsets(t, longest)
                assert offsets is not None
                axes.append(offsets)
        for combo in product(*axes):
            out.append((tuple(e for e, _v in combo),
                        tuple(v for _e, v in combo)))
    return tuple(out)


def _admitted(name: str, values: tuple[object, ...]) -> bool:
    """Whether the built-in's declared `requires` admits the call: the
    clause read by the domain differential's oracle."""
    if BUILTINS[name].domain is None:
        return True
    from tests.test_builtin_domain_differential import _read

    holds, _used = _read(name)
    return holds(values)


# ---------------------------------------------------------------------------
# The check, written as Vera
# ---------------------------------------------------------------------------

def _text(t: Type) -> str:
    if isinstance(t, PrimitiveType):
        return t.name
    assert isinstance(t, AdtType), t
    if not t.type_args:
        return t.name
    return f"{t.name}<{', '.join(_text(a) for a in t.type_args)}>"


def _mangle(t: Type) -> str:
    if isinstance(t, PrimitiveType):
        return t.name.lower()
    assert isinstance(t, AdtType), t
    if not t.type_args:
        return t.name.lower()
    return t.name.lower() + "_" + "_".join(_mangle(a) for a in t.type_args)


#: How deep the walkers read a value: a data value nested deeper than this
#: reads as ill-formed, so a value too deep to read fails rather than pass.
DEPTH = 12


def _walkers(root: Type) -> str:
    """`ok_<type>_<depth>` for *root* and every type a value of it holds:
    true when every `String` in the value survives the round trip.  A
    walker calls only walkers of a smaller depth, so none is recursive (a
    recursive function needs a measure, spec section 5.6); at depth 0 a
    type that can hold a `String` reads as false."""
    done: dict[str, str] = {}

    def walker(t: Type, depth: int) -> str:
        if t == PrimitiveType("String") or not holds_string(t):
            depth = DEPTH
        m = f"{_mangle(t)}_{depth}"
        if m in done:
            return f"ok_{m}"
        done[m] = ""
        x = _text(t)
        head = (f"private fn ok_{m}(@{x} -> @Bool)\n"
                "  requires(true)\n  ensures(true)\n  effects(pure)\n")
        d = depth - 1
        if not holds_string(t):
            body = "true"
        elif t == PrimitiveType("String"):
            body = ("match bytes_to_string(string_to_bytes(@String.0)) {\n"
                    "    Ok(@String) -> @String.0 == @String.1,\n"
                    "    Err(@String) -> false\n  }")
        elif depth == 0:
            body = "false"
        elif isinstance(t, AdtType) and t.name == "Array":
            (e,) = t.type_args
            body = (f"array_all(@{x}.0, fn(@{_text(e)} -> @Bool) "
                    f"effects(pure) {{ {walker(e, d)}(@{_text(e)}.0) }})")
        elif isinstance(t, AdtType) and t.name == "Option":
            (e,) = t.type_args
            body = (f"match @{x}.0 {{\n    Some(@{_text(e)}) -> "
                    f"{walker(e, d)}(@{_text(e)}.0),\n    None -> true\n  }}")
        elif isinstance(t, AdtType) and t.name == "Result":
            a, b = t.type_args
            body = (f"match @{x}.0 {{\n"
                    f"    Ok(@{_text(a)}) -> {walker(a, d)}(@{_text(a)}.0),\n"
                    f"    Err(@{_text(b)}) -> {walker(b, d)}(@{_text(b)}.0)\n  }}")
        elif isinstance(t, AdtType) and t.name == "Map":
            k, v = t.type_args
            body = (f"array_all(map_keys(@{x}.0), fn(@{_text(k)} -> @Bool) "
                    f"effects(pure) {{ {walker(k, d)}(@{_text(k)}.0) }}) && "
                    f"array_all(map_values(@{x}.0), fn(@{_text(v)} -> @Bool) "
                    f"effects(pure) {{ {walker(v, d)}(@{_text(v)}.0) }})")
        elif isinstance(t, AdtType) and not t.type_args:
            arms = []
            for ctor, fields in _data_types()[t.name]:
                if not fields:
                    arms.append(f"    {ctor} -> true")
                    continue
                texts = [_text(f) for f in fields]
                checks = []
                for j, f in enumerate(fields):
                    later = sum(1 for u in texts[j + 1:] if u == texts[j])
                    checks.append(f"{walker(f, d)}(@{texts[j]}.{later})")
                binds = ", ".join(f"@{s}" for s in texts)
                arms.append(f"    {ctor}({binds}) -> {' && '.join(checks)}")
            body = "match @" + x + ".0 {\n" + ",\n".join(arms) + "\n  }"
        else:  # pragma: no cover — a result type the walker cannot read
            raise NoGenerator(f"no walker for {x}")
        done[m] = f"{head}{{\n  {body}\n}}\n"
        return f"ok_{m}"

    walker(root, DEPTH)
    return "\n".join(done.values())


def _root_walker(t: Type) -> str:
    return f"ok_{_mangle(t)}_{DEPTH}"


_HELPERS = """\
private fn byte_of(@Byte -> @Byte)
  requires(true)
  ensures(@Byte.result == @Byte.0)
  effects(pure)
{
  @Byte.0
}

private fn to_byte(@Int -> @Byte)
  requires(true)
  ensures(true)
  effects(pure)
{
  match int_to_byte(@Int.0) {
    Some(@Byte) -> @Byte.0,
    None -> byte_of(0)
  }
}

private fn bytes_of(@Array<Int> -> @Array<Byte>)
  requires(true)
  ensures(true)
  effects(pure)
{
  array_map(@Array<Int>.0, fn(@Int -> @Byte) effects(pure) { to_byte(@Int.0) })
}
"""


def _parsed_helpers(calls: str) -> str:
    """The parsing helpers *calls* names: a helper no call needs would put
    its parser's host family in a program that runs where that family is
    not hosted (`--target wasi-p2` hosts `IO` and `Random`)."""
    return "".join(
        f"private fn {helper}(@String -> @{t})\n"
        "  requires(true)\n  ensures(true)\n  effects(pure)\n"
        f"{{\n  match {parser}(@String.0) {{\n"
        f"    Ok(@{t}) -> @{t}.0,\n"
        f"    Err(@String) -> {_FALLBACK[t]}\n  }}\n}}\n\n"
        for t, (helper, parser) in _PARSED.items()
        if helper != parser and f"{helper}(" in calls)


#: Calls per program: every call interns its texts, and a module whose
#: data does not fit its first page does not instantiate.
CHUNK = 60


@functools.cache
def _run_cells(name: str, part: str) -> tuple[int, ...]:
    """The indices of *name*'s cells its declared `requires` admits: those
    no undecided rule touches (*part* ``"decided"``), or those whose result
    an undecided member's oracle says is not UTF-8 (``"undecided"``)."""
    undecided = UNDECIDED.get(name)
    return tuple(
        i for i, (_e, values) in enumerate(cells(name))
        if _admitted(name, values)
        and (undecided is not None and undecided[1](values)) == (part == "undecided"))


def chunks(name: str, part: str) -> int:
    n = len(_run_cells(name, part))
    return (n + CHUNK - 1) // CHUNK


def program(name: str, part: str, chunk: int) -> str:
    """The program that calls *name* on chunk *chunk* of its admitted cells
    and prints, for each, `1` where every `String` in the result survives
    the round trip and `0` where one does not."""
    ret = BUILTINS[name].signature.ret
    walker = _root_walker(ret)
    chosen = _run_cells(name, part)[chunk * CHUNK:(chunk + 1) * CHUNK]
    fns = []
    prints = []
    for k, i in enumerate(chosen):
        exprs, _values = cells(name)[i]
        fns.append(
            f"private fn c{k}(@Unit -> @String)\n"
            "  requires(true)\n  ensures(true)\n  effects(pure)\n"
            f"{{\n  if {walker}({name}({', '.join(exprs)})) then {{ \"1\" }} "
            "else { \"0\" }\n}\n")
        prints.append(f"c{k}(())")
    main = ("public fn main(@Unit -> @Unit)\n"
            "  requires(true)\n  ensures(true)\n  effects(<IO>)\n"
            f"{{\n  IO.print(string_join([{', '.join(prints)}], \"\"))\n}}\n")
    return "\n".join([_HELPERS, _parsed_helpers("".join(fns)), _walkers(ret),
                      *fns, main])


@functools.cache
def _compiled(name: str, part: str, chunk: int) -> CompileResult:
    compiled = pipeline.compile(program(name, part, chunk),
                                file=f"utf8_{name}_{part}_{chunk}.vera")
    assert compiled.ok, [d.description for d in compiled.diagnostics][:3]
    return compiled.result


def _stdout(result: CompileResult, runtime: str, tmp: Path) -> str:
    if runtime == "native":
        ran = pipeline.run(result, budget_s=300)
        assert ran.trap is None, ran.trap
        return ran.stdout
    if runtime == "wasi-p2":
        try:
            return execute_wasi_p2(result).stdout
        except ValueError as refused:
            # A member that is itself a host function of a family the WASI
            # host does not implement (`regex`) runs nowhere
            # there: no WASI program can call it.
            if "does not support the following host famil" not in str(refused):
                raise
            pytest.skip(str(refused))
    wasm = tmp / "cell.wasm"
    wasm.write_bytes(result.wasm_bytes)
    proc = subprocess.run(
        harness_command(wasm), capture_output=True, text=True,
        encoding="utf-8", timeout=300, check=False)
    assert proc.returncode == 0, proc.stderr[-2000:]
    envelope = json.loads(proc.stdout)
    assert envelope["error"] is None, envelope
    return str(envelope["stdout"])


def ill_formed(name: str, part: str, chunk: int, out: str) -> list[str]:
    """The calls of chunk *chunk* whose result holds a `String` that is not
    UTF-8, as the call is written."""
    flags = out.strip()
    chosen = _run_cells(name, part)[chunk * CHUNK:(chunk + 1) * CHUNK]
    assert len(flags) == len(chosen) and set(flags) <= {"0", "1"}, out[:200]
    return [f"{name}({', '.join(cells(name)[i][0])})"
            for i, flag in zip(chosen, flags, strict=True) if flag == "0"]


# ---------------------------------------------------------------------------
# The undecided members: each needs a rule nobody has decided (#509)
# ---------------------------------------------------------------------------

class IllFormedResult(Exception):
    """A chunk whose programs compiled and ran, every call reporting, and
    some call's result held a `String` that is not UTF-8: the one outcome
    an `UNDECIDED` expected failure accepts.  A compile failure, a trap, a
    harness error or unreadable output fails as itself."""


#: A member whose result no decided rule makes UTF-8, by the rule it needs
#: and the calls whose result is not.  Each is a strict xfail that accepts
#: `IllFormedResult` alone: a fix that lands turns its cells green and
#: reddens the mark.  Spec section 2.2 names these members as not yet
#: covered, and `test_the_spec_names_the_undecided_members` holds the two
#: to one set.  It is empty: `url_decode`, the last member, holds its
#: bytes to `bytes_to_string` (#509).
UNDECIDED: dict[str, tuple[str, Callable[[tuple[object, ...]], bool]]] = {}


# ---------------------------------------------------------------------------
# The matrix
# ---------------------------------------------------------------------------

RUNTIMES = ["native", pytest.param("browser", marks=needs_node), "wasi-p2"]


def _chunk_cells() -> Iterator[object]:
    for name in MEMBERS:
        for part in ("decided", "undecided"):
            try:
                count = chunks(name, part)
            except NoGenerator:
                break  # `test_every_member_has_generated_arguments` names it
            marks = ([pytest.mark.xfail(strict=True, raises=IllFormedResult,
                                        reason=UNDECIDED[name][0])]
                     if part == "undecided" and name in UNDECIDED else [])
            for chunk in range(count):
                yield pytest.param(name, part, chunk,
                                   id=f"{name}-{part}-{chunk}", marks=marks)


@pytest.mark.parametrize("runtime", RUNTIMES)
@pytest.mark.parametrize(("name", "part", "chunk"), list(_chunk_cells()))
def test_every_string_in_the_result_is_utf8(
        name: str, part: str, chunk: int, runtime: str, tmp_path: Path) -> None:
    out = _stdout(_compiled(name, part, chunk), runtime, tmp_path)
    bad = ill_formed(name, part, chunk, out)
    if bad:
        raise IllFormedResult(bad)


def test_every_member_has_generated_arguments() -> None:
    """A member the instrument cannot call is an error naming it."""
    missing = []
    for name in MEMBERS:
        try:
            if not cells(name):
                missing.append(f"{name}: no cells")
        except NoGenerator as exc:
            missing.append(str(exc))
    assert missing == []


def test_the_members_are_read_from_the_registry() -> None:
    """The class as the registry states it: the known members and the
    built-ins that put a `String` inside a data type are in it, and a
    built-in whose result holds none, or holds one only through a type
    variable, is not."""
    for name in ("string_slice", "string_from_char_code", "string_reverse",
                 "string_chars", "base64_decode", "url_parse", "md_parse",
                 "html_query", "json_get", "string_pad_start"):
        assert name in MEMBERS, name
    for name in ("string_length", "string_char_code", "array_map",
                 "option_unwrap_or", "decimal_add"):
        assert name not in MEMBERS, name


#: The sentence of spec section 2.2 that names the members not yet covered.
_OPEN_SENTENCE = "The pure built-ins not yet covered"
_SPEC_TYPES = Path(__file__).resolve().parent.parent / "spec" / "02-types.md"


def spec_open_members(text: str) -> set[str]:
    """The built-ins spec section 2.2 names as not yet covered: every name
    in backticks from `_OPEN_SENTENCE` to the end of its paragraph, its
    issue link aside.  A section with no such sentence names none."""
    start = text.find(_OPEN_SENTENCE)
    if start < 0:
        return set()
    end = text.find("\n\n", start)
    paragraph = text[start:] if end < 0 else text[start:end]
    return set(re.findall(r"`([a-z0-9_]+)`", paragraph))


def test_the_spec_names_the_undecided_members() -> None:
    """Spec section 2.2's list of the built-ins not yet covered is exactly
    `UNDECIDED`'s keys, so the qualification cannot outlive a fix, nor a
    new undecided member go unnamed (#509)."""
    named = spec_open_members(_SPEC_TYPES.read_text(encoding="utf-8"))
    assert named == set(UNDECIDED)


def test_the_open_list_reader_reads_the_paragraph_alone() -> None:
    """The reader takes the names after the sentence and stops at the
    paragraph's end."""
    text = ("`a_b` before.\n\nIntro. " + _OPEN_SENTENCE
            + " ([#509](u)): `x_y` and `z`.\n\nLater `w`.\n")
    assert spec_open_members(text) == {"x_y", "z"}
    assert spec_open_members("`a_b` before.\n\nLater `w`.\n") == set()


def test_offsets_reach_inside_every_character() -> None:
    """A `Nat` beside a `String` takes every offset of the longest string
    in the call and one past its end."""
    texts = {v for (_e, vs) in cells("string_slice") for v in vs
             if isinstance(v, str)}
    assert "aé€\U0001F600b" in texts
    offsets = {vs[1] for (_e, vs) in cells("string_slice")
               if vs[0] == "aé€\U0001F600b"}
    assert offsets == set(range(13))


# ---------------------------------------------------------------------------
# The reported instances (#509)
# ---------------------------------------------------------------------------

_REPRO = """\
public fn from_code(@Unit -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  string_from_char_code(200)
}

public fn cut(@Unit -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  string_slice("é x", 0, 1)
}

public fn whole(@Unit -> @Nat)
  requires(true)
  ensures(true)
  effects(pure)
{
  string_length(string_slice("é x", 0, 2))
}

public fn reversed(@Unit -> @Bool)
  requires(true)
  ensures(true)
  effects(pure)
{
  string_reverse("é") == "é" && string_reverse("aé€\U0001F600") == "\U0001F600€éa"
}

public fn chars(@Unit -> @Bool)
  requires(true)
  ensures(true)
  effects(pure)
{
  string_join(string_chars("é€"), "|") == "é|€"
}

public fn decoded(@Unit -> @Bool)
  requires(true)
  ensures(true)
  effects(pure)
{
  match base64_decode("/w==") {
    Ok(@String) -> false,
    Err(@String) -> @String.0 == "invalid UTF-8 at byte 0"
  }
}
"""


def test_repro_509_the_reported_instances() -> None:
    """The calls the report names.  The two that made a string of a byte no
    character is now stop at their declared `requires`, the verifier
    refusing the code it can show is not ASCII; `string_reverse` and
    `string_chars` work by character; `base64_decode` holds its bytes to
    `bytes_to_string`."""
    verified = pipeline.verify(_REPRO, file="repro_509.vera")
    statuses = {(o.fn_name, o.error_code, o.status)
                for o in verified.obligations if o.kind == "call_pre"}
    assert ("from_code", "E501", "violated") in statuses
    assert ("cut", "E532", "tier3") in statuses
    compiled = pipeline.compile(_REPRO, file="repro_509.vera")
    assert compiled.ok, [d.description for d in compiled.diagnostics][:3]
    for fn, builtin in (("from_code", "string_from_char_code"),
                        ("cut", "string_slice")):
        ran = pipeline.run(compiled, fn=fn)
        assert ran.trap is not None, fn
        assert f"Precondition violation in built-in {builtin}(" in str(ran.trap)
    assert pipeline.run(compiled, fn="whole").value == 2
    for fn in ("reversed", "chars", "decoded"):
        assert pipeline.run(compiled, fn=fn).value == 1, fn


@pytest.mark.parametrize(("code", "status"), [
    (127, "verified"), (128, "violated"), (129, "violated")])
def test_repro_509_the_ascii_bound_is_128(code: int, status: str) -> None:
    """`string_from_char_code` admits 127, the last ASCII code, and
    refuses 128 and 129, at the verifier and at run time."""
    source = ("public fn f(@Unit -> @Nat)\n  requires(true)\n  ensures(true)\n"
              f"  effects(pure)\n{{\n  string_length(string_from_char_code({code}))\n}}\n")
    verified = pipeline.verify(source, file=f"ascii_{code}.vera")
    assert [o.status for o in verified.obligations
            if o.kind == "call_pre"] == [status]
    ran = pipeline.run(pipeline.compile(source, file=f"ascii_{code}.vera"), fn="f")
    if status == "verified":
        assert ran.trap is None and ran.value == 1
    else:
        assert ran.trap is not None
        assert "Precondition violation in built-in string_from_char_code(" in str(ran.trap)


#: The bytes the decided rule for `byte_to_string` is read at (#509): the
#: ends, an ASCII letter, the first byte that is no ASCII character, the
#: lead byte of `é`, and the largest byte.
_BYTE_TEXTS = (0, 65, 128, 195, 255)

_BYTE_REPRO = """\
private fn b(@Int -> @Byte)
  requires(true)
  ensures(true)
  effects(pure)
{
  match int_to_byte(@Int.0) {
    Some(@Byte) -> @Byte.0,
    None -> 0
  }
}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
""" + "".join(
    f"  IO.print(string_concat(byte_to_string(b({v})), \"|\"));\n"
    f"  IO.print(\"\\(b({v}))|\");\n" for v in _BYTE_TEXTS) + "  ()\n}\n"


@pytest.mark.parametrize("runtime", RUNTIMES)
def test_repro_509_byte_to_string_is_the_decimal_text(
        runtime: str, tmp_path: Path) -> None:
    """`byte_to_string(b)` is the decimal text of `b`'s value, as
    `nat_to_string` gives for the same number, and so is a `Byte`
    interpolated into a string: ASCII for every byte, where it was the one
    byte `b` alone, a string that is not UTF-8 from 128 on (#509)."""
    compiled = pipeline.compile(_BYTE_REPRO, file="byte_text_509.vera")
    assert compiled.ok, [d.description for d in compiled.diagnostics][:3]
    out = _stdout(compiled.result, runtime, tmp_path)
    want = "".join(f"{v}|{v}|" for v in _BYTE_TEXTS)
    assert out == want


#: The sentence `url_decode` gives for escapes that decode to bytes that are
#: not UTF-8, and the one it gives for a malformed escape (spec 9.6.17).
URL_NOT_UTF8 = "invalid UTF-8 after percent-decoding"
URL_BAD_ESCAPE = "invalid percent-encoding"

_URL_REPRO = """\
private fn shown(@Result<String, String> -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @Result<String, String>.0 {
    Ok(@String) -> string_concat("Ok:", @String.0),
    Err(@String) -> string_concat("Err:", @String.0)
  }
}

public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
  IO.print(string_concat(shown(url_decode("%FF")), "|"));
  IO.print(string_concat(shown(url_decode("%FF%ZZ")), "|"));
  IO.print(string_concat(shown(url_decode("%C3%A9")), "|"))
}
"""


@pytest.mark.parametrize("runtime", ["native", "wasi-p2"])
def test_repro_509_url_decode_of_bytes_that_are_not_utf8_is_err(
        runtime: str, tmp_path: Path) -> None:
    """`url_decode("%FF")` decoded to `Ok` of the one byte `FF`, a `String`
    that is not UTF-8.  It is `Err`; a malformed escape is reported before
    the bytes are validated, so `"%FF%ZZ"` is the escape's `Err`; and an
    escaped character of two bytes still decodes (#509)."""
    compiled = pipeline.compile(_URL_REPRO, file="url_repro_509.vera")
    assert compiled.ok, [d.description for d in compiled.diagnostics][:3]
    out = _stdout(compiled.result, runtime, tmp_path)
    assert out == f"Err:{URL_NOT_UTF8}|Err:{URL_BAD_ESCAPE}|Ok:é|"


# ---------------------------------------------------------------------------
# The pads' fill is one ASCII character (#509)
# ---------------------------------------------------------------------------

#: The fills the pads' domain is read at: none, one ASCII character, two,
#: and one character of two bytes.  Only the second is admitted.
_PAD_FILLS = ("", "a", "ab", "\u00e9")


def _pad_program(name: str, fill: str) -> str:
    """A pad whose fill reaches it through a parameter, so the verifier's
    verdict on a literal plays no part in what runs."""
    return ("private fn pad(@String -> @String)\n"
            "  requires(true)\n  ensures(true)\n  effects(pure)\n"
            f"{{\n  {name}(\"x\", 4, @String.0)\n}}\n\n"
            "public fn main(@Unit -> @Unit)\n"
            "  requires(true)\n  ensures(true)\n  effects(<IO>)\n"
            f"{{\n  IO.print(pad({_lit(fill)}))\n}}\n")


def _outcome(result: CompileResult, runtime: str,
             tmp: Path) -> tuple[str | None, str | None]:
    """What `main` printed, or the message it stopped with."""
    if runtime == "native":
        ran = pipeline.run(result)
        return (None, str(ran.trap)) if ran.trap is not None else (ran.stdout, None)
    if runtime == "wasi-p2":
        try:
            return execute_wasi_p2(result).stdout, None
        except WasmTrapError as trap:
            return None, str(trap)
    wasm = tmp / "pad.wasm"
    wasm.write_bytes(result.wasm_bytes)
    proc = subprocess.run(
        harness_command(wasm), capture_output=True, text=True,
        encoding="utf-8", timeout=120, check=False)
    assert proc.returncode == 0, proc.stderr[-2000:]
    envelope = json.loads(proc.stdout)
    if envelope["error"] is not None:
        return None, str(envelope["error"])
    return str(envelope["stdout"]), None


@pytest.mark.parametrize("runtime", RUNTIMES)
@pytest.mark.parametrize("fill", _PAD_FILLS, ids=["empty", "a", "ab", "e-acute"])
@pytest.mark.parametrize("name", ["string_pad_start", "string_pad_end"])
def test_a_pad_admits_one_ascii_character_alone(
        name: str, fill: str, runtime: str, tmp_path: Path) -> None:
    """A fill of one ASCII character pads; an empty fill, a fill of two
    characters and a fill of one character of two bytes stop at the
    declared `requires`, on every runtime."""
    compiled = pipeline.compile(_pad_program(name, fill), file="pad_509.vera")
    assert compiled.ok, [d.description for d in compiled.diagnostics][:3]
    out, stopped = _outcome(compiled.result, runtime, tmp_path)
    if fill == "a":
        assert stopped is None
        assert out == ("aaax" if name == "string_pad_start" else "xaaa")
    else:
        assert out is None
        assert stopped is not None and f"built-in {name}(" in stopped, stopped


_PAD_REPRO = """\
public fn start(@Unit -> @Nat)
  requires(true)
  ensures(true)
  effects(pure)
{
  string_length(string_pad_start("", 1, "\u00e9"))
}

public fn end(@Unit -> @Nat)
  requires(true)
  ensures(true)
  effects(pure)
{
  string_length(string_pad_end("ab", 5, "\u00e9"))
}
"""


def test_repro_509_a_pad_by_a_character_of_two_bytes_is_refused() -> None:
    """The two calls whose pad ended inside `\u00e9`, a string that is not
    UTF-8: the verifier refutes the fill's `requires`, and the run stops at
    it rather than return the cut byte."""
    verified = pipeline.verify(_PAD_REPRO, file="pad_repro_509.vera")
    assert sorted((o.fn_name, o.status, o.error_code)
                  for o in verified.obligations if o.kind == "call_pre") == [
        ("end", "violated", "E501"), ("start", "violated", "E501")]
    compiled = pipeline.compile(_PAD_REPRO, file="pad_repro_509.vera")
    assert compiled.ok, [d.description for d in compiled.diagnostics][:3]
    for fn, builtin in (("start", "string_pad_start"), ("end", "string_pad_end")):
        ran = pipeline.run(compiled, fn=fn)
        assert ran.trap is not None, fn
        assert f"Precondition violation in built-in {builtin}(" in str(ran.trap)
