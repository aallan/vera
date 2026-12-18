"""#1502 review: a data type's sort is never a synthesized sort, whatever
the program names it.

The verifier mints three kinds of sort (``vera.smt.SortKind``): a data
type's (a declared or built-in data type, or a ``Tuple``), an ``Array``'s
carrier and a ``Map``'s or ``Set``'s carrier.  It caches each under a
key, and the keys were one string namespace: a data type with no type
arguments is keyed by its bare name and an array by ``Array_<element>``.
So in a program that declares ``data Array_Int``, whichever of the data
type and ``Array<Int>`` was asked for first gave its sort to the other.
With the array first, `Array<Array_Int>` was taken for an array of arrays,
eight bytes an element where code generation lays a data type out in four,
and ``array_length`` was proved below 2^28 where an array of it can hold
2^29 - 1 elements.  With the data type first, ``Array<Int>`` was a data
type's sort, and its index and length facts were lost.

The class is every name a program can give a type, a constructor, an
alias or a type parameter that spells a key the verifier synthesizes.  The
names are generated here from the keys a context caches for a range of
element types, and those that the grammar's ``UPPER_IDENT`` admits are
crossed with the four places a name can be written and with which is
asked for first.  Each cell asserts that a data type so named has a sort
of its own, of the data kind, and that every verdict on the program is the
verdict on the same program with the name changed.
"""

from __future__ import annotations

import functools
import re
from pathlib import Path

import pytest
import z3

from tests import pipeline
from vera.environment import AdtInfo, ConstructorInfo, TypeEnv
from vera.heap_layout import POINTER_BYTES, element_bytes, is_pair_name, length_limit
from vera.smt import SmtContext
from vera.types import AdtType, PrimitiveType, Type

pytestmark = pytest.mark.matrix(decides=["vera/smt.py"])

ROOT = Path(__file__).resolve().parent.parent
FILE = "sort_kinds.vera"

#: The element types whose sorts the names are generated from: every
#: primitive with a sort, a declared data type, built-in data types, a
#: tuple, a future, nested arrays and the two projected containers.
ELEMENTS = ("Int", "Nat", "Bool", "Float64", "String", "Box", "Option<Int>",
            "Tuple<Int, Bool>", "Future<Int>", "Array<Int>", "Array<Box>",
            "Map<Int, Bool>", "Set<Int>")

_BOX = AdtInfo(name="Box", type_params=(), constructors={
    "Box": ConstructorInfo(name="Box", parent_type="Box",
                           parent_type_params=(),
                           field_types=(PrimitiveType("Int"),))})


def _type(text: str) -> Type:
    """The type *text* spells: a primitive, or a head with arguments."""
    text = text.strip()
    if "<" not in text:
        if text in ("Int", "Nat", "Bool", "Float64", "String", "Byte"):
            return PrimitiveType(text)
        return AdtType(text, ())
    head, rest = text.split("<", 1)
    args, depth, start = [], 0, 0
    inner = rest[:-1]
    for i, ch in enumerate(inner):
        depth += ch == "<"
        depth -= ch == ">"
        if ch == "," and depth == 0:
            args.append(inner[start:i])
            start = i + 1
    args.append(inner[start:])
    return AdtType(head, tuple(_type(a) for a in args))


def _context(*extra: AdtInfo) -> SmtContext:
    """A context holding every built-in data type, ``Box`` and *extra*, as
    the verifier registers a program's (``ContractVerifier``)."""
    ctx = SmtContext()
    for info in (*TypeEnv().data_types.values(), _BOX, *extra):
        ctx.register_adt(info)
    return ctx


def _key_text(key: object) -> str:
    """A cache key's spelling: the name part of a kind-tagged key."""
    return key[1] if isinstance(key, tuple) else str(key)


def _upper_ident() -> re.Pattern[str]:
    """The grammar's own rule for a type, constructor or alias name."""
    grammar = (ROOT / "vera" / "grammar.lark").read_text(encoding="utf-8")
    found = re.search(r"^UPPER_IDENT:\s*/(.+)/\s*$", grammar, re.M)
    assert found is not None
    return re.compile(found.group(1))


def _synthesized_keys() -> dict[str, str]:
    """Every key a context caches for a sort it synthesizes (any sort that
    is not a data type's), by the element type whose request made it."""
    out: dict[str, str] = {}
    for elem in ELEMENTS:
        for text in (f"Array<{elem}>", elem):
            ctx = _context()
            before = dict(ctx._z3_sorts)
            sort = ctx._value_sort(_type(text))
            assert sort is not None, text
            for key, made in ctx._z3_sorts.items():
                if key in before or isinstance(made, z3.DatatypeSortRef):
                    continue
                out.setdefault(_key_text(key), _element_of(text, made, ctx))
    return out


def _element_of(text: str, made: z3.SortRef, ctx: SmtContext) -> str:
    """The array element type a synthesized key was made for (*text* when
    it names an array whose own sort is *made*, its element otherwise)."""
    ty = _type(text)
    while isinstance(ty, AdtType) and ty.name == "Array":
        if ctx._value_sort(ty).eq(made):
            return _spell(ty.type_args[0])
        ty = ty.type_args[0]
    return text


def _spell(ty: Type) -> str:
    if isinstance(ty, PrimitiveType):
        return ty.name
    assert isinstance(ty, AdtType)
    if not ty.type_args:
        return ty.name
    return f"{ty.name}<{', '.join(_spell(a) for a in ty.type_args)}>"


KEYS = _synthesized_keys()
#: The synthesized keys a program can spell as a name, each with the
#: element type of the array whose sort it keys.
NAMES = {k: e for k, e in sorted(KEYS.items()) if _upper_ident().fullmatch(k)}

FORMS = ("data", "constructor", "alias", "type-parameter")
ORDERS = ("builtin-first", "name-first")


def test_the_generator_reaches_the_reported_name_and_every_spellable_kind() -> None:
    assert "Array_Int" in NAMES
    assert {"Array_Array_Int", "Array_Box", "Array_String"} <= set(NAMES)
    # The container carriers are keyed by a spelling no name can have.
    assert any(k.startswith("Map<") for k in KEYS)
    assert not any(k.startswith(("Map<", "Set<")) for k in NAMES)


# =====================================================================
# The sorts: a data type named like a synthesized key has its own
# =====================================================================


def _named_data(name: str) -> AdtInfo:
    return AdtInfo(name=name, type_params=(), constructors={
        f"Mk{name}": ConstructorInfo(name=f"Mk{name}", parent_type=name,
                                     parent_type_params=(),
                                     field_types=(PrimitiveType("Int"),))})


def _sorts(name: str, order: str) -> tuple[SmtContext, z3.SortRef, z3.SortRef]:
    ctx = _context(_named_data(name))
    builtin = AdtType("Array", (_type(NAMES[name]),))
    data = AdtType(name, ())
    if order == "builtin-first":
        made = ctx._value_sort(builtin)
        own = ctx._value_sort(data)
    else:
        own = ctx._value_sort(data)
        made = ctx._value_sort(builtin)
    assert made is not None and own is not None
    return ctx, made, own


@pytest.mark.parametrize("order", ORDERS)
@pytest.mark.parametrize("name", list(NAMES))
def test_a_data_type_named_like_a_synthesized_key_has_a_sort_of_its_own(
    name: str, order: str,
) -> None:
    ctx, made, own = _sorts(name, order)
    assert not made.eq(own)
    assert isinstance(own, z3.DatatypeSortRef)
    assert not isinstance(made, z3.DatatypeSortRef)
    element = ctx._value_sort(_type(NAMES[name]))
    assert ctx._get_element_sort_for_array(made).eq(element)
    assert ctx._get_element_sort_for_array(own) is None


# =====================================================================
# The verdicts: a program's are its renamed twin's
# =====================================================================

_SIZED = ("Int", "Nat", "Bool", "Float64", "String")


def _program(name: str, form: str, order: str, elem: str) -> str:
    """A program that writes *name* in *form*, with the array of *elem*
    whose sort *name* spells asked for before it or after it."""
    decls = "private data Box { Box(Int) }\n"
    ty, ctor = "Box", "Box"
    if form == "data":
        decls += f"private data {name} {{ Mk{name}(Int) }}\n"
        ty, ctor = name, f"Mk{name}"
    elif form == "constructor":
        decls += f"private data Holder {{ {name}(Int) }}\n"
        ty, ctor = "Holder", name
    elif form == "alias":
        decls += f"type {name} = Box;\n"
        ty = name
    arr = f"@Array<{elem}>"
    params = [arr, f"@{ty}"]
    if order == "name-first":
        params.reverse()
    p = ", ".join(params)
    size = (element_bytes(elem, pair=is_pair_name(elem))
            if elem in _SIZED else 1)

    def fn(sig: str, ens: str, body: str, req: str = "true") -> str:
        return (f"private fn {sig}\n  requires({req})\n  ensures({ens})\n"
                f"  effects(pure)\n{{\n  {body}\n}}\n")

    out = decls
    out += fn(f"bound({p}, @Array<{ty}> -> @Bool)",
              f"array_length(@Array<{ty}>.0) < "
              f"{length_limit(POINTER_BYTES) // 2}", "true")
    out += fn(f"elem_bound({p} -> @Bool)",
              f"array_length({arr}.0) < {length_limit(size)}", "true")
    out += fn(f"ctor_ok({p}, @Int -> @Int)", "@Int.result == @Int.0 + 1",
              f"match {ctor}(@Int.0 + 1) {{\n    {ctor}(@Int) -> @Int.0\n  }}")
    out += fn(f"ctor_bad({p}, @Int -> @Int)", "@Int.result == @Int.0",
              f"match {ctor}(@Int.0 + 1) {{\n    {ctor}(@Int) -> @Int.0\n  }}")
    out += fn(f"index_ok({p} -> @Bool)", "true",
              f"let @{elem} = {arr}.0[0];\n  true",
              req=f"array_length({arr}.0) > 0")
    if form == "type-parameter":
        out += (f"private forall<{name}> fn tp({arr}, @Array<{name}> -> @Bool)\n"
                f"  requires(true)\n  ensures(array_length(@Array<{name}>.0) < "
                f"{length_limit(POINTER_BYTES) // 2})\n  effects(pure)\n"
                "{\n  true\n}\n")
    return out


RENAMED = "Zq"


def _verdicts(source: str) -> list[tuple[str, str, str, str]]:
    verified = pipeline.verify(source, file=FILE)
    assert verified.ran, verified.checked.errors
    return sorted((o.fn_name, str(o.kind), str(o.status), o.error_code)
                  for o in verified.obligations)


@functools.cache
def _renamed_verdicts(name: str, form: str, order: str) -> tuple:
    source = _program(name, form, order, NAMES[name])
    return tuple(_verdicts(re.sub(rf"\b{re.escape(name)}\b", RENAMED, source)))


@pytest.mark.parametrize("order", ORDERS)
@pytest.mark.parametrize("form", FORMS)
@pytest.mark.parametrize("name", list(NAMES))
def test_a_name_spelled_like_a_synthesized_key_changes_no_verdict(
    name: str, form: str, order: str,
) -> None:
    source = _program(name, form, order, NAMES[name])
    assert tuple(_verdicts(source)) == _renamed_verdicts(name, form, order)


# =====================================================================
# The repro and the mutant
# =====================================================================

_REPRO = """\
private data Array_Int { MkA(Int) }

private fn f(@Array<Int>, @Array<Array_Int> -> @Bool)
  requires(true)
  ensures(array_length(@Array<Array_Int>.0) < 268435456)
  effects(pure)
{
  true
}
"""


def _repro_holds() -> bool:
    """Whether the length bound on an array of the data type named
    ``Array_Int`` is stated with a data type's element size: an array of
    pointers can hold 2^29 - 1, so a proof below 2^28 is false."""
    verified = pipeline.verify(_REPRO, file=FILE)
    assert verified.ran, verified.checked.errors
    return "E500" in {d.error_code for d in verified.errors}


def test_repro_an_array_of_a_data_type_named_array_int_is_not_bounded_as_pairs() -> None:
    assert _repro_holds()


def test_repro_the_sort_namespaces_merged_again_is_caught(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Every kind keyed in one namespace again: the repro proves the false
    bound."""
    import vera.smt as smt
    monkeypatch.setattr(smt, "_cache_key",
                        lambda kind, name: (smt.SortKind.DATA, name))
    assert not _repro_holds()
