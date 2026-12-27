"""A narrowing is never proved from the fact its own reader reads (#1897).

A `match` arm that binds a component of a composite takes the component's
declared refinement as a fact (`ContractVerifier._subpattern_source_facts`),
read off the scrutinee's declared type, and the SMT layer asserts it into the
solver's base context while it translates the body (`_translate_match`).  A
slot bound by a narrowing (`let @Tuple<Small, Int> = @Tuple<Int, Int>.0`)
holds the source value's own term, so that fact is the goal of the
narrowing's own `refine_bind`, asserted before the binding walk asks it.  The
narrowing was recorded `verified`, and so was every other obligation over the
same term (an `ensures`, a call's precondition, a second narrowing of the same
value at a call, a `put`, a return); a payload no boundary checks reached its
reader with every gate green.

THE RULE.  A producer's own obligation is discharged without the fact it
publishes (spec §6.2.5, §2.6.4).  A narrowing row below a type's head (the
table lists one exactly where the value's own type does not state the
refinement its position writes) is the producer of every fact a reader takes
off that type, so the translation records the narrowed value
(`ContractVerifier._note_narrowing`): at the row's value, at the component a
binder row takes apart, at the stand-in a walk binds where it cannot read the
value, at a join whose leaf narrows, and at a built-in's result over a
narrowed value (a store, a read back out of it).  The one gate every reader
asks, `_established_facts`, withholds a fact over a term that holds a
narrowed value, as it withholds a disclosed producer's: offered only on a
second attempt, so a goal that needs it is Tier 3 (E534, E532), and the
narrowing's own query (`check_valid`'s *own*) is offered it on no attempt, so
a narrowing nothing else establishes is refuted (E505) or left to its check.

THE INSTRUMENT.  The generated matrix crosses where the narrowed value comes
from (a parameter, a call's result, a `let`-bound slot, a `match` binder, a
destructured component, an `if` join, a handler clause's parameter, a
`handle`'s value), where it narrows (a `let`, a constructor field, a tuple
component, a `State` `put`, a call argument, an `apply_fn` argument, a return,
a narrowing `match` binder, a destructured component), the shape
(`Tuple<Small, Int>`, `Option<Small>`, a data type `Wrap<Small>`, a nested
tuple), the reader (a binding sub-pattern at the base type, one at the
refined type, a wildcard, a destructure, none), where the reader stands (the
narrowed value itself, a `let` narrowing of the same value before the
position, or after it), and the predicate (one the solver decides, one
outside its fragment).  The value is 50 at every run, which `Small` refuses
under both predicates, so in every cell:

* no `refine_bind` record at the narrowing is `verified`;
* a run that delivers the value does so only where verification refuses the
  program or discloses the narrowing (`tier3_unguarded`, E506);
* the differential: every `verified` record of the program is `verified`
  again with every reader fact withheld (`_subpattern_source_facts` returning
  none), so no record rests on a reader's fact.

The narrowing `match` binder and the destructured component below a binder's
head have no record at all: they are #1542's, pinned here as they are (no
record) for the lane that adds them.
"""

from __future__ import annotations

import dataclasses
import itertools
import re
import sys
import textwrap
from collections import Counter
from dataclasses import dataclass
from typing import Any, Callable

import pytest
import z3

from tests import pipeline
from vera import ast, fold
from vera import smt as smt_mod
from vera import verifier as verifier_mod
from vera.reconcile import reconcile

# The modules that decide the class: the translation that records a narrowed
# value and asserts a reader's facts, and the verifier's gate, its hook and
# the narrowing discharges.
pytestmark = pytest.mark.matrix(
    decides=["vera/smt.py", "vera/verifier.py", "vera/obligations/table.py"])

FILE = "reader_fact_1897.vera"
VIOLATING = 50

PREDICATES = {
    "solver": "@Int.0 < 10",
    "outside": "string_length(int_to_string(@Int.0)) < 2",
}


@dataclass(frozen=True)
class Shape:
    refined: str
    base: str
    build: str
    valid: str
    bind: tuple[tuple[str, str], ...]
    ref: tuple[tuple[str, str], ...]
    wild: tuple[tuple[str, str], ...]
    destr: tuple[tuple[str, ...], str] | None


SHAPES = {
    "tuple": Shape(
        "Tuple<Small, Int>", "Tuple<Int, Int>", "Tuple(@Int.0, 0)",
        "Tuple(1, 0)",
        (("Tuple(@Int, @Int)", "@Int.1"),),
        (("Tuple(@Small, @Int)", "@Small.0"),),
        (("Tuple(_, @Int)", "1"),),
        (("let Tuple<@Int, @Int> = {E};",), "@Int.1")),
    "option": Shape(
        "Option<Small>", "Option<Int>", "Some(@Int.0)", "Some(1)",
        (("Some(@Int)", "@Int.0"), ("None", "0")),
        (("Some(@Small)", "@Small.0"), ("None", "0")),
        (("Some(_)", "1"), ("None", "0")),
        None),
    "data": Shape(
        "Wrap<Small>", "Wrap<Int>", "W(@Int.0)", "W(1)",
        (("W(@Int)", "@Int.0"),),
        (("W(@Small)", "@Small.0"),),
        (("W(_)", "1"),),
        None),
    "nested": Shape(
        "Tuple<Tuple<Small, Int>, Int>", "Tuple<Tuple<Int, Int>, Int>",
        "Tuple(Tuple(@Int.0, 0), 0)", "Tuple(Tuple(1, 0), 0)",
        (("Tuple(Tuple(@Int, @Int), _)", "@Int.1"),),
        (("Tuple(Tuple(@Small, @Int), _)", "@Small.0"),),
        (("Tuple(Tuple(_, @Int), _)", "1"),),
        (("let Tuple<@Tuple<Int, Int>, @Int> = {E};",
          "let Tuple<@Int, @Int> = @Tuple<Int, Int>.0;"), "@Int.1")),
}
SOURCES = ("param", "call", "let", "binder", "destructure", "ifjoin",
           "clause", "handleval")
POSITIONS = ("let", "field", "tcomp", "put", "call", "apply", "return",
             "mbind", "destrp")
READERS = ("bind", "ref", "wild", "destr", "none")
#: The binder positions below the head (#1542), whose programs carry a helper.
NO_RECORD_1542 = ("mbind", "destrp")


def _slot(t: str) -> str:
    return "@" + t


def _reader(shape: Shape, kind: str, expr: str,
            wrap: Callable[[str], str] = lambda p: p,
            wrap_bind: str | None = None) -> tuple[list[str], str] | None:
    """The statements reading *expr* (of the refined type) and the Int
    they leave, through a container pattern *wrap* where one is given."""
    if kind == "none":
        return [], "0"
    if kind == "destr":
        if shape.destr is None:
            return None
        stmts, res = shape.destr
        if wrap_bind is None:
            return [s.replace("{E}", expr) for s in stmts], res
        inner = " ".join(s.replace("{E}", _slot(shape.refined) + ".0")
                         for s in stmts)
        return ([f"let @Int = match {expr} {{ {wrap_bind} -> "
                 f"{{ {inner} {res} }} }};"], "@Int.0")
    arms = ", ".join(f"{wrap(p)} -> {r}" for p, r in getattr(shape, kind))
    return [f"let @Int = match {expr} {{ {arms} }};"], "@Int.0"


def _orders(position: str, reader: str) -> tuple[str, ...]:
    if reader == "none":
        return ("none",)
    if position in ("let", "mbind", "destrp"):
        return ("self",)
    if position in ("field", "tcomp"):
        return ("self", "pre", "post")
    if position == "return":
        return ("pre",)
    return ("pre", "post")


def _shift(expr: str, by: int) -> str:
    m = re.fullmatch(r"@Int\.(\d+)", expr)
    return f"@Int.{int(m.group(1)) + by}" if m else expr


@dataclass(frozen=True)
class Cell:
    source: str
    position: str
    shape: str
    reader: str
    predicate: str
    order: str

    @property
    def id(self) -> str:
        return "-".join((self.source, self.position, self.shape, self.reader,
                         self.predicate, self.order))


def _program(cell: Cell) -> tuple[str, str] | None:
    """The cell's program and the text of the narrowed expression's line
    (whose records are the narrowing's), or None for a product that is
    no program (a destructure reader of a non-tuple shape)."""
    sh = SHAPES[cell.shape]
    S, B = sh.refined, sh.base
    pre: list[str] = []
    post: list[str] = []
    inner_param, go_arg = "@Int", "@Int.0"

    def x_of(k: int) -> str:
        return {
            "param": f"{_slot(B)}.0", "let": f"{_slot(B)}.0",
            "binder": f"{_slot(B)}.0", "destructure": f"{_slot(B)}.0",
            "clause": f"{_slot(B)}.0",
            "call": f"mk(@Int.{k})",
            "ifjoin": (f"if @Int.{k} > 100 then {{ mk(@Int.{k}) }} "
                       f"else {{ mk(@Int.{k} + 1) }}"),
            "handleval": (f"handle[Exn<Int>] {{ throw(@Int) -> mk(@Int.0) }}"
                          f" in {{ mk(@Int.{k}) }}"),
        }[cell.source]

    if cell.source == "param":
        inner_param, go_arg = _slot(B), "mk(@Int.0)"
    elif cell.source == "let":
        pre = [f"let {_slot(B)} = mk(@Int.0);"]
    elif cell.source == "binder":
        pre, post = [f"match hold(@Int.0) {{ H({_slot(B)}) -> {{"], ["} }"]
    elif cell.source == "destructure":
        pre = [f"let Tuple<{_slot(B)}, @Int> = pair(@Int.0);"]
    elif cell.source == "clause":
        pre = [f"handle[Exn<{B}>] {{", f"throw({_slot(B)}) -> {{"]
        post = ["}", "} in {", "throw(mk(@Int.0))", "}"]

    extra: list[str] = []
    ret = "@Int"
    go_tail: tuple[list[str], str] | None = None
    order, reader = cell.order, cell.reader

    if cell.position in NO_RECORD_1542:
        if cell.position == "mbind":
            extra.append(_fn("wrapH", f"{_slot(B)}", f"@Hold<{B}>",
                             f"H({_slot(B)}.0)"))
        else:
            extra.append(_fn("pairOf", f"{_slot(B)}", f"@Tuple<{B}, Int>",
                             f"Tuple({_slot(B)}.0, 0)"))
        r = _reader(sh, reader, f"{_slot(S)}.0")
        if r is None:
            return None
        st, res = r
        if cell.position == "mbind":
            head = f"match wrapH({x_of(0)}) {{ H({_slot(S)}) ->"
            body = [head, "{ " + " ".join(st) + f" {res} }}", "}"]
        else:
            head = f"let Tuple<{_slot(S)}, @Int> = pairOf({x_of(0)});"
            body = [head, *st, res]
        return _assemble(cell, sh, pre + body + post, inner_param, go_arg,
                         ret, extra, go_tail), head

    def site(k: int) -> tuple[list[str], str, int]:
        x = x_of(k)
        pos = cell.position
        if pos == "let":
            return [f"let {_slot(S)} = {x};"], x, 0
        if pos == "field":
            return [f"let @Bx = MkBx({x});"], x, 0
        if pos == "tcomp":
            return [f"let @Tuple<{S}, Int> = Tuple({x}, 1);"], x, 0
        if pos == "put":
            return [f"put({x});"], x, 0
        if pos == "call":
            return [f"let @Int = consume({x});"], x, 1
        if pos == "apply":
            st, res = _reader(sh, "bind", f"{_slot(S)}.0")  # type: ignore[misc]
            clo = (f"fn({_slot(S)} -> @Int) effects(pure) {{ "
                   + " ".join(st) + f" {res} }}")
            return [f"let @Int = apply_fn({clo}, {x});"], x, 1
        return [x], x, 0  # return

    if cell.position == "field":
        extra.append(f"public data Bx {{ MkBx({S}) }}")
    if cell.position == "call":
        st, res = _reader(sh, "bind", f"{_slot(S)}.0")  # type: ignore[misc]
        extra.append(_fn("consume", _slot(S), "@Int", "\n  ".join([*st, res])))
    if cell.position == "return":
        ret = _slot(S)
        go_tail = _reader(sh, "bind", f"{_slot(S)}.0")  # type: ignore[assignment]

    def let_reader(k: int) -> tuple[list[str], str] | None:
        r = _reader(sh, reader, f"{_slot(S)}.0")
        if r is None:
            return None
        return [f"let {_slot(S)} = {x_of(k)};", *r[0]], r[1]

    if order == "none":
        lines, _x, n_site = site(0)
        body = lines + ([] if cell.position == "return"
                        else ["@Int.0" if n_site else "0"])
    elif order == "self":
        lines, _x, _n = site(0)
        if cell.position == "let":
            r = _reader(sh, reader, f"{_slot(S)}.0")
        elif cell.position == "field":
            r = _reader(sh, reader, "@Bx.0", wrap=lambda p: f"MkBx({p})",
                        wrap_bind=f"MkBx({_slot(S)})")
        else:
            r = _reader(sh, reader, f"@Tuple<{S}, Int>.0",
                        wrap=lambda p: f"Tuple({p}, _)",
                        wrap_bind=f"Tuple({_slot(S)}, _)")
        if r is None:
            return None
        body = lines + r[0] + [r[1]]
    elif order == "pre":
        lr = let_reader(0)
        if lr is None:
            return None
        st, res = lr
        n = _int_binders(st)
        lines, _x, n_site = site(n)
        body = st + lines + ([] if cell.position == "return"
                             else [_shift(res, n_site)])
    else:  # post
        lines, _x, n_site = site(0)
        lr = let_reader(n_site)
        if lr is None:
            return None
        body = lines + lr[0] + [lr[1]]

    if cell.position == "put":
        body = [f"handle[State<{S}>]({_slot(S)} = {sh.valid}) {{",
                f"get(@Unit) -> {{ resume({_slot(S)}.0) }},",
                f"put({_slot(S)}) -> {{ resume(()) }}",
                "} in {", *body, "}"]
    line_of_site = lines[0]
    return _assemble(cell, sh, pre + body + post, inner_param, go_arg, ret,
                     extra, go_tail), line_of_site


def _int_binders(stmts: list[str]) -> int:
    """How many `@Int` slots *stmts* bind, so a later `@Int.k` still names
    the function's parameter."""
    n = 0
    for s in stmts:
        if s.startswith("let @Int "):
            n += 1
        elif s.startswith("let Tuple<@Int, @Int>"):
            n += 2
        elif s.startswith("let Tuple<@Tuple<Int, Int>, @Int>"):
            n += 1
    return n


def _fn(name: str, param: str, ret: str, body: str) -> str:
    return (f"private fn {name}({param} -> {ret})\n  requires(true)\n"
            f"  ensures(true)\n  effects(pure)\n{{\n  {body}\n}}")


def _assemble(cell: Cell, sh: Shape, body: list[str], inner_param: str,
              go_arg: str, ret: str, extra: list[str],
              go_tail: tuple[list[str], str] | None) -> str:
    B = sh.base
    parts = [f"type Small = {{ @Int | {PREDICATES[cell.predicate]} }};",
             "public data Wrap<T> { W(T) }",
             "public data Hold<T> { H(T) }"]
    parts += [d for d in extra if d.startswith("public data")]
    parts += [_fn("mk", "@Int", _slot(B), sh.build),
              _fn("hold", "@Int", f"@Hold<{B}>", "H(mk(@Int.0))"),
              _fn("pair", "@Int", f"@Tuple<{B}, Int>", "Tuple(mk(@Int.0), 0)")]
    parts += [d for d in extra if not d.startswith("public data")]
    parts.append(
        f"private fn inner({inner_param} -> {ret})\n  requires(true)\n"
        "  ensures(true)\n  effects(pure)\n{\n"
        + "\n".join("  " + ln for ln in body) + "\n}")
    if go_tail is None:
        go_body = f"inner({go_arg})"
    else:
        go_body = "\n  ".join(
            [f"let {_slot(sh.refined)} = inner({go_arg});", *go_tail[0],
             go_tail[1]])
    parts.append(_fn("go", "@Int", "@Int", go_body).replace(
        "private fn go", "public fn go"))
    return "\n\n".join(parts) + "\n"


CELLS = [
    Cell(source, position, shape, reader, predicate, order)
    for source, position, shape, reader, predicate in itertools.product(
        SOURCES, POSITIONS, SHAPES, READERS, PREDICATES)
    for order in _orders(position, reader)
    if not (reader == "destr" and SHAPES[shape].destr is None)
]


# =====================================================================
# Helpers
# =====================================================================


def _status(o: Any) -> str:
    code = getattr(o, "error_code", None)
    return f"{o.status}/{code}" if code else o.status


def _verify(source: str) -> pipeline.Verified:
    verified = pipeline.verify(source, file=FILE)
    assert not verified.checked.errors, [
        (d.error_code, d.description[:80]) for d in verified.checked.errors]
    return verified


def _run(source: str, args: list[int]) -> pipeline.Ran:
    ran = pipeline.run(source, "go", args, file=FILE)
    assert ran.compiled is not None and ran.compiled.ok, (
        [(d.error_code, d.description[:80]) for d in ran.compiled.errors]
        if ran.compiled is not None else "no compile")
    return ran


def _line(source: str, text: str) -> int:
    for n, ln in enumerate(source.splitlines(), 1):
        if ln.strip() == text.strip():
            return n
    raise AssertionError(f"no line {text!r}")


def _at_line(verified: pipeline.Verified, line: int,
             kind: str = "refine_bind") -> list[str]:
    return sorted(_status(o) for o in verified.obligations
                  if o.kind == kind and o.line == line)


def _site_records(verified: pipeline.Verified, source: str, line: int,
                  position: str) -> list[str]:
    """The statuses of the narrowing's `refine_bind` records
    (`_site_obligations`)."""
    return sorted(_status(o) for o in _site_obligations(
        verified, source, line, position))


def _site_obligations(verified: pipeline.Verified, source: str, line: int,
                      position: str) -> list[Any]:
    """The narrowing's `refine_bind` records.  A return's are every one in
    `inner`, whose only narrowings are the return's and the `let` a reader
    before it reads (of the same value, or, for a `handle`, of the same
    expression evaluated again): at the body (column 3), at the leaves a
    join hands the requirement down to (a `handle`'s, whose value is its
    clauses' and its body's), and at the `let`; an `apply_fn` argument's
    at the argument, after the closure on the same line, whose own records
    stand inside it; every other position's at its line."""
    if position == "return":
        return [o for o in verified.obligations
                if o.kind == "refine_bind" and o.fn_name == "inner"]
    first = 0
    if position == "apply":
        text = source.splitlines()[line - 1]
        first = text.rindex("}, ") + len("}, ") + 1
    return [o for o in verified.obligations
            if o.kind == "refine_bind" and o.line == line
            and o.column >= first]


#: A verified record: its kind, line and column, then the table rows it
#: discharges and its text, which tell two records at one position apart.
Record = tuple[str, int, int, tuple[int, ...], str]


def _verified_records(verified: pipeline.Verified) -> Counter[Record]:
    """The verified records, counted, so two at one position are two."""
    return Counter((o.kind, o.line, o.column, o.rows, o.expr_text)
                   for o in verified.obligations if o.status == "verified")


def _no_destructure_seed(self: Any, smt: Any, source_ty: Any,
                         term: Any) -> object | None:
    """`_term_source_fact` with the one fact a destructuring `let` seeds
    over its components (`_binding_block`) withheld: every other caller
    (a projected binding's premise, a `match` binder's) is answered as
    before."""
    if sys._getframe(1).f_code.co_name == "_binding_block":
        return None
    return _ORIGINAL_SEED(self, smt, source_ty, term)


@pytest.fixture
def withheld_readers(monkeypatch: pytest.MonkeyPatch) -> None:
    """Every reader fact withheld: a `match` arm states nothing off the
    scrutinee's declared type, and a destructuring `let` (the `destr`
    reader) seeds nothing over its components."""
    monkeypatch.setattr(
        verifier_mod.ContractVerifier, "_subpattern_source_facts",
        lambda self, scrutinee, scrutinee_z3, pattern, smt: [])
    monkeypatch.setattr(
        verifier_mod.ContractVerifier, "_term_source_fact",
        _no_destructure_seed)


# =====================================================================
# The reported instance and the class lines, unparametrised
# =====================================================================

SMALL = "type Small = { @Int | @Int.0 < 10 };\n\n"
SHORT = "type Short = { @Int | string_length(int_to_string(@Int.0)) < 3 };\n\n"

ISSUE = SMALL + textwrap.dedent("""\
    private fn inner(@Tuple<Int, Int> -> @Int)
      requires(true)
      ensures(@Int.result < 10)
      effects(pure)
    {
      let @Tuple<Small, Int> = @Tuple<Int, Int>.0;
      match @Tuple<Small, Int>.0 { Tuple(@Int, @Int) -> @Int.1 }
    }

    public fn go(@Int -> @Int)
      requires(true)
      ensures(true)
      effects(pure)
    {
      inner(Tuple(@Int.0, 0))
    }
    """)


def test_repro_issue_1897() -> None:
    """The reported program: the `let` was `verified` from its reader's
    fact.  Now the narrowing is refuted (E505): its own query never reads
    the fact.  The `ensures` is Tier 3 (E534), by rule 2 (spec §2.6.5): a
    tuple component at a `let` is no position code generation checks, so
    the `let` establishes nothing and the reader's fact is withheld; the
    `ensures`'s own check traps the run."""
    verified = _verify(ISSUE)
    let = _line(ISSUE, "let @Tuple<Small, Int> = @Tuple<Int, Int>.0;")
    assert _at_line(verified, let) == ["violated/E505"]
    assert _at_line(verified, _line(ISSUE, "ensures(@Int.result < 10)"),
                    "ensures") == ["tier3/E534"]
    assert _run(ISSUE, [VIOLATING]).trap is not None


def _let_program(shape: str, reader: str, refined: str = "Small",
                 head: str = SMALL) -> str:
    sh = SHAPES[shape]
    S = sh.refined.replace("Small", refined)
    arms = reader.replace("Small", refined)
    return head + textwrap.dedent(f"""\
        public data Wrap<T> {{ W(T) }}

        private fn mk(@Int -> @{sh.base})
          requires(true)
          ensures(true)
          effects(pure)
        {{
          {sh.build}
        }}

        public fn go(@Int -> @Int)
          requires(true)
          ensures(true)
          effects(pure)
        {{
          let @{S} = mk(@Int.0);
          match @{S}.0 {{ {arms} }}
        }}
        """)


@pytest.mark.parametrize("shape", list(SHAPES))
def test_repro_let_at_each_shape(shape: str) -> None:
    """Class line 1: a `let` at `Tuple<Small, Int>`, `Option<Small>`,
    `Wrap<Small>` or a nested tuple from a call, read by a binding
    sub-pattern: `verified` and 50 delivered; now refuted (E505)."""
    arms = ", ".join(f"{p} -> {r}" for p, r in SHAPES[shape].bind)
    source = _let_program(shape, arms)
    verified = _verify(source)
    let = _line(source, f"let @{SHAPES[shape].refined} = mk(@Int.0);")
    assert _at_line(verified, let) == ["violated/E505"]


def test_repro_outside_the_solver() -> None:
    """The issue's comment of 24 Nov: `Short` outside the solver's fragment
    at an `Option` from a call, read by a binding sub-pattern: the `let` was
    `verified` and 5000 delivered.  Now no record at the `let` is
    `verified`."""
    source = _let_program("option", "Some(@Int) -> @Int.0, None -> 0",
                          refined="Short", head=SHORT)
    verified = _verify(source)
    let = _line(source, "let @Option<Short> = mk(@Int.0);")
    assert "verified" not in _at_line(verified, let)
    assert _at_line(verified, let)


def _cell_program(**kw: str) -> tuple[str, int]:
    cell = Cell(**kw)  # type: ignore[arg-type]
    made = _program(cell)
    assert made is not None
    source, site = made
    return source, _line(source, site)


@pytest.mark.parametrize("position", ["field", "tcomp"])
def test_repro_field_and_tuple_component(position: str) -> None:
    """Class line 2: a constructor field and a tuple component given the
    parameter, beside a `let` narrowing of it that a reader reads: the store
    was `verified` and 50 delivered; now refuted."""
    source, line = _cell_program(source="param", position=position,
                                 shape="tuple", reader="bind",
                                 predicate="solver", order="pre")
    verified = _verify(source)
    assert _at_line(verified, line) == ["violated/E505"]


def test_repro_state_put() -> None:
    """Class line 3: a `put` of the parameter after a reader of it at
    `State<Tuple<Small, Int>>`: `verified` and 50 delivered; now refuted."""
    source, line = _cell_program(source="param", position="put",
                                 shape="tuple", reader="bind",
                                 predicate="solver", order="pre")
    verified = _verify(source)
    assert _at_line(verified, line) == ["violated/E505"]


@pytest.mark.parametrize(("position", "order"), [
    ("call", "pre"), ("call", "post"), ("apply", "pre"), ("apply", "post"),
    ("return", "pre"),  # a return has nothing after it
])
def test_repro_call_apply_and_return(position: str, order: str) -> None:
    """Class line 4: a call argument, an `apply_fn` argument and a return,
    before or after a reader of the same value: `verified`; an `Option`
    payload was delivered.  Now refuted."""
    source, line = _cell_program(source="param", position=position,
                                 shape="option", reader="bind",
                                 predicate="solver", order=order)
    verified = _verify(source)
    if position == "return":
        records = sorted(_status(o) for o in verified.obligations
                         if o.kind == "refine_bind" and o.fn_name == "inner"
                         and o.line >= line - 2)
        assert "verified" not in records, records
        assert "violated/E505" in records, records
    else:
        assert _at_line(verified, line) == ["violated/E505"]


def test_repro_other_obligations_over_the_value() -> None:
    """Class line 5: an `ensures` over the value read, and a call's
    precondition after the reader, were `verified` beside a narrowing
    proved from the same fact.  The narrowing is now refuted; the two are
    Tier 3, by rule 2 (spec §2.6.5): the `let`'s tuple component is
    disclosed, not checked, so it establishes no fact for its reader, and
    their own checks trap the run."""
    body = textwrap.dedent("""\
        private fn need(@Int -> @Int)
          requires(@Int.0 < 10)
          ensures(@Int.result == @Int.0)
          effects(pure)
        {
          @Int.0
        }

        private fn inner(@Tuple<Int, Int> -> @Int)
          requires(true)
          ensures(@Int.result < 10)
          effects(pure)
        {
          let @Tuple<Small, Int> = @Tuple<Int, Int>.0;
          let @Int = match @Tuple<Small, Int>.0 { Tuple(@Int, @Int) -> @Int.1 };
          need(@Int.0)
        }

        public fn go(@Int -> @Int)
          requires(true)
          ensures(true)
          effects(pure)
        {
          inner(Tuple(@Int.0, 0))
        }
        """)
    source = SMALL + body
    verified = _verify(source)
    ensures = _line(source, "ensures(@Int.result < 10)")
    call = _line(source, "need(@Int.0)")
    let = _line(source, "let @Tuple<Small, Int> = @Tuple<Int, Int>.0;")
    assert _at_line(verified, let) == ["violated/E505"]
    assert _at_line(verified, ensures, "ensures") == ["tier3/E522"]
    assert [r.split("/")[0] for r in _at_line(verified, call, "call_pre")] \
        == ["tier3"]
    ran = _run(source, [VIOLATING])
    assert ran.trap is not None


READ_BACKS = {
    "array_literal": (
        "let @Array<Tuple<Small, Int>> = [mk(@Int.0)];",
        "match @Array<Tuple<Small, Int>>.0[0] { Tuple(@Int, @Int) -> @Int.1 }"),
    "map_insert": (
        "let @Map<Int, Tuple<Small, Int>> = "
        "map_insert(map_new(), 1, mk(@Int.0));",
        "match map_get(@Map<Int, Tuple<Small, Int>>.0, 1) "
        "{ Some(Tuple(@Int, @Int)) -> @Int.1, None -> 0 }"),
    "array_append": (
        "let @Array<Tuple<Small, Int>> = "
        "array_append([Tuple(1, 0)], mk(@Int.0));",
        "match @Array<Tuple<Small, Int>>.0[1] { Tuple(@Int, @Int) -> @Int.1 }"),
}


@pytest.mark.parametrize("store", list(READ_BACKS))
def test_repro_read_back_from_a_store(store: str) -> None:
    """Class line 6: an `ensures` over a component read back from an array
    literal, a `map_insert` value or an `array_append` element at a refined
    component type was proved from the read-back's declared type, which only
    the store's narrowing establishes.  Now Tier 3 (E534)."""
    let, read = READ_BACKS[store]
    source = SMALL + textwrap.dedent(f"""\
        private fn mk(@Int -> @Tuple<Int, Int>)
          requires(true)
          ensures(true)
          effects(pure)
        {{
          Tuple(@Int.0, 0)
        }}

        public fn go(@Int -> @Int)
          requires(true)
          ensures(@Int.result < 10)
          effects(pure)
        {{
          {let}
          {read}
        }}
        """)
    verified = _verify(source)
    ensures = _line(source, "ensures(@Int.result < 10)")
    assert _at_line(verified, ensures, "ensures") == ["tier3/E534"]
    if store == "array_literal":
        # The Tier 3 note says whose fact it is: a narrowing in this very
        # function, not a disclosed call.
        [note] = [d for d in verified.warnings if d.error_code == "E534"]
        assert "a narrowing in this function" in note.rationale, note.rationale


POS_MK_OPTION = textwrap.dedent("""\
    type Pos = { @Int | @Int.0 > 0 };

    private fn mk(@Int -> @Option<Int>)
      requires(true)
      ensures(true)
      effects(pure)
    {
      Some(@Int.0)
    }

    """)


def test_repro_a_handle_value_whose_leaves_narrow_is_narrowed() -> None:
    """A `handle` whose value a narrowing takes: the requirement is handed
    down to the clause's and the body's leaves, and the handle's own term is
    a stand-in that holds neither by occurrence, so only the join's record
    carries the narrowing to the reader after it.  The leaves are `Option`
    payloads, whose rows no check covers, so the `ensures` the reader's fact
    proves is Tier 3 (E534), and each leaf's narrowing discloses (E506)."""
    source = POS_MK_OPTION + textwrap.dedent("""\
        public fn go(@Int -> @Int)
          requires(true)
          ensures(@Int.result > 0)
          effects(pure)
        {
          let @Option<Pos> = handle[Exn<Int>] { throw(@Int) -> mk(@Int.0) } in { mk(@Int.0) };
          match @Option<Pos>.0 { Some(@Int) -> @Int.0, None -> 1 }
        }
        """)
    verified = _verify(source)
    let = _line(source, "let @Option<Pos> = handle[Exn<Int>] "
                        "{ throw(@Int) -> mk(@Int.0) } in { mk(@Int.0) };")
    assert _at_line(verified, let) == ["tier3_unguarded/E506"] * 2
    ensures = _line(source, "ensures(@Int.result > 0)")
    assert _at_line(verified, ensures, "ensures") == ["tier3/E534"]


def test_repro_a_clause_binder_the_walk_cannot_read_is_narrowed() -> None:
    """A `let` narrowing inside a handler clause binds a stand-in (the
    clause's parameter does not translate), and the stand-in is the
    narrowed value: the `Option` payload's row is unchecked, so the `@Nat`
    narrowing the reader's fact would prove is Tier 3, never `verified`."""
    source = POS_MK_OPTION + textwrap.dedent("""\
        public fn go(@Int -> @Int)
          requires(true)
          ensures(true)
          effects(pure)
        {
          handle[Exn<Option<Int>>] {
            throw(@Option<Int>) -> {
              let @Option<Pos> = @Option<Int>.0;
              match @Option<Pos>.0 {
                Some(@Int) -> {
                  let @Nat = @Int.0;
                  nat_to_int(@Nat.0)
                },
                None -> 1
              }
            }
          } in {
            throw(mk(@Int.0))
          }
        }
        """)
    verified = _verify(source)
    let = _line(source, "let @Option<Pos> = @Option<Int>.0;")
    assert _at_line(verified, let) == ["tier3_unguarded/E506"]
    nat = _line(source, "let @Nat = @Int.0;")
    assert _at_line(verified, nat, "nat_bind") == ["tier3"]


def test_a_built_in_over_a_call_on_an_unestablished_narrowing_is_not_proved(
) -> None:
    """A call's result over a narrowed value is NOT established by the
    callee's return type: the callee's guarantee holds under what it assumed
    of its parameters, and `idp` hands back the unchecked argument it was
    passed (W155; this test pinned the `ensures` `verified` before, a false
    proof).  So an array literal holding the result holds an unestablished
    value, and the `ensures` its reader proves is not Tier 1.  Whether `idp`
    forwards its argument is chosen by `go`'s second parameter, not by the
    payload, so `go(0, 5)` forwards `Some(0)` and violates the `ensures`
    (its check traps), and `go(0, 0)` returns `Some(7)`'s 7."""
    source = POS_MK_OPTION + textwrap.dedent("""\
        private fn idp(@Option<Pos>, @Int -> @Option<Pos>)
          requires(true)
          ensures(true)
          effects(pure)
        {
          if @Int.0 > 3 then { @Option<Pos>.0 } else { Some(7) }
        }

        public fn go(@Int, @Int -> @Int)
          requires(true)
          ensures(@Int.result > 0)
          effects(pure)
        {
          let @Option<Pos> = mk(@Int.1);
          let @Array<Option<Pos>> = [idp(@Option<Pos>.0, @Int.0)];
          match @Array<Option<Pos>>.0[0] { Some(@Int) -> @Int.0, None -> 1 }
        }
        """)
    verified = _verify(source)
    assert _at_line(verified, _line(source, "let @Option<Pos> = mk(@Int.1);")) \
        == ["violated/E505"]
    ensures = _line(source, "ensures(@Int.result > 0)")
    assert "verified" not in _at_line(verified, ensures, "ensures")
    violating = _run(source, [0, 5])
    assert violating.trap is not None, violating.value
    assert str(violating.trap).startswith("Postcondition violation in go("), \
        str(violating.trap)
    satisfying = _run(source, [0, 0])
    assert satisfying.trap is None and satisfying.value == 7, (
        satisfying.trap, satisfying.value)


# The established twin: a narrowing code generation checks (a `Nat`
# payload) or the context proves (a `requires` over the parameter).
_ESTABLISHED_OVER_A_CALL = {
    # name: (the payload type, the ensures, go's requires, the narrowed
    #        value, the narrowing's row kind and status)
    "checked": ("Nat", "@Int.result >= 0", "true", "mk(@Int.0)",
                "nat_bind", "tier3"),
    "proved": ("Pos", "@Int.result > 0", "@Int.0 > 0", "Some(@Int.0)",
               "refine_bind", "verified"),
}


@pytest.mark.parametrize("narrowing", sorted(_ESTABLISHED_OVER_A_CALL))
def test_a_built_in_over_a_call_on_an_established_narrowing_keeps_its_fact(
        narrowing: str) -> None:
    """Over a narrowing that is established (checked, or proved), the call's
    result is no unestablished value: the reader of the array literal's
    element keeps its fact and the `ensures` stays `verified`."""
    ty, ens, pre, value, kind, row = _ESTABLISHED_OVER_A_CALL[narrowing]
    source = POS_MK_OPTION + textwrap.dedent(f"""\
        private fn idp(@Option<{ty}>, @Int -> @Option<{ty}>)
          requires(true)
          ensures(true)
          effects(pure)
        {{
          if @Int.0 > 3 then {{ @Option<{ty}>.0 }} else {{ Some(7) }}
        }}

        public fn go(@Int -> @Int)
          requires({pre})
          ensures({ens})
          effects(pure)
        {{
          let @Option<{ty}> = {value};
          let @Array<Option<{ty}>> = [idp(@Option<{ty}>.0, @Int.0)];
          match @Array<Option<{ty}>>.0[0] {{ Some(@Int) -> @Int.0, None -> 1 }}
        }}
        """)
    verified = _verify(source)
    let = _line(source, f"let @Option<{ty}> = {value};")
    assert _at_line(verified, let, kind) == [row]
    assert _at_line(verified, _line(source, f"ensures({ens})"), "ensures") \
        == ["verified"]


# =====================================================================
# What stays: the shapes the rule leaves at Tier 1
# =====================================================================


def test_a_reader_of_a_parameter_at_its_own_type_keeps_its_fact() -> None:
    """A slot whose type its producer established (a parameter declared at
    the refined type) is no narrowing: its reader's fact proves the
    `ensures`, as before."""
    source = SMALL + textwrap.dedent("""\
        public fn go(@Tuple<Small, Int> -> @Int)
          requires(true)
          ensures(@Int.result < 10)
          effects(pure)
        {
          match @Tuple<Small, Int>.0 { Tuple(@Int, @Int) -> @Int.1 }
        }
        """)
    verified = _verify(source)
    assert verified.ok
    assert _at_line(verified, _line(source, "ensures(@Int.result < 10)"), "ensures") == ["verified"]


def test_a_proved_narrowing_still_proves_its_readers() -> None:
    """A narrowing the context proves (a `requires` over the component) is
    `verified` without the fact, and what its reader proves stays Tier 1:
    the premises that prove the narrowing are in the reader's context."""
    source = SMALL + textwrap.dedent("""\
        private fn inner(@Tuple<Int, Int> -> @Int)
          requires(match @Tuple<Int, Int>.0 { Tuple(@Int, @Int) -> @Int.1 < 10 })
          ensures(@Int.result < 10)
          effects(pure)
        {
          let @Tuple<Small, Int> = @Tuple<Int, Int>.0;
          match @Tuple<Small, Int>.0 { Tuple(@Int, @Int) -> @Int.1 }
        }

        public fn go(@Int -> @Int)
          requires(@Int.0 < 10)
          ensures(true)
          effects(pure)
        {
          inner(Tuple(@Int.0, 0))
        }
        """)
    verified = _verify(source)
    let = _line(source, "let @Tuple<Small, Int> = @Tuple<Int, Int>.0;")
    assert _at_line(verified, let) == ["verified"]
    assert _at_line(verified, _line(source, "ensures(@Int.result < 10)"), "ensures") == ["verified"]


POS = "type Pos = { @Int | @Int.0 > 0 };\n\n"

CHECKED_AFTER_READER = {
    # name: (the function's ensures, its tail over the component @Int.0,
    #        the kind of the record the reader's fact proves)
    "ensures": ("ensures(@Int.result > 0)", "@Int.0", "ensures"),
    "divisor": ("ensures(true)", "100 / @Int.0", "div_zero"),
    "nat": ("ensures(true)", "{ let @Nat = @Int.0; nat_to_int(@Nat.0) }",
            "nat_bind"),
}


def _checked_narrowing(shape: str, ensures: str, tail: str) -> str:
    refined, base, reader = {
        "tuple": ("Tuple<Pos, Int>", "Tuple<Int, Int>",
                  "match @Tuple<Pos, Int>.0 { Tuple(@Int, @Int) -> @Int.1 }"),
        "option": ("Option<Pos>", "Option<Int>",
                   "match @Option<Pos>.0 { Some(@Int) -> @Int.0, None -> 1 }"),
    }[shape]
    return POS + (
        f"type MkT = fn(Int -> {base}) effects(pure);\n\n"
        "public fn go(@MkT, @Int -> @Int)\n"
        f"  requires(true)\n  {ensures}\n  effects(pure)\n{{\n"
        f"  let @{refined} = apply_fn(@MkT.0, @Int.0);\n"
        f"  let @Int = {reader};\n"
        f"  {tail}\n}}\n")


@pytest.mark.parametrize("obligation", list(CHECKED_AFTER_READER))
def test_repro_a_tuple_let_narrowing_withholds_its_readers_fact_rule_2(
        obligation: str) -> None:
    """Rule 2 (spec §2.6.5): a refined tuple component at a `let` is no
    position code generation checks, so the narrowing, over a value the
    solver cannot read, is disclosed (E506, `tier3_unguarded`) and
    establishes nothing.  An obligation after the reader that the reader's
    fact would prove is Tier 3, as it is for the same reader over an
    `Option` payload, whose row no check covers either."""
    ensures, tail, kind = CHECKED_AFTER_READER[obligation]
    source = _checked_narrowing("tuple", ensures, tail)
    verified = _verify(source)
    let = _line(source, "let @Tuple<Pos, Int> = apply_fn(@MkT.0, @Int.0);")
    assert _at_line(verified, let) == ["tier3_unguarded/E506"]
    line = _line(source, ensures if kind == "ensures" else tail)
    assert [r.split("/")[0] for r in _at_line(verified, line, kind)] \
        == ["tier3"]
    payload = _checked_narrowing("option", ensures, tail)
    verified = _verify(payload)
    line = _line(payload, ensures if kind == "ensures" else tail)
    assert [r.split("/")[0] for r in _at_line(verified, line, kind)] \
        == ["tier3"]


LET_TUPLE_NO_READER = POS + textwrap.dedent("""\
    type MkT = fn(Int -> Tuple<Int, Int>) effects(pure);

    public fn go(@MkT, @Int -> @Int)
      requires(true)
      ensures(true)
      effects(pure)
    {
      let @Tuple<Pos, Int> = apply_fn(@MkT.0, @Int.0);
      1
    }

    public fn main_go(@Int -> @Int)
      requires(true)
      ensures(true)
      effects(pure)
    {
      go(fn(@Int -> @Tuple<Int, Int>) effects(pure) { Tuple(@Int.0, 0) },
        @Int.0)
    }
    """)


def _unanswered(verified: pipeline.Verified, source: str,
                fn: str, line: int) -> list[str]:
    ran = pipeline.run(source, fn, [0], file=FILE)
    assert ran.compiled is not None
    return [m.kind for m in reconcile(
        verified.result, ran.compiled.result,
        program=verified.checked.program, file=verified.checked.file)
        if m.line == line]


def test_repro_a_let_tuple_component_is_disclosed_rule_2() -> None:
    """Rule 2 (spec §2.6.5): a refined tuple component is checked only
    where code generation takes the tuple apart (a function's or a
    closure's entry, a return, an `apply_fn` argument).  At a `let` no
    check is emitted, so its row is disclosed (E506, `tier3_unguarded`),
    with nothing for the join to miss (no E541), and the run delivers the
    violating tuple, which is what the disclosure says."""
    source = LET_TUPLE_NO_READER
    verified = _verify(source)
    let = _line(source, "let @Tuple<Pos, Int> = apply_fn(@MkT.0, @Int.0);")
    assert _at_line(verified, let) == ["tier3_unguarded/E506"]
    assert _unanswered(verified, source, "main_go", let) == []
    assert pipeline.run(source, "main_go", [0], file=FILE).value == 1


def test_repro_a_disclosed_tuple_let_withholds_its_readers_fact_rule_2(
) -> None:
    """Rule 2: the `let` of a refined tuple component is disclosed, not
    checked, so it establishes nothing: the fact its reader reads is
    withheld, and the `ensures` it would prove is Tier 3, not `verified`.
    No E541 stands at the `let`."""
    source = _checked_narrowing("tuple", "ensures(@Int.result > 0)", "@Int.0")
    caller = source + textwrap.dedent("""
        public fn main_go(@Int -> @Int)
          requires(true)
          ensures(true)
          effects(pure)
        {
          go(fn(@Int -> @Tuple<Int, Int>) effects(pure) { Tuple(@Int.0, 0) },
            @Int.0)
        }
        """)
    verified = _verify(caller)
    let = _line(caller, "let @Tuple<Pos, Int> = apply_fn(@MkT.0, @Int.0);")
    assert _at_line(verified, let) == ["tier3_unguarded/E506"]
    ensures = _line(caller, "ensures(@Int.result > 0)")
    assert [r.split("/")[0] for r in _at_line(verified, ensures, "ensures")] \
        == ["tier3"]
    assert _unanswered(verified, caller, "main_go", let) == []


COMPONENT_OF_A_NARROWING = {
    # shape: (the composite at Pos, its base, the reader of the component,
    #         the `@Nat` narrowing's status)
    "tuple": ("Tuple<Pos, Int>", "Tuple<Int, Int>",
              "match @Tuple<Pos, Int>.0 { Tuple(@Int, @Int) -> @Int.1 }",
              "tier3"),
    "nested": ("Tuple<Tuple<Pos, Int>, Int>", "Tuple<Tuple<Int, Int>, Int>",
               "match @Tuple<Tuple<Pos, Int>, Int>.0 "
               "{ Tuple(Tuple(@Int, @Int), _) -> @Int.1 }",
               "tier3"),
    "option": ("Option<Pos>", "Option<Int>",
               "match @Option<Pos>.0 { Some(@Int) -> @Int.0, None -> 1 }",
               "tier3"),
    "data": ("Wrap<Pos>", "Wrap<Int>",
             "match @Wrap<Pos>.0 { W(@Int) -> @Int.0 }", "tier3"),
}


@pytest.mark.parametrize("shape", list(COMPONENT_OF_A_NARROWING))
def test_repro_a_component_narrowing_is_not_the_composites_own(
        shape: str) -> None:
    """A `@Nat` narrowing of a component read off a narrowed composite is
    a narrowing of its own value, not of the composite: the composite's
    reader facts are kept from the composite's own query only.  It reads
    them as any query does: Tier 3 where they are withheld, which at a `let`
    is every shape (a payload, and by rule 2, spec §2.6.5, a tuple
    component, which no check at a `let` covers), and never refuted (E503)
    for a value the composite's type bounds."""
    refined, base, reader, status = COMPONENT_OF_A_NARROWING[shape]
    source = POS + "public data Wrap<T> { W(T) }\n\n" + (
        f"public fn go(@{base} -> @Nat)\n"
        "  requires(true)\n  ensures(true)\n  effects(pure)\n{\n"
        f"  let @{refined} = @{base}.0;\n"
        f"  let @Int = {reader};\n"
        "  let @Nat = @Int.0;\n"
        "  @Nat.0\n}\n")
    verified = _verify(source)
    let = _line(source, f"let @{refined} = @{base}.0;")
    assert _at_line(verified, let) == ["violated/E505"]
    nat = _line(source, "let @Nat = @Int.0;")
    assert [r.split("/")[0] for r in _at_line(verified, nat, "nat_bind")] \
        == [status]


CLAUSE_LET_1542 = POS + textwrap.dedent("""\
    private fn mk(@Int -> @Tuple<Int, Int>)
      requires(true)
      ensures(true)
      effects(pure)
    {
      Tuple(@Int.0, 0)
    }

    public fn go(@Int -> @Int)
      requires(true)
      ensures(true)
      effects(pure)
    {
      handle[Exn<Tuple<Int, Int>>] {
        throw(@Tuple<Int, Int>) -> {
          let @Tuple<Pos, Int> = @Tuple<Int, Int>.0;
          match @Tuple<Pos, Int>.0 {
            Tuple(@Int, @Int) -> {
              let @Nat = @Int.1;
              nat_to_int(@Nat.0)
            }
          }
        }
      } in {
        throw(mk(@Int.0))
      }
    }
    """)


def test_a_clause_let_the_table_discloses_rule_2() -> None:
    """A `let` narrowing of a tuple component inside a handler clause: by
    rule 2 (spec §2.6.5) the table lists its row as disclosed (E506,
    `tier3_unguarded`), which is what code generation does (no check, so
    no E541 at the `let`).  It establishes nothing, so the `@Nat`
    narrowing its reader's fact would prove is Tier 3, not `verified`.
    Until rule 2 the table listed the row as checked and the join reported
    E541 (#1542's line 2)."""
    verified = _verify(CLAUSE_LET_1542)
    let = _line(CLAUSE_LET_1542, "let @Tuple<Pos, Int> = @Tuple<Int, Int>.0;")
    assert _at_line(verified, let) == ["tier3_unguarded/E506"]
    nat = _line(CLAUSE_LET_1542, "let @Nat = @Int.1;")
    assert _at_line(verified, nat, "nat_bind") == ["tier3"]
    ran = _run(CLAUSE_LET_1542, [5])
    assert ran.compiled is not None
    unanswered = [m for m in reconcile(
        verified.result, ran.compiled.result,
        program=verified.checked.program, file=verified.checked.file)
        if m.line == let]
    assert unanswered == []


def _nested_builtins(depth: int, narrow: bool) -> str:
    expr = "@Int.0"
    for i in range(depth):
        expr = f"max({expr}, {i})"
    let = "  let @Tuple<Small, Int> = @Tuple<Int, Int>.0;\n" if narrow else ""
    return SMALL + (
        "public fn go(@Tuple<Int, Int>, @Int -> @Int)\n"
        "  requires(true)\n  ensures(true)\n  effects(pure)\n{\n"
        f"{let}  {expr}\n}}\n")


def _translations(source: str, monkeypatch: pytest.MonkeyPatch) -> int:
    from vera.smt import SmtContext
    original = SmtContext.translate_expr
    count = [0]

    def counting(self: Any, *args: Any, **kwargs: Any) -> Any:
        count[0] += 1
        return original(self, *args, **kwargs)

    with monkeypatch.context() as m:
        m.setattr(SmtContext, "translate_expr", counting)
        # The fixture type-checks (`_verify` asserts it) and its body
        # reaches the solver: a narrowing row and a translation at least,
        # so two programs that stop before verification cannot compare as
        # zero against zero.
        verified = _verify(source)
    assert any(o.kind == "refine_bind" for o in verified.obligations), [
        (o.kind, o.status) for o in verified.obligations]
    assert count[0] > 0
    return count[0]


def test_repro_a_built_in_over_its_parts_is_translated_once(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """Asking whether a built-in's part holds a narrowed value reads the
    term the translation already made of it: a part is translated again
    only where the translation did not reach it.  Re-translating every part
    ran the hook on the part's own parts, so a chain of nested built-ins in
    a function with a narrowing cost twice as much at each level (16 levels
    of `max` took seconds where the same chain without the narrowing takes
    a fraction of one).  Counted, not timed: doubling the depth at most
    doubles the translations, give or take the function's fixed part."""
    shallow = _translations(_nested_builtins(8, narrow=True), monkeypatch)
    deep = _translations(_nested_builtins(16, narrow=True), monkeypatch)
    assert deep <= 2.5 * shallow, (shallow, deep)


# =====================================================================
# The class instrument
# =====================================================================


@pytest.mark.parametrize("cell", CELLS, ids=[c.id for c in CELLS])
def test_no_narrowing_is_proved_from_its_readers_fact(cell: Cell) -> None:
    """The rule, per cell (see the module docstring)."""
    made = _program(cell)
    assert made is not None
    source, site = made
    verified = _verify(source)
    line = _line(source, site)
    records = _site_records(verified, source, line, cell.position)
    # A binder below the head (`mbind`, `destrp`) is recorded since #1542's
    # sweep, as every other position is.
    assert records, f"no record at line {line}"
    assert "verified" not in records, records
    ran = _run(source, [VIOLATING])
    if ran.trap is None:
        # Delivered: verification refused the program, disclosed the
        # narrowing (`tier3_unguarded`, E506), or claimed a check the module
        # does not hold, which `vera verify` reports as the E541 error
        # (#1542's loud line): a guarded claim of the site's own narrowing
        # with no check, matched by the site's own records' positions, not
        # by its line, which an `apply_fn` closure's records share.
        disclosed = "tier3_unguarded/E506" in records
        assert ran.compiled is not None
        targets = {(o.line, o.column) for o in _site_obligations(
            verified, source, line, cell.position)}
        unanswered = [m for m in reconcile(
            verified.result, ran.compiled.result,
            program=verified.checked.program, file=verified.checked.file)
            if (m.line, m.column) in targets
            and m.kind == "recorded_unguarded"
            and m.obligation == "refine_bind" and m.status in ("tier3",
                                                               "timeout")]
        assert not verified.ok or disclosed or unanswered, (
            records, [d.error_code for d in verified.warnings])


@pytest.mark.parametrize("cell", CELLS, ids=[c.id for c in CELLS])
def test_every_proof_survives_with_the_readers_facts_withheld(
    cell: Cell, withheld_readers: None,
) -> None:
    """The differential: a record of the cell's program `verified` only
    because a reader's fact was assumed rests on a check the run executes
    before it.  The fact is established only where the narrowing's row is
    checked, and that check runs where the value takes the type: at the
    violating value the run traps.  No narrowing record at the site is
    among them (its own query never reads the fact)."""
    made = _program(cell)
    assert made is not None
    source, site = made
    without = _verified_records(_verify(source))
    with_facts = _verified_with_facts(source)
    extra = sorted((with_facts - without).elements())
    if not extra:
        return
    line = _line(source, site)
    assert not [r for r in extra if r[0] == "refine_bind" and r[1] == line], \
        extra
    ran = _run(source, [VIOLATING])
    assert ran.trap is not None, extra


SEEDED = SMALL + textwrap.dedent("""\
    public fn seeded(@Tuple<Small, Int> -> @Int)
      requires(true)
      ensures(true)
      effects(pure)
    {
      let Tuple<@Int, @Int> = @Tuple<Small, Int>.0;
      let @Small = @Int.1;
      @Small.0
    }

    public fn entry(@Small -> @Int)
      requires(true)
      ensures(@Int.result < 10)
      effects(pure)
    {
      @Small.0
    }
    """)


def test_the_differential_withholds_a_destructure_seed(
    withheld_readers: None,
) -> None:
    """The control for the differential's patch: the `let @Small` over the
    destructured first component is proved only from the fact the
    destructuring `let` seeds over that component (a fresh variable), so
    the patch takes that proof away and lifting it gives it back;
    `entry`'s `ensures`, proved from its parameter's type, is proved under
    both, so the patch withholds no entry fact."""
    without = _verified_records(_verify(SEEDED))
    with_facts = _verified_with_facts(SEEDED)
    small = _line(SEEDED, "let @Small = @Int.1;")
    seeded = [r for r in with_facts if r[0] == "refine_bind" and r[1] == small]
    assert len(seeded) == 1, with_facts
    assert sorted((with_facts - without).elements()) == seeded
    entry = [r for r in without if r[0] == "ensures"
             and r[4] == "@Int.result < 10"]
    assert len(entry) == 1, without


def _verified_with_facts(source: str) -> Counter[Record]:
    """The verified records with the readers' facts in force: the
    fixture's patches are lifted for this one verification."""
    cls = verifier_mod.ContractVerifier
    patched = cls._subpattern_source_facts, cls._term_source_fact
    cls._subpattern_source_facts = _ORIGINAL_READER
    cls._term_source_fact = _ORIGINAL_SEED
    try:
        return _verified_records(_verify(source))
    finally:
        cls._subpattern_source_facts, cls._term_source_fact = patched


_ORIGINAL_READER = verifier_mod.ContractVerifier._subpattern_source_facts
_ORIGINAL_SEED = verifier_mod.ContractVerifier._term_source_fact


def test_the_matrix_is_the_product() -> None:
    """Every product is a cell bar the destructure reader of a shape with no
    tuple to destructure, and every id names one product."""
    ids = [c.id for c in CELLS]
    assert len(ids) == len(set(ids))
    expected = sum(
        len(_orders(position, reader))
        for source, position, shape, reader, predicate in itertools.product(
            SOURCES, POSITIONS, SHAPES, READERS, PREDICATES)
        if not (reader == "destr" and SHAPES[shape].destr is None))
    assert len(ids) == expected == 4160


# =====================================================================
# The lineage of a term made from a narrowed one (W135's f1, f1b, the
# Option twin, f2, f2b).  A flow that makes a NEW term from a narrowed
# value (an array literal holding it, a `handle`'s stand-in whose leaves
# are it) still carries that narrowing: the narrowing's own query never
# reads a fact read off the new term, and a fact read off it is
# established no further than the narrowing is.
# =====================================================================

NEED = textwrap.dedent("""\
    private fn need(@Int -> @Int)
      requires(@Int.0 > 0)
      ensures(@Int.result == @Int.0)
      effects(pure)
    {
      @Int.0
    }

    """)


def _go(call: str) -> str:
    return textwrap.dedent(f"""\

        public fn go(@Int -> @Int)
          requires(true)
          ensures(true)
          effects(pure)
        {{
          {call}
        }}
        """)


def test_repro_f1_a_narrowing_read_back_through_an_array_literal() -> None:
    """f1: the narrowed tuple is put in an array literal and read back by
    a `match` on `[0]`.  The literal's term is the reader's only owner; it
    was made from the tuple, so the `let`'s own query never reads its fact:
    refuted (E505), as with the reader on the slot.  Was disclosed (E506)."""
    source = POS + NEED + textwrap.dedent("""\
        private fn inner(@Tuple<Int, Int> -> @Int)
          requires(true)
          ensures(true)
          effects(pure)
        {
          let @Tuple<Pos, Int> = @Tuple<Int, Int>.0;
          let @Array<Tuple<Pos, Int>> = [@Tuple<Pos, Int>.0];
          match @Array<Tuple<Pos, Int>>.0[0] { Tuple(@Int, @Int) -> need(@Int.1) }
        }
        """) + _go("inner(Tuple(@Int.0, 0))")
    verified = _verify(source)
    let = _line(source, "let @Tuple<Pos, Int> = @Tuple<Int, Int>.0;")
    assert _at_line(verified, let) == ["violated/E505"]


def test_repro_f1b_an_array_read_back_whose_consumer_is_the_ensures() -> None:
    """f1 with the reader's consumer the function's own postcondition:
    the `let` is refuted (E505), never proved or disclosed from the fact
    read back through the literal.  Was disclosed (E506)."""
    source = POS + textwrap.dedent("""\
        private fn inner(@Tuple<Int, Int> -> @Int)
          requires(true)
          ensures(@Int.result > 0)
          effects(pure)
        {
          let @Tuple<Pos, Int> = @Tuple<Int, Int>.0;
          let @Array<Tuple<Pos, Int>> = [@Tuple<Pos, Int>.0];
          match @Array<Tuple<Pos, Int>>.0[0] { Tuple(@Int, @Int) -> @Int.1 }
        }
        """) + _go("inner(Tuple(@Int.0, 0))")
    verified = _verify(source)
    let = _line(source, "let @Tuple<Pos, Int> = @Tuple<Int, Int>.0;")
    assert _at_line(verified, let) == ["violated/E505"]


def test_repro_f1_option_twin_read_back_through_an_array_literal() -> None:
    """f1's `Option` twin: the payload row is unchecked, so the fact read
    back through the literal is withheld; it was offered to the `let`'s
    own second attempt (the literal's owner is not the `let`'s value) and
    the `let` disclosed (E506).  Its lineage keeps it out: E505."""
    source = POS + NEED + textwrap.dedent("""\
        private fn inner(@Option<Int> -> @Int)
          requires(true)
          ensures(true)
          effects(pure)
        {
          let @Option<Pos> = @Option<Int>.0;
          let @Array<Option<Pos>> = [@Option<Pos>.0];
          match @Array<Option<Pos>>.0[0] { Some(@Int) -> need(@Int.0), None -> 1 }
        }
        """) + _go("inner(Some(@Int.0))")
    verified = _verify(source)
    let = _line(source, "let @Option<Pos> = @Option<Int>.0;")
    assert _at_line(verified, let) == ["violated/E505"]


_F2_TAIL = textwrap.dedent("""\
      let @Option<Pos> = handle[Exn<Int>] { throw(@Int) -> @Option<Pos>.0 } in { @Option<Pos>.0 };
      match @Option<Pos>.0 {
        Some(@Int) -> {
          let @Nat = @Int.0 - 1;
          nat_to_int(@Nat.0)
        },
        None -> 1
      }
    }
    """)


def test_repro_f2_a_handle_whose_leaves_are_a_narrowed_slot() -> None:
    """f2: a `handle` whose clause and body leaves are a slot an unchecked
    payload narrowing typed.  The handle's term is a stand-in the leaves
    do not occur in; its leaves hold the narrowed value, so it is narrowed
    and unestablished, and the `@Nat` the reader's fact proves is Tier 3.
    Was `verified` (the fact had no owner, so it came in as established)."""
    source = POS + textwrap.dedent("""\
        private fn mk(@Int -> @Option<Int>)
          requires(true)
          ensures(true)
          effects(pure)
        {
          Some(@Int.0)
        }

        public fn go(@Int -> @Int)
          requires(true)
          ensures(true)
          effects(pure)
        {
          let @Option<Pos> = mk(@Int.0);
        """) + textwrap.indent(_F2_TAIL, "  ")[2:]
    verified = _verify(source)
    nat = _line(source, "let @Nat = @Int.0 - 1;")
    assert _at_line(verified, nat, "nat_bind") == ["tier3"]


def test_repro_f2b_a_handle_over_an_apply_fn_narrowing() -> None:
    """f2 over `apply_fn`'s result, a program `vera verify` accepts: the
    `@Nat` is Tier 3, its check kept, never `verified`."""
    source = POS + textwrap.dedent("""\
        type MkO = fn(Int -> Option<Int>) effects(pure);

        public fn go(@MkO, @Int -> @Int)
          requires(true)
          ensures(true)
          effects(pure)
        {
          let @Option<Pos> = apply_fn(@MkO.0, @Int.0);
        """) + textwrap.indent(_F2_TAIL, "  ")[2:]
    verified = _verify(source)
    nat = _line(source, "let @Nat = @Int.0 - 1;")
    assert _at_line(verified, nat, "nat_bind") == ["tier3"]


# The coordinator's probes (W155): an unchecked narrowing of an opaque
# `apply_fn` result, disclosed (E506) in a program `vera verify` accepts,
# carried to the reader by a flow the lineage cannot follow.  Each was a
# false proof: the `@Nat` `verified`, and `main_go(0)` traps at its check.
_ACC_DECLS = {
    "generic": textwrap.dedent("""\
        private forall<T> fn ident(@T -> @T)
          requires(true)
          ensures(true)
          effects(pure)
        {
          @T.0
        }

        """),
    "pass": textwrap.dedent("""\
        private fn pass(@Option<Pos> -> @Option<Pos>)
          requires(true)
          ensures(true)
          effects(pure)
        {
          @Option<Pos>.0
        }

        """),
    "closure": "type MkS = fn(Int -> Option<Pos>) effects(pure);\n\n",
}
_ACC_BODY = {
    "generic": ("let @Option<Pos> = apply_fn(@MkO.0, @Int.0);",
                "ident(@Option<Pos>.0)"),
    "pass": ("let @Option<Pos> = apply_fn(@MkO.0, @Int.0);",
             "pass(@Option<Pos>.0)"),
    "state": ("let @Option<Pos> = apply_fn(@MkO.0, @Int.0);\n"
              "let @Option<Pos> = handle[State<Option<Pos>>](@Option<Pos> = "
              "Some(1)) { get(@Unit) -> { resume(@Option<Pos>.0) }, "
              "put(@Option<Pos>) -> { resume(()) } } in "
              "{ put(@Option<Pos>.0); get(()) };", "@Option<Pos>.0"),
    "closure": ("let @Option<Pos> = apply_fn(@MkO.0, @Int.0);\n"
                "let @MkS = fn(@Int -> @Option<Pos>) effects(pure) "
                "{ @Option<Pos>.0 };", "apply_fn(@MkS.0, 0)"),
    "a_norow": ("let @Option<Pos> = handle[Exn<Option<Pos>>] "
                "{ throw(@Option<Pos>) -> @Option<Pos>.0 } in "
                "{ let @Option<Pos> = apply_fn(@MkO.0, @Int.0); "
                "throw(@Option<Pos>.0) };", "@Option<Pos>.0"),
}


def _acc_program(probe: str) -> str:
    """One probe: `go` narrows an `apply_fn` result and reads it back."""
    narrow, scrut = _ACC_BODY[probe]
    extra = ", @Option<Pos>" if probe == "a_norow" else ""
    arg = ", None" if probe == "a_norow" else ""
    body = textwrap.indent(narrow, "  ")
    return (POS + "type MkO = fn(Int -> Option<Int>) effects(pure);\n\n"
            + _ACC_DECLS.get(probe, "")
            + f"public fn go(@MkO{extra}, @Int -> @Int)\n  requires(true)\n"
            + "  ensures(true)\n  effects(pure)\n{\n" + body + "\n"
            + f"  match {scrut} {{\n    Some(@Int) -> {{\n"
            + "      let @Nat = @Int.0 - 1;\n      nat_to_int(@Nat.0)\n"
            + "    },\n    None -> 1\n  }\n}\n\n"
            + "public fn main_go(@Int -> @Int)\n  requires(true)\n"
            + "  ensures(true)\n  effects(pure)\n{\n"
            + "  go(fn(@Int -> @Option<Int>) effects(pure) { Some(@Int.0) }"
            + f"{arg}, @Int.0)\n}}\n")


def _acc_check(probe: str) -> None:
    source = _acc_program(probe)
    verified = _verify(source)
    assert verified.ok, probe
    nat = _line(source, "let @Nat = @Int.0 - 1;")
    assert _at_line(verified, nat, "nat_bind") == ["tier3"], probe
    ran = pipeline.run(source, "main_go", [0], file=FILE)
    assert ran.trap is not None, (probe, ran.value)
    assert str(ran.trap).startswith(_OWN_CHECK["nat"]), (probe, str(ran.trap))


def test_repro_acc_generic_a_generic_call_carries_the_narrowing() -> None:
    _acc_check("generic")


def test_repro_acc_pass_a_non_generic_call_carries_the_narrowing() -> None:
    """A pure first-order call handed the unchecked value: `pass`'s own
    return row establishes nothing about the argument it returns, so its
    result is noted as made from the argument's narrowing."""
    _acc_check("pass")


def test_repro_acc_state_a_get_carries_the_put_narrowing() -> None:
    _acc_check("state")


def test_repro_acc_closure_an_apply_fn_carries_the_capture() -> None:
    _acc_check("closure")


def test_repro_a_norow_a_clause_binder_carries_the_thrown_narrowing() -> None:
    _acc_check("a_norow")


# The call rule of `_note_minted`: a call to a pure callee none of whose
# parameters may hold a function is linked through its arguments.  Beside
# an unchecked narrowing elsewhere in `go` (an `apply_fn` result, disclosed
# E506), such a call with a clean argument keeps its result's facts; the
# same call handed the unchecked value does not (`acc_pass` above), and a
# call to an effectful callee or to one with a function-typed parameter
# keeps the function-wide rule.
_R1_CALLEES = {
    "pure": ("fn mk(@Int -> @Option<Pos>)", "pure", "mk(5)"),
    "effectful": ("fn mk(@Int -> @Option<Pos>)", "<IO>", "mk(5)"),
    "higher_order": ("fn mk(@MkO, @Int -> @Option<Pos>)", "pure",
                     "mk(@MkO.0, 5)"),
}
_R1_EXPECT = {"pure": ["verified"], "effectful": ["tier3"],
              "higher_order": ["tier3"]}


def _r1_program(callee: str) -> str:
    sig, effects, call = _R1_CALLEES[callee]
    return (POS + "type MkO = fn(Int -> Option<Int>) effects(pure);\n\n"
            + f"private {sig}\n  requires(true)\n  ensures(true)\n"
            + f"  effects({effects})\n{{\n  Some(5)\n}}\n\n"
            + "public fn go(@MkO, @Int -> @Int)\n  requires(true)\n"
            + f"  ensures(true)\n  effects({effects})\n{{\n"
            + "  let @Option<Pos> = apply_fn(@MkO.0, @Int.0);\n"
            + f"  match {call} {{\n    Some(@Int) -> {{\n"
            + "      let @Nat = @Int.0 - 1;\n      nat_to_int(@Nat.0)\n"
            + "    },\n    None -> 1\n  }\n}\n")


@pytest.mark.parametrize("callee", list(_R1_CALLEES))
def test_repro_a_pure_first_order_call_is_linked_through_its_arguments(
        callee: str) -> None:
    source = _r1_program(callee)
    verified = _verify(source)
    assert verified.ok, callee
    nat = _line(source, "let @Nat = @Int.0 - 1;")
    assert _at_line(verified, nat, "nat_bind") == _R1_EXPECT[callee], callee


#: A postcondition that reads the result's tag and not its payload: the
#: callee's facts are read through a reference to the result.
_TAG_ENSURES = "ensures(match @Option<Pos>.result { Some(_) -> true, None -> {0} })"


def test_repro_a_reference_to_a_clean_call_result_keeps_its_note() -> None:
    """The call rule is the producer's: `@Option<Pos>.result` in `mk`'s
    postcondition, read at the call, is a reference to a result the rule
    left clean, so the payload's `Pos` still proves the caller's `Nat`
    (it was noted under the function-wide rule, and withheld, before)."""
    source = _r1_program("pure").replace(
        "ensures(true)\n  effects(pure)\n{\n  Some(5)",
        _TAG_ENSURES.replace("{0}", "false")
        + "\n  effects(pure)\n{\n  Some(5)", 1)
    assert "@Option<Pos>.result" in source
    verified = _verify(source)
    assert verified.ok
    nat = _line(source, "let @Nat = @Int.0 - 1;")
    assert _at_line(verified, nat, "nat_bind") == ["verified"]


def test_repro_a_reference_to_an_unchecked_call_result_keeps_its_note() -> None:
    """The counterpart: `pass` handed the unchecked value, its postcondition
    reading its result's tag, keeps the result noted as made from the
    argument's narrowing, so the `Nat` is not proved and its check traps."""
    source = _acc_program("pass").replace(
        "ensures(true)\n  effects(pure)\n{\n  @Option<Pos>.0",
        _TAG_ENSURES.replace("{0}", "true")
        + "\n  effects(pure)\n{\n  @Option<Pos>.0", 1)
    assert "@Option<Pos>.result" in source
    verified = _verify(source)
    assert verified.ok
    nat = _line(source, "let @Nat = @Int.0 - 1;")
    assert _at_line(verified, nat, "nat_bind") == ["tier3"]
    ran = pipeline.run(source, "main_go", [0], file=FILE)
    assert ran.trap is not None, ran.value
    assert str(ran.trap).startswith(_OWN_CHECK["nat"]), str(ran.trap)


# A pure first-order callee whose own narrowing has no row (issue 1542's
# line: a value let-bound from a construction at an unrefined type counts
# as built at the site) returns an unchecked value its table does not
# answer for, and the call rule reads its result as established.  False at
# main without the call rule too (`go` with no unchecked narrowing).
_UNLISTED_CALLEE = POS + "type MkO = fn(Int -> Option<Int>) effects(pure);\n\n" + \
    textwrap.dedent("""\
    private fn mk(@Int -> @Option<Pos>)
      requires(true)
      ensures(true)
      effects(pure)
    {
      let @Option<Int> = Some(@Int.0);
      let @Option<Pos> = @Option<Int>.0;
      @Option<Pos>.0
    }

    public fn go(@MkO, @Int -> @Int)
      requires(true)
      ensures(true)
      effects(pure)
    {
      let @Option<Pos> = apply_fn(@MkO.0, @Int.0);
      match mk(@Int.0) {
        Some(@Int) -> {
          let @Nat = @Int.0 - 1;
          nat_to_int(@Nat.0)
        },
        None -> 1
      }
    }

    public fn main_go(@Int -> @Int)
      requires(true)
      ensures(true)
      effects(pure)
    {
      go(fn(@Int -> @Option<Int>) effects(pure) { Some(@Int.0) }, @Int.0)
    }
    """)


def test_repro_a_callee_whose_narrowing_has_no_row_is_not_trusted() -> None:
    """The callee's `let @Option<Pos> = @Option<Int>.0` over a slot bound to
    a construction has its record now: the sweep below a value's head
    (#1542 rule 3) refuses the payload (`E505`, its one refusal), and the
    caller's `let @Nat` over the call's payload is Tier 3, not proved from
    it."""
    source = _UNLISTED_CALLEE
    verified = _verify(source)
    narrowing = _line(source, "let @Option<Pos> = @Option<Int>.0;")
    assert _at_line(verified, narrowing) == ["violated/E505"]
    assert [(d.error_code, d.location.line)
            for d in verified.diagnostics if d.severity == "error"] == [
                ("E505", narrowing)]
    nat = _line(source, "let @Nat = @Int.0 - 1;")
    assert _at_line(verified, nat, "nat_bind") == ["tier3"]


# An effect operation's result is not noted by the function-wide rule (a
# `get` over a refined cell whose initial value is a proved literal keeps
# its facts).  What that leaves open: a `get` read inside the handle's body
# after a `put` of the unchecked value.  (`acc_state` above reads the value
# at the handle's own result, a stand-in the rule still notes.)
_STATE_UNCHECKED_GET = ("#1931: a value written to a `State` cell by an "
                        "unchecked narrowing and read back by `get` is read "
                        "as established; deciding it needs a row's status, "
                        "which is known only after the facts are assumed")
_STATE_IN_BODY = POS + "type MkO = fn(Int -> Option<Int>) effects(pure);\n\n" + \
    textwrap.dedent("""\
    public fn go(@MkO, @Int -> @Int)
      requires(true)
      ensures(true)
      effects(pure)
    {
      let @Option<Pos> = apply_fn(@MkO.0, @Int.0);
      handle[State<Option<Pos>>](@Option<Pos> = Some(1)) {
        get(@Unit) -> { resume(@Option<Pos>.0) },
        put(@Option<Pos>) -> { resume(()) }
      } in {
        put(@Option<Pos>.0);
        match get(()) {
          Some(@Int) -> {
            let @Nat = @Int.0 - 1;
            nat_to_int(@Nat.0)
          },
          None -> 1
        }
      }
    }

    public fn main_go(@Int -> @Int)
      requires(true)
      ensures(true)
      effects(pure)
    {
      go(fn(@Int -> @Option<Int>) effects(pure) { Some(@Int.0) }, @Int.0)
    }
    """)


@pytest.mark.xfail(
    strict=True, raises=AssertionError, reason=_STATE_UNCHECKED_GET)
def test_repro_a_get_in_the_body_reads_back_the_put_narrowing() -> None:
    source = _STATE_IN_BODY
    nat = _line(source, "let @Nat = @Int.0 - 1;")
    assert _at_line(_verify(source), nat, "nat_bind") == ["tier3"]


def test_repro_the_two_open_fixtures_verify_run_and_hold_their_row() -> None:
    """What the expected failure above takes as given, outside it: a strict
    expected failure counts any failure of its body as the one it names, so
    a fixture that stopped verifying, or whose row went missing, would pass
    as expected.  `_STATE_IN_BODY` verifies with no error, its run stops on
    the `@Nat` check of the `let`, and that line has its one `nat_bind`
    row; the row's status alone is the expected failure.

    `_UNLISTED_CALLEE` is refused now (#1542 rule 3): its one error is the
    `E505` at the callee's `let @Option<Pos> = @Option<Int>.0`, and its run
    still stops on the same `@Nat` check, which keeps its one row."""
    for source in (_UNLISTED_CALLEE, _STATE_IN_BODY):
        verified = _verify(source)
        if source is _UNLISTED_CALLEE:
            narrowing = _line(source, "let @Option<Pos> = @Option<Int>.0;")
            assert not verified.ok
            assert [(d.error_code, d.location.line)
                    for d in verified.diagnostics
                    if d.severity == "error"] == [("E505", narrowing)]
        else:
            assert verified.ok
        ran = pipeline.run(source, "main_go", [0], file=FILE)
        assert ran.trap is not None, ran.value
        assert str(ran.trap).startswith(_OWN_CHECK["nat"]), str(ran.trap)
        nat = _line(source, "let @Nat = @Int.0 - 1;")
        assert len(_at_line(verified, nat, "nat_bind")) == 1


# =====================================================================
# The class instrument for the lineage (#1897, W145).  Every flow that
# carries a narrowed value to a reader in the same function: the fact the
# reader takes off the value's type is tied to the narrowing that typed it,
# whatever the flow made of the value on the way.
#
# Axes: FLOW (how the value reaches the reader) x SHAPE (where the
# refinement sits) x CONSUMER (what reads the fact) x NARROWING (u: a `let`
# over a parameter the solver refutes, no check; c: a `Nat` component, whose
# check code generation emits; p: a constructor over a parameter the
# function's `requires` establishes).  Each cell is a differential: `vera
# verify` (the narrowing's row, the consumer's obligation, and the row again
# with every reader fact withheld) against `vera run` of `go` at a violating
# input (-3, not the zero a stand-in takes) and a satisfying one (7).
#
# 1. No false Tier 1: under (u) the consumer is not `verified`, unless the
#    violating run is stopped by a check on the flow before the consumer's
#    own (a closure's return check: the flow established the value).
# 2. No demotion: under (u) the narrowing's row is what it is with every
#    reader fact withheld, and `violated` (E505) wherever it is the `let`
#    the direct flow writes (the clause-leaf flow narrows a clause binder the
#    solver cannot read: disclosed, E506, with or without the reader).
# 3. Nothing withheld that holds: under (c) and (p) the consumer is
#    `verified`, or as it is on the direct flow.
# 4. The run agrees: a violating input never returns normally past a
#    `verified` consumer; and the satisfying input returns the value the
#    flow carried (so the template carries it at all).
#
# No flow is refused by the language: every cell type-checks.  The cells
# that fail an assertion are strict xfails named in FLOW_MEMBERS.
# =====================================================================

FLOW_VIOLATING = -3
FLOW_SATISFYING = 7


@dataclass(frozen=True)
class FlowShape:
    wrap: str      # the type, over {x}
    ctor: str      # a value, over {e}
    lit: str       # a literal the refinement proves
    pattern: str   # the reader's pattern
    ref: str       # the refined component, inside the arm
    other: str     # the other arms


FLOW_SHAPES = {
    "tuple": FlowShape("Tuple<{x}, Int>", "Tuple({e}, 0)", "Tuple(1, 0)",
                       "Tuple(@Int, @Int)", "@Int.1", ""),
    "option": FlowShape("Option<{x}>", "Some({e})", "Some(1)",
                        "Some(@Int)", "@Int.0", ",\n    None -> 1"),
    "nested": FlowShape("Tuple<Tuple<{x}, Int>, Int>", "Tuple(Tuple({e}, 0), 0)",
                        "Tuple(Tuple(1, 0), 0)", "Tuple(Tuple(@Int, @Int), @Int)",
                        "@Int.2", ""),
}
FLOWS = ("direct", "array_literal", "array_append", "map", "if_join",
         "match_join", "block_tail", "handle_body", "clause_outer",
         "clause_leaf", "throw_outer", "throw_inner", "throw_inner_noouter",
         "closure", "generic", "state", "pass")
# The second source of an unchecked narrowing (W155): an opaque `apply_fn`
# result, whose row is disclosed (E506) and which `vera verify` accepts,
# over every flow that held a soundness member and the direct control.
FLOW_SOURCES = ("param", "apply")
APPLY_FLOWS = ("direct", "throw_inner", "throw_inner_noouter", "closure",
               "generic", "state", "pass")
# `callee`: the value is handed whole to `take`, whose `ensures` reads the
# component through its parameter's type, and `inner`'s `ensures` rests on
# `take`'s (W166).
FLOW_CONSUMERS = {"requires": "call_pre", "nat": "nat_bind", "ensures": "ensures",
                  "callee": "ensures"}
NARROWINGS = ("u", "c", "p")

# The consumer's own check, as the run names its trap.  A `callee` consumer
# is witnessed false by `take`'s check or by `inner`'s.
_OWN_CHECK = {"requires": "Precondition violation in need(",
              "nat": "Negative value bound into a @Nat slot",
              "ensures": "Postcondition violation in inner(",
              "callee": "Postcondition violation in "}

# The 38 soundness members W145 found (a thrown value, a generic call's
# result, a `State` `get`, an `Option` closure result) are closed by the
# minted-term rule (`ContractVerifier._note_minted`, W155); every member
# left is an incompleteness.
_JOIN_NAT = ("a checked `Nat` component through a join with a literal leaf: "
             "the reader's fact is lost entirely, the consumer is REFUTED "
             "(E501/E503/postcondition) though it holds; the same at main")
_CLOSURE_ENSURES = ("an `ensures` over a closure's `apply_fn` result is "
                    "Tier 3 (E522, body undecidable) where the direct flow "
                    "proves it; the same at main")


def _flow_members() -> dict[str, str]:
    members: dict[str, str] = {}
    # A `callee` consumer reads the component through `take`'s parameter
    # type, not through the join, so the join's loss does not reach it.
    for shape, consumer in itertools.product(FLOW_SHAPES, ("requires", "nat", "ensures")):
        for flow in ("if_join", "match_join"):
            members[f"{flow}-{shape}-{consumer}-c"] = "incompleteness: " + _JOIN_NAT
    for shape, consumer, narrowing in itertools.product(
            FLOW_SHAPES, ("ensures", "callee"), ("c", "p")):
        members[f"closure-{shape}-{consumer}-{narrowing}"] = (
            "incompleteness: " + _CLOSURE_ENSURES)
    return members


FLOW_MEMBERS = _flow_members()


@dataclass(frozen=True)
class FlowCell:
    flow: str
    shape: str
    consumer: str
    narrowing: str
    source: str = "param"

    @property
    def id(self) -> str:
        tail = "" if self.source == "param" else f"-{self.source}"
        return f"{self.flow}-{self.shape}-{self.consumer}-{self.narrowing}{tail}"


def _flow_statements(flow: str, s: str, lit: str, narrow: str,
                     leaf: str) -> tuple[list[str], str, str]:
    """The statements that carry the narrowed value, the reader's
    scrutinee, and the extra declarations the flow needs."""
    slot = f"@{s}.0"
    if flow == "direct":
        return [narrow], slot, ""
    if flow in ("array_literal", "array_append"):
        made = f"[{slot}]" if flow == "array_literal" else f"array_append([], {slot})"
        return [narrow, f"let @Array<{s}> = {made};"], f"@Array<{s}>.0[0]", ""
    if flow == "map":
        return ([narrow, f"let @Map<Int, {s}> = map_insert(map_new(), 0, {slot});"],
                f"map_get(@Map<Int, {s}>.0, 0)", "")
    joined = {
        "if_join": f"if true then {{ {slot} }} else {{ {lit} }}",
        "match_join": f"match 0 {{ 0 -> {slot}, _ -> {lit} }}",
        "block_tail": f"{{ let @Bool = true; {slot} }}",
        "handle_body": f"handle[Exn<Int>] {{ throw(@Int) -> {lit} }} in {{ {slot} }}",
        "clause_outer": f"handle[Exn<Int>] {{ throw(@Int) -> {slot} }} in {{ throw(1) }}",
        "throw_outer": f"handle[Exn<{s}>] {{ throw(@{s}) -> {slot} }} in {{ throw({slot}) }}",
        "state": (f"handle[State<{s}>](@{s} = {lit}) {{ get(@Unit) -> {{ resume(@{s}.0) }}, "
                  f"put(@{s}) -> {{ resume(()) }} }} in {{ put({slot}); get(()) }}"),
    }
    if flow in joined:
        return [narrow, f"let @{s} = {joined[flow]};"], slot, ""
    if flow == "clause_leaf":
        return [f"let @{s} = {leaf};"], slot, ""
    if flow in ("throw_inner", "throw_inner_noouter"):
        outer = [f"let @{s} = {lit};"] if flow == "throw_inner" else []
        return outer + [f"let @{s} = handle[Exn<{s}>] {{ throw(@{s}) -> {slot} }} in {{",
                        f"  {narrow}", f"  throw({slot})", "};"], slot, ""
    if flow == "closure":
        return ([narrow, f"let @MkS = fn(@Int -> @{s}) effects(pure) {{ {slot} }};"],
                "apply_fn(@MkS.0, 0)", f"type MkS = fn(Int -> {s}) effects(pure);\n\n")
    if flow == "pass":
        # A NON-generic pass-through: its return type is the narrowed one,
        # and it returns the argument it was handed (W155).
        return [narrow], f"pass({slot})", textwrap.dedent(f"""\
            private fn pass(@{s} -> @{s})
              requires(true)
              ensures(true)
              effects(pure)
            {{
              @{s}.0
            }}

            """)
    assert flow == "generic", flow
    return [narrow], f"ident({slot})", textwrap.dedent("""\
        private forall<T> fn ident(@T -> @T)
          requires(true)
          ensures(true)
          effects(pure)
        {
          @T.0
        }

        """)


def _flow_program(cell: FlowCell) -> tuple[str, str, str]:
    """The program, the narrowing's line text and the consumer's."""
    sh = FLOW_SHAPES[cell.shape]
    s = sh.wrap.format(x="Nat" if cell.narrowing == "c" else "Pos")
    base = sh.wrap.format(x="Int")
    if cell.narrowing == "p":
        param, pre, call = "@Int", "@Int.0 > 0", "inner(@Int.0)"
        narrow = f"let @{s} = {sh.ctor.format(e='@Int.0')};"
        leaf = (f"handle[Exn<Int>] {{ throw(@Int) -> {sh.ctor.format(e='@Int.1')} }} "
                "in { throw(@Int.0) }")
    elif cell.source == "apply":
        param, pre = "@MkO, @Int", "true"
        call = (f"inner(fn(@Int -> @{base}) effects(pure) "
                f"{{ {sh.ctor.format(e='@Int.0')} }}, @Int.0)")
        narrow = f"let @{s} = apply_fn(@MkO.0, @Int.0);"
        leaf = ""
    else:
        param, pre = f"@{base}", "true"
        call = f"inner({sh.ctor.format(e='@Int.0')})"
        narrow = f"let @{s} = @{base}.0;"
        leaf = f"handle[Exn<{base}>] {{ throw(@{base}) -> @{base}.0 }} in {{ throw(@{base}.0) }}"
    stmts, scrut, decls = _flow_statements(cell.flow, s, sh.lit, narrow, leaf)
    if cell.source == "apply":
        decls = f"type MkO = fn(Int -> {base}) effects(pure);\n\n" + decls
    narrow_line = stmts[0] if cell.flow == "clause_leaf" else narrow
    ge = ">=" if cell.narrowing == "c" else ">"
    ensures = "true"
    if cell.consumer == "requires":
        decls += textwrap.dedent(f"""\
            private fn need(@Int -> @Int)
              requires(@Int.0 {ge} 0)
              ensures(@Int.result == @Int.0)
              effects(pure)
            {{
              @Int.0
            }}

            """)
        body = f"need({sh.ref})"
        consumer = f"{sh.pattern} -> {body}"
    elif cell.consumer == "nat":
        bind = f"let @Nat = {sh.ref}{'' if cell.narrowing == 'c' else ' - 1'};"
        body, consumer = f"{{\n      {bind}\n      nat_to_int(@Nat.0)\n    }}", bind
    else:
        ensures = f"@Int.result {ge} 0"
        body, consumer = sh.ref, f"ensures({ensures})"
    arm = f"{sh.pattern} -> {body}{sh.other}"
    if cell.consumer == "callee":
        le = "<=" if cell.narrowing == "c" else "<"
        decls += (f"private fn take(@{s} -> @Int)\n  requires(true)\n"
                  f"  ensures(0 {le} @Int.result)\n  effects(pure)\n{{\n"
                  f"  match @{s}.0 {{\n    {arm}\n  }}\n}}\n\n")
        reader = (f"match {scrut} {{\n    Some(@{s}) -> take(@{s}.0),\n"
                  "    None -> 1\n  }" if cell.flow == "map" else f"take({scrut})")
    elif cell.flow == "map":
        reader = (f"match {scrut} {{\n    Some(@{s}) -> match @{s}.0 {{\n    {arm}\n    }},\n"
                  "    None -> 1\n  }")
    else:
        reader = f"match {scrut} {{\n    {arm}\n  }}"
    lines = "\n".join(f"  {t}" for t in stmts)
    go_pre = "@Int.0 > 0" if cell.narrowing == "p" else "true"
    source = (POS + decls
              + f"private fn inner({param} -> @Int)\n  requires({pre})\n"
              + f"  ensures({ensures})\n  effects(pure)\n{{\n{lines}\n  {reader}\n}}\n\n"
              + f"public fn go(@Int -> @Int)\n  requires({go_pre})\n  ensures(true)\n"
              + f"  effects(pure)\n{{\n  {call}\n}}\n")
    return source, narrow_line, consumer


def _first_line(source: str, text: str) -> int:
    for n, ln in enumerate(source.splitlines(), 1):
        if ln.strip().startswith(text.strip()):
            return n
    raise AssertionError(f"no line {text!r}")


def _flow_verdicts(cell: FlowCell) -> tuple[list[str], list[str]]:
    """The narrowing's rows and the consumer's obligation, in `inner`."""
    source, narrow, consumer = _flow_program(cell)
    verified = _verify(source)
    at_narrow, at_consumer = _first_line(source, narrow), _first_line(source, consumer)
    inner = [o for o in verified.obligations if o.fn_name == "inner"]
    rows = sorted(_status(o) for o in inner if o.line == at_narrow
                  and o.kind in ("refine_bind", "nat_bind"))
    used = sorted(_status(o) for o in inner if o.line == at_consumer
                  and o.kind == FLOW_CONSUMERS[cell.consumer])
    assert used, (cell.id, "no consumer obligation")
    return rows, used


def _flow_run(source: str, arg: int) -> tuple[str, Any]:
    ran = pipeline.run(source, "go", [arg], file=FILE)
    assert ran.compiled is not None and ran.compiled.ok, (arg, "no compile")
    if ran.trap is not None:
        return "trap", str(ran.trap).splitlines()[0]
    return "ret", ran.value


FLOW_CELLS = [FlowCell(*p) for p in itertools.product(
    FLOWS, FLOW_SHAPES, FLOW_CONSUMERS, NARROWINGS)] + [
    FlowCell(flow, shape, consumer, "u", "apply")
    for flow, shape, consumer in itertools.product(
        APPLY_FLOWS, FLOW_SHAPES, FLOW_CONSUMERS)]


def _flow_param(cell: FlowCell) -> Any:
    reason = FLOW_MEMBERS.get(cell.id)
    marks = [pytest.mark.xfail(strict=True, reason=reason)] if reason else []
    return pytest.param(cell, id=cell.id, marks=marks)


def test_the_flow_matrix_is_the_product() -> None:
    """Every flow, shape, consumer and narrowing is a cell, every member
    names a cell, and the direct flow (the yardstick) has none."""
    ids = [c.id for c in FLOW_CELLS]
    assert len(ids) == len(set(ids)) == 17 * 3 * 4 * 3 + 7 * 3 * 4 == 696
    assert set(FLOW_MEMBERS) <= set(ids)
    assert {c.source for c in FLOW_CELLS} == set(FLOW_SOURCES)
    assert not [m for m in FLOW_MEMBERS if m.startswith("direct-")]


@pytest.mark.parametrize("cell", [_flow_param(c) for c in FLOW_CELLS])
def test_a_flow_keeps_the_narrowings_lineage(
        cell: FlowCell, monkeypatch: pytest.MonkeyPatch) -> None:
    source, _, _ = _flow_program(cell)
    rows, used = _flow_verdicts(cell)
    violating = _flow_run(source, FLOW_VIOLATING)
    satisfying = _flow_run(source, FLOW_SATISFYING)
    expect = FLOW_SATISFYING - (1 if cell.consumer == "nat" and cell.narrowing != "c" else 0)
    # 4, and the template carries the value at all.
    assert satisfying == ("ret", expect), (cell.id, satisfying)
    assert not ("verified" in used and violating[0] == "ret"), (cell.id, used, violating)
    if cell.narrowing == "u":
        # 1: no false Tier 1, unless a check on the flow stopped the value.
        own = violating[0] == "trap" and violating[1].startswith(_OWN_CHECK[cell.consumer])
        assert "verified" not in used or not own, (cell.id, used, violating)
        # 2: no demotion: the row is the row with the readers withheld.
        with monkeypatch.context() as m:
            m.setattr(verifier_mod.ContractVerifier, "_subpattern_source_facts",
                      lambda self, scrutinee, scrutinee_z3, pattern, smt: [])
            withheld, _ = _flow_verdicts(cell)
        assert rows == withheld, (cell.id, rows, withheld)
        if cell.source == "apply":
            # Disclosed, and the program accepted: the false proof would
            # ship.
            assert rows == ["tier3_unguarded/E506"], (cell.id, rows)
            assert _verify(source).ok, cell.id
        elif cell.flow != "clause_leaf":
            assert rows == ["violated/E505"], (cell.id, rows)
    else:
        # 3: nothing withheld that holds.
        # The direct flow is the yardstick, and it proves: a checked or
        # proved narrowing read where it is made establishes the fact, so a
        # direct refusal is a refusal of a valid program, not a baseline.
        direct = _flow_verdicts(FlowCell("direct", cell.shape, cell.consumer,
                                         cell.narrowing))[1]
        assert direct == ["verified"], (cell.id, direct)
        assert used == ["verified"], (cell.id, used, direct)



# A callee's facts about its result follow the result's note (W166).  A
# callee's postcondition, its refined return's predicate and the refinements
# inside its return type are facts its proof drew from what its parameters'
# types state; where the call's result is noted unestablished (an argument
# holds a narrowing with no check, or the function-wide rule), they are
# withheld with the result's type facts, so a proof that needs one is Tier 3.
# The consumer here is the callee's contract, not a `match` reader of the
# narrowed value's type.
_CALLEE_OK = textwrap.dedent("""\
    private fn ok(@Option<Pos> -> @Bool)
      requires(true)
      ensures(@Bool.result)
      effects({eff})
    {{
      match @Option<Pos>.0 {{
        Some(@Int) -> @Int.0 > 0,
        None -> true
      }}
    }}

    """)
_CALLEE_PASS = textwrap.dedent("""\
    private fn pass(@Option<Pos> -> @Option<Pos>)
      requires(true)
      ensures(true)
      effects(pure)
    {
      @Option<Pos>.0
    }

    """)
_CALLEE_MAIN = textwrap.dedent("""\

    public fn main_go(@Int -> @{ret})
      requires(true)
      ensures(true)
      effects({eff})
    {{
      go(fn(@Int -> @Option<Int>) effects(pure) {{ Some(@Int.0) }}, @Int.0)
    }}
    """)


def _callee_program(tail: str, eff: str = "pure", extra: str = "") -> str:
    """`go` narrows an `apply_fn` result with no check (E506) and hands it
    to `ok`, whose `ensures(@Bool.result)` reads the payload as positive."""
    return (POS + "type MkO = fn(Int -> Option<Int>) effects(pure);\n\n"
            + _CALLEE_OK.format(eff=eff) + extra
            + "public fn go(@MkO, @Int -> @Bool)\n  requires(true)\n"
            + f"  ensures(@Bool.result)\n  effects({eff})\n{{\n"
            + "  let @Option<Pos> = apply_fn(@MkO.0, @Int.0);\n"
            + f"  {tail}\n}}\n" + _CALLEE_MAIN.format(ret="Bool", eff=eff))


def _callee_check(source: str) -> None:
    verified = _verify(source)
    assert verified.ok
    ensures = [_status(o) for o in verified.obligations
               if o.fn_name == "go" and o.kind == "ensures"]
    assert ensures and "verified" not in ensures, ensures
    ran = pipeline.run(source, "main_go", [0], file=FILE)
    assert ran.trap is not None, ran.value
    assert str(ran.trap).startswith("Postcondition violation in"), str(ran.trap)
    held = pipeline.run(source, "main_go", [3], file=FILE)
    assert held.trap is None and held.value == 1, (held.trap, held.value)


def test_repro_a_callees_postcondition_over_an_unchecked_argument() -> None:
    """g2: `ok(@Option<Pos>.0)` over the `apply_fn` narrowing; `ok`'s
    `ensures` is the narrowing's reader, through its parameter's type."""
    _callee_check(_callee_program("ok(@Option<Pos>.0)"))


def test_repro_a_callees_postcondition_carried_once() -> None:
    """The call rule links `pass`'s result to the narrowing; `ok`'s result,
    made from it, is noted, and `ok`'s `ensures` is withheld."""
    _callee_check(_callee_program("ok(pass(@Option<Pos>.0))",
                                  extra=_CALLEE_PASS))


def test_repro_a_callees_postcondition_under_the_function_wide_rule() -> None:
    """An effectful `ok` is no callee the call rule frees: its result is
    noted by the function-wide rule, and its `ensures` follows."""
    _callee_check(_callee_program("ok(@Option<Pos>.0)", eff="<IO>"))


def test_a_callees_postcondition_over_a_checked_narrowing_is_kept() -> None:
    """The control: beside the unchecked `apply_fn` narrowing, `ok` is
    handed a narrowing `go`'s `requires` proves, so `ok`'s result is not
    noted and its `ensures` proves `go`'s: the rule is no blanket."""
    source = (POS + "type MkO = fn(Int -> Option<Int>) effects(pure);\n\n"
              + _CALLEE_OK.format(eff="pure")
              + textwrap.dedent("""\
                public fn go(@MkO, @Int -> @Bool)
                  requires(@Int.0 > 0)
                  ensures(@Bool.result)
                  effects(pure)
                {
                  let @Option<Pos> = apply_fn(@MkO.0, @Int.0);
                  let @Option<Pos> = Some(@Int.0);
                  ok(@Option<Pos>.0)
                }
                """))
    verified = _verify(source)
    assert verified.ok
    unchecked = _line(source, "let @Option<Pos> = apply_fn(@MkO.0, @Int.0);")
    assert _at_line(verified, unchecked) == ["tier3_unguarded/E506"]
    proved = _line(source, "let @Option<Pos> = Some(@Int.0);")
    assert _at_line(verified, proved) == ["verified"]
    ensures = [_status(o) for o in verified.obligations
               if o.fn_name == "go" and o.kind == "ensures"]
    assert ensures == ["verified"], ensures


_CALLEE_N = POS + "type MkO = fn(Int -> Option<Int>) effects(pure);\n\n" + \
    textwrap.dedent("""\
    private fn n(@Option<Pos> -> @Int)
      requires(true)
      ensures(@Int.result > 0)
      effects(pure)
    {
      match @Option<Pos>.0 {
        Some(@Int) -> @Int.0,
        None -> 1
      }
    }

    public fn go(@MkO, @Int -> @Int)
      requires(true)
      ensures(true)
      effects(pure)
    {
      let @Option<Pos> = apply_fn(@MkO.0, @Int.0);
      let @Nat = n(@Option<Pos>.0) - 1;
      nat_to_int(@Nat.0)
    }
    """) + _CALLEE_MAIN.format(ret="Int", eff="pure")


def test_repro_a_callees_int_postcondition_a_later_row_needs() -> None:
    source = _CALLEE_N
    verified = _verify(source)
    assert verified.ok
    nat = _line(source, "let @Nat = n(@Option<Pos>.0) - 1;")
    assert _at_line(verified, nat, "nat_bind") == ["tier3"]
    ran = pipeline.run(source, "main_go", [0], file=FILE)
    assert ran.trap is not None, ran.value


_KEPT_IN_A_CALL = POS + textwrap.dedent("""\
    private fn need(@Tuple<Pos, Int> -> @Int)
      requires(match @Tuple<Pos, Int>.0 { Tuple(@Pos, @Int) -> true })
      ensures(true)
      effects(pure)
    {
      1
    }

    public fn go(@Tuple<Int, Int>, @Int -> @Int)
      requires(match @Tuple<Int, Int>.0 { Tuple(@Int, @Int) -> @Int.1 > 0 || @Int.2 <= 5 })
      ensures(@Int.result > 0)
      effects(pure)
    {
      let @Tuple<Nat, Int> = @Tuple<Int, Int>.0;
      let @Int = if @Int.0 > 5 then { need(@Tuple<Int, Int>.0) } else { 0 };
      match @Tuple<Nat, Int>.0 {
        Tuple(@Nat, @Int) -> nat_to_int(@Nat.0)
      }
    }

    public fn main_go(@Int -> @Int)
      requires(true)
      ensures(true)
      effects(pure)
    {
      go(Tuple(@Int.0, 0), @Int.0)
    }
    """)


def test_repro_a_kept_fact_read_in_a_call_holds_under_its_binding() -> None:
    """PR #1933 review (c4702825865): the argument's narrowing at `need` is
    checked, so the fact `need`'s `requires` `match` reads off its formal,
    `0 < fst`, is kept; it holds only under the call's binding, as a
    withheld one is held (rule 3).  Kept bare, it proved `go`'s `ensures`
    on the `else` branch, where `need` is never called: `verified` beside a
    run that returns 0.  `main` refutes it (E500)."""
    source = _KEPT_IN_A_CALL
    verified = pipeline.verify(source, file=FILE)
    ensures = [_status(o) for o in verified.obligations
               if o.fn_name == "go" and o.kind == "ensures"]
    assert ensures == ["violated"], ensures
    ran = pipeline.run(source, "main_go", [0], file=FILE)
    assert ran.trap is not None, ran.value
    assert str(ran.trap).startswith("Postcondition violation in"), str(ran.trap)


# =====================================================================
# The kept flow (W175).  No cell of the matrix above stores a KEPT fact
# (`SmtContext.assume_narrowed`): each narrowing its positions make is a
# row code generation does not check, or one whose value no reader reads
# at another type, so a reader's fact is returned or withheld.  A call's
# argument row is checked, and the callee's `requires` `match` reads its
# formal's type there: the fact is kept, true only under the call's
# binding.  One cell per shape; the caller's `ensures` needs the fact
# where the call is not made, and the run at the violating value stops on
# it.
# =====================================================================


def _kept_program(shape: str) -> str:
    sh = SHAPES[shape]
    S, B = sh.refined, sh.base
    arms = ", ".join(f"{p} -> true" for p, _ in sh.ref)
    consume = _fn("consume", _slot(S), "@Int", "1").replace(
        "requires(true)", f"requires(match {_slot(S)}.0 {{ {arms} }})")
    reads = _reader(sh, "bind", f"{_slot(B)}.0")
    assert reads is not None
    go = ("public fn go(@Int -> @Int)\n  requires(true)\n"
          "  ensures(@Int.result < 10)\n  effects(pure)\n{\n  "
          + "\n  ".join([f"let {_slot(B)} = mk(@Int.0);",
                         f"let @Int = if @Int.0 > 100 then {{ consume("
                         f"{_slot(B)}.0) }} else {{ 0 }};",
                         *reads[0], reads[1]]) + "\n}")
    return "\n\n".join([
        f"type Small = {{ @Int | {PREDICATES['solver']} }};",
        "public data Wrap<T> { W(T) }",
        _fn("mk", "@Int", _slot(B), sh.build), consume, go]) + "\n"


#: The shapes whose argument row at `consume` is checked: an `Option` or
#: `Wrap` payload of `mk`'s opaque result is refuted there (E505), so no
#: fact is kept.
KEPT_SHAPES = ("tuple", "nested")


@pytest.mark.parametrize("shape", KEPT_SHAPES)
def test_a_kept_fact_proves_nothing_where_its_call_is_not_made(
    shape: str, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The cell stores a kept fact, and `go`'s `ensures`, which needs it on
    the branch with no call, is not proved; the run stops on it."""
    kept: list[object] = []
    original = smt_mod.SmtContext.assume_narrowed

    def counting(self: Any, facts: Any, owners: Any) -> None:
        kept.extend(facts)
        original(self, facts, owners)

    monkeypatch.setattr(smt_mod.SmtContext, "assume_narrowed", counting)
    source = _kept_program(shape)
    verified = _verify(source)
    assert kept, "the cell stores no kept fact"
    ensures = [_status(o) for o in verified.obligations
               if o.fn_name == "go" and o.kind == "ensures"]
    assert ensures and "verified" not in ensures, ensures
    ran = pipeline.run(source, "go", [VIOLATING], file=FILE)
    assert ran.trap is not None, ran.value
    assert str(ran.trap).startswith("Postcondition violation in"), str(ran.trap)


#: A call's result with a checked narrowing of its own: `mk`'s result is
#: `consume`'s argument, narrowed at its first component by a row the call
#: checks, and `mk`'s return type states a refinement there too.  The
#: callee's fact about that component is kept, owned by the result.
_KEPT_OF_A_RESULT = textwrap.dedent("""\
    type Big = { @Int | @Int.0 > 100 };

    type Half = { @Int | @Int.0 > 50 };

    private fn mk(@Int -> @Tuple<Big, Int>)
      requires(@Int.0 > 100)
      ensures(true)
      effects(pure)
    {
      Tuple(@Int.0, 0)
    }

    private fn consume(@Tuple<Half, Int> -> @Int)
      requires(true)
      ensures(true)
      effects(pure)
    {
      0
    }

    public fn go(@Int -> @Int)
      requires(true)
      ensures(true)
      effects(pure)
    {
      if @Int.0 > 100 then {
        consume(mk(@Int.0))
      } else {
        0
      }
    }
    """)


def test_repro_a_fact_kept_of_a_call_result_is_held_under_its_branch(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """PR #1933 review (c4769929599): the refinement inside `mk`'s return
    type is a fact about a call made on one branch.  Returned or withheld,
    it is held under that branch and the bindings of the calls being
    modelled (`SmtContext._guard_fact`); kept, because the result's own
    narrowing is checked, it was stored as the gate published it, a premise
    of every later query on either branch.  No row moves by it (the fact is
    about a result no other branch names), so the cell reads the stored
    form: when the next query runs, each fact kept on the branch is an
    implication whose conclusion is the fact as published."""
    published: list[tuple[Any, int, Any]] = []
    read: list[tuple[Any, Any]] = []
    keep = smt_mod.SmtContext.assume_narrowed
    check = smt_mod.SmtContext.check_valid

    def keeping(self: Any, facts: Any, owners: Any) -> None:
        at = len(self._narrowed_facts)
        keep(self, facts, owners)
        if self._path_conditions:
            published.extend(
                (self, at + i, fact) for i, fact in enumerate(facts))

    def checking(self: Any, *args: Any, **kwargs: Any) -> Any:
        for ctx, i, fact in published:
            stored = (self._narrowed_facts[i][0]
                      if ctx is self and i < len(self._narrowed_facts)
                      else None)
            read.append((fact, stored))
        published.clear()
        return check(self, *args, **kwargs)

    monkeypatch.setattr(smt_mod.SmtContext, "assume_narrowed", keeping)
    monkeypatch.setattr(smt_mod.SmtContext, "check_valid", checking)
    verified = _verify(_KEPT_OF_A_RESULT)
    assert verified.ok
    assert read, "the cell keeps no fact on a branch"
    for fact, stored in read:
        assert stored is not None, f"no query read the kept fact {fact}"
        assert z3.is_implies(stored) and stored.arg(1).eq(fact), (
            f"kept without its branch: {stored}")


#: One call node, `f(1, @Option<Pos>.0)` in `g`'s `requires`, translated at
#: two call sites of `g`: the first clean (`None`), the second handed an
#: unchecked narrowing.  The two translations share the first argument's
#: term (the literal) and differ in the second.
CALL_ENV_TWO_SITES = POS + textwrap.dedent("""\
    type MkO = fn(Int -> Option<Int>) effects(pure);

    private fn f(@Int, @Option<Pos> -> @Pos)
      requires(true)
      ensures(true)
      effects(pure)
    {
      match @Option<Pos>.0 {
        Some(@Pos) -> @Pos.0,
        None -> 1
      }
    }

    private fn g(@Option<Pos> -> @Int)
      requires(f(1, @Option<Pos>.0) > 0)
      ensures(true)
      effects(pure)
    {
      1
    }

    public fn go(@MkO, @Int -> @Int)
      requires(true)
      ensures(true)
      effects(pure)
    {
      let @Option<Pos> = apply_fn(@MkO.0, @Int.0);
      let @Int = g(None);
      let @Int = g(@Option<Pos>.0);
      @Int.0
    }
    """)


def test_repro_call_env_matches_the_whole_argument_vector(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """`_call_env` returns the environment that met EVERY kept argument at
    the id the result's name holds at its position, not the first that met
    any one of them (#1933 review).  Matched by one argument, the unchecked
    call's result was read under the clean call's environment: its argument
    lineage came back empty (it was still noted unestablished, by
    `narrowed_nodes`, which is keyed by node).  Each call's returned
    environment must hold, at every argument, the term its key names, and
    the unchecked call's lineage must name its narrowed id."""
    _assert_call_env_matches(monkeypatch, CALL_ENV_TWO_SITES, kept=(0, 1))


# The same two sites with a `Unit` parameter between the two kept arguments:
# the result's key holds two ids for three arguments, so only `_call_env`'s
# dropping of the zero-size position (as `_translate_call_args` drops it)
# lines the key up with the arguments (#1933 review).
CALL_ENV_UNIT_BETWEEN = CALL_ENV_TWO_SITES.replace(
    "private fn f(@Int, @Option<Pos> -> @Pos)",
    "private fn f(@Int, @Unit, @Option<Pos> -> @Pos)").replace(
    "requires(f(1, @Option<Pos>.0) > 0)",
    "requires(f(1, (), @Option<Pos>.0) > 0)")


def test_repro_call_env_drops_a_zero_size_argument_between_kept_ones(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """With `f(1, (), @Option<Pos>.0)`, both call sites' environments hold
    the key's two ids at the first and third arguments, in order, and the
    unchecked call's result keeps its narrowed lineage (#1933 review)."""
    assert CALL_ENV_UNIT_BETWEEN.count("(), @Option<Pos>.0") == 1
    _assert_call_env_matches(monkeypatch, CALL_ENV_UNIT_BETWEEN, kept=(0, 2))


def _assert_call_env_matches(
    monkeypatch: pytest.MonkeyPatch, source: str, kept: tuple[int, ...],
) -> None:
    """Spy each `_call_f` environment `_call_env` returns in *source*: it
    must hold, at each argument position in *kept*, in order, the id the
    result's key names; and the second site's (unchecked) result must keep
    its narrowed lineage."""
    cv = verifier_mod.ContractVerifier
    orig_env = vars(cv)["_call_env"].__func__
    orig_lineage = cv._call_lineage
    seen: list[tuple[tuple[int, ...], list[int | None]]] = []
    lineages: list[tuple[str, tuple[bool, set[int]] | None]] = []

    def env_spy(*a: Any) -> Any:
        expr, term, frame = a[0], a[1], a[-1]
        env = orig_env(*a)
        if expr.name != "f":
            return env
        smt = a[-2]
        name = term.decl().name()
        key = next(k for k, s in smt._names[
            f"_call_f_{expr.span.line}_{expr.span.column}"].items()
            if s == name).args
        got: list[int | None] = []
        assert len(expr.args) == max(kept) + 1, expr.args
        for arg in (expr.args[i] for i in kept):
            met = (None if env is None else frame.met.get(
                (verifier_mod.obligation_table.ObligationTable._key(arg),
                 id(env))))
            got.append(None if met is None else met[1].get_id())
        seen.append((key, got))
        return env

    def lineage_spy(self: Any, expr: Any, term: Any, env: Any, smt: Any,
                    frame: Any) -> Any:
        result = orig_lineage(self, expr, term, env, smt, frame)
        if env is None and str(term).startswith("_call_f"):
            lineages.append((str(term), result))
        return result

    monkeypatch.setattr(cv, "_call_env", staticmethod(env_spy))
    monkeypatch.setattr(cv, "_call_lineage", lineage_spy)
    _verify(source)
    assert len({key for key, _ in seen}) >= 2, seen
    assert all(list(key) == got for key, got in seen), seen
    # The second call site's result is the second name minted at the node.
    names = list(dict.fromkeys(name for name, _ in lineages))
    assert len(names) >= 2, lineages
    unchecked = [r for name, r in lineages if name == names[1]]
    assert unchecked and all(r is not None and r[0] and r[1]
                             for r in unchecked), lineages


# =====================================================================
# The rationale a demotion carries (`_disclosed_demotion_rationale`)
# =====================================================================

_RATIONALE_OPENING = (
    "A declared-type fact is sound to assume once the obligation "
    "establishing it is discharged. ")

# A same-module producer the run could neither prove nor guard (#1406's
# shape): `f`'s `ensures` rests on `mk`'s disclosed payload, no narrowing.
DISCLOSED_IN_MODULE = textwrap.dedent("""\
    type PosInt = { @Int | @Int.0 > 0 };

    private fn mk(@Float64 -> @Option<PosInt>)
      requires(true)
      ensures(true)
      effects(pure)
    {
      let @Option<Int> = Some(float_to_int(@Float64.0)); @Option<Int>.0
    }

    public fn f(@Float64 -> @Int)
      requires(true)
      ensures(@Int.result > 0)
      effects(pure)
    {
      match mk(@Float64.0) {
        Some(@PosInt) -> @PosInt.0,
        None -> 41
      }
    }
    """)


def _e534_rationales(source: str) -> list[str]:
    verified = _verify(source)
    return [d.rationale for d in [*verified.errors, *verified.warnings]
            if d.error_code == "E534"]


def test_kills_1933_a_narrowing_demotion_names_the_narrowing() -> None:
    """A fact only a narrowing in this function publishes: the rationale
    names that narrowing's own obligation, sentence for sentence."""
    assert _e534_rationales(ISSUE) == [
        _RATIONALE_OPENING
        + "This one is read off a type a narrowing in this function gave "
        "the value, and only that narrowing's own obligation, discharged "
        "without it, establishes it — so a proof resting on it is a Tier-3 "
        "truth, not a Tier-1 proof."]


def test_kills_1933_a_disclosed_demotion_is_not_called_a_narrowing() -> None:
    """A same-module disclosed producer and no narrowing: the disclosed
    sentence, never the narrowing's."""
    assert _e534_rationales(DISCLOSED_IN_MODULE) == [
        _RATIONALE_OPENING
        + "This one was disclosed instead — the run reported it as neither "
        "proved nor guarded — so a proof resting on it is a Tier-3 truth, "
        "not a Tier-1 proof."]


# =====================================================================
# A generic function's concrete refined return (`_check_generic_refined_return`)
# =====================================================================

# Never instantiated, so the fast path alone decides the return: the payload
# the `match` reads was narrowed by the `let` (an `Option` payload's row, no
# check covers it), so the return's fact is withheld, never established.
GENERIC_RETURN_OVER_A_NARROWING = POS + textwrap.dedent("""\
    public forall<T> fn h(@T, @Option<Int> -> @Pos)
      requires(true)
      ensures(true)
      effects(pure)
    {
      let @Option<Pos> = @Option<Int>.0;
      match @Option<Pos>.0 { Some(@Int) -> @Int.0, None -> 1 }
    }
    """)


def test_kills_1933_a_generic_return_reads_no_narrowed_fact() -> None:
    """The fast path records the narrowings it translates
    (`_narrowing_hook`): without it the return is `verified` from the
    payload's `Pos` fact, which the unchecked `let` never established.
    The `let`'s own payload row, which no step of the fast path decides, is
    disclosed beside it (#1542), as the concrete twin's is."""
    verified = _verify(GENERIC_RETURN_OVER_A_NARROWING)
    assert sorted(_status(o) for o in verified.obligations
                  if o.kind == "refine_bind") == [
                      "tier3/E506", "tier3_unguarded/E506"]


# =====================================================================
# `check_valid`'s *own* at a binding's and a generic return's query
# =====================================================================

# `f`'s postcondition about its result is withheld where its argument holds
# an unestablished narrowing (the `Option` payload's row, unchecked), and
# conditioned on that argument's fact, which the earlier reader publishes
# (withheld too).  Offered both, a query proves `f(...) > 0`: that is the
# premise *own* drops, and the goal's only proof.
OWN_CALLEE = POS + textwrap.dedent("""\
    private fn mk(@Int -> @Option<Int>)
      requires(true)
      ensures(true)
      effects(pure)
    {
      Some(@Int.0)
    }

    private fn f(@Option<Pos> -> @Int)
      requires(true)
      ensures(@Int.result > 0)
      effects(pure)
    {
      match @Option<Pos>.0 { Some(@Pos) -> @Pos.0, None -> 1 }
    }

    """)
OWN_READER = ("let @Int = match @Option<Pos>.0 "
              "{ Some(@Int) -> @Int.0, None -> 1 };")


def _own_program(bind: str, tail: str) -> str:
    return OWN_CALLEE + textwrap.dedent(f"""\
        public fn go(@Int -> @Int)
          requires(@Int.0 > 0)
          ensures(true)
          effects(pure)
        {{
          let @Option<Pos> = mk(@Int.0);
          {OWN_READER}
          {bind}
          {tail}
        }}
        """)


def test_kills_1933_a_nat_let_over_a_noted_call_reads_not_its_own_fact(
) -> None:
    """`let @Nat = f(...)`: the query drops the withheld postcondition of
    the value it binds, so the bind is refuted (E503), never `disclosed`
    (Tier 3) from it, and never `verified`."""
    source = _own_program("let @Nat = f(@Option<Pos>.0);",
                          "nat_to_int(@Nat.0)")
    verified = _verify(source)
    line = _line(source, "let @Nat = f(@Option<Pos>.0);")
    assert _at_line(verified, line, "nat_bind") == ["violated/E503"]


def test_kills_1933_a_refined_let_over_a_noted_call_reads_not_its_own_fact(
) -> None:
    """`let @Pos = f(...)`: as the `@Nat` bind, at a refinement: E505."""
    source = _own_program("let @Pos = f(@Option<Pos>.0);", "@Pos.0")
    verified = _verify(source)
    line = _line(source, "let @Pos = f(@Option<Pos>.0);")
    assert _at_line(verified, line) == ["violated/E505"]


GENERIC_RETURN_OVER_A_NOTED_CALL = OWN_CALLEE + textwrap.dedent(f"""\
    public forall<T> fn h(@T, @Option<Int> -> @Pos)
      requires(true)
      ensures(true)
      effects(pure)
    {{
      let @Option<Pos> = @Option<Int>.0;
      {OWN_READER}
      f(@Option<Pos>.0)
    }}
    """)


def test_kills_1933_a_generic_return_over_a_noted_call_reads_not_its_own_fact(
) -> None:
    """The generic fast path's return query, as the binds': E505.  The
    `let`'s payload row is another row on that line, undecided and
    disclosed (#1542)."""
    source = GENERIC_RETURN_OVER_A_NOTED_CALL
    verified = _verify(source)
    line = _line(source, "let @Option<Pos> = @Option<Int>.0;")
    assert _at_line(verified, line) == [
        "tier3_unguarded/E506", "violated/E505"]


# A `match` on a binder of a `let`-bound construction reads a value built
# here (`_is_built_here`): its scrutinee is an accessor over that
# construction, so the inner arm's field fact is the field's own narrowing
# goal and is never assumed.  `k(0)` binds `-1` to the inner `@Nat`.
CHAIN = textwrap.dedent("""\
    private data Chain {
      End,
      Link(Nat, Chain)
    }

    """)
CHAIN_POS = textwrap.dedent("""\
    private data Chain {
      End,
      Link({ @Int | @Int.0 > 0 }, Chain)
    }

    """)


def _chain_program(data: str, let: str, body: str) -> str:
    return data + textwrap.dedent("""\
        public fn k(@Int -> @Int)
          requires(true)
          ensures(true)
          effects(pure)
        {
          LET
          BODY
        }
        """).replace("LET", let).replace("BODY", body)


TWO_LEVELS = "let @Chain = Link(5, Link(@Int.0 - 1, End));"


def _chain_rows(source: str, let: str, kind: str = "nat_bind") -> list[str]:
    return _at_line(_verify(source), _line(source, let), kind)


def test_repro_a_nested_match_on_a_built_value_reads_not_its_own_fact(
) -> None:
    """Two levels: the inner arm's `@Nat` fact about the second field was
    the narrowing `@Int.0 - 1`'s own goal.  Refuted (E503), not
    `verified`."""
    source = _chain_program(CHAIN, TWO_LEVELS, (
        "match @Chain.0 { End -> 0, Link(@Nat, @Chain) -> match @Chain.0"
        " { End -> 0, Link(@Nat, @Chain) -> @Nat.0 } }"))
    assert _chain_rows(source, TWO_LEVELS) == ["violated/E503"]


def test_repro_a_three_level_match_on_a_built_value() -> None:
    """Three levels: the accessor is followed through each construction."""
    let = "let @Chain = Link(5, Link(6, Link(@Int.0 - 1, End)));"
    source = _chain_program(CHAIN, let, (
        "match @Chain.0 { End -> 0, Link(@Nat, @Chain) -> match @Chain.0"
        " { End -> 0, Link(@Nat, @Chain) -> match @Chain.0"
        " { End -> 0, Link(@Nat, @Chain) -> @Nat.0 } } }"))
    assert _chain_rows(source, let) == ["violated/E503"]


def test_repro_a_nested_match_through_a_let_on_a_built_value() -> None:
    """The inner scrutinee reached through a `let` of the outer binder is
    the same accessor term."""
    source = _chain_program(CHAIN, TWO_LEVELS, textwrap.indent(
        textwrap.dedent("""\
            match @Chain.0 {
              End -> 0,
              Link(@Nat, @Chain) -> {
                let @Chain = @Chain.0;
                match @Chain.0 { End -> 0, Link(@Nat, @Chain) -> @Nat.0 }
              }
            }"""), "  ").lstrip())
    assert _chain_rows(source, TWO_LEVELS) == ["violated/E503"]


def test_repro_a_nested_match_on_a_built_refined_field() -> None:
    """The refined-field twin: the inner arm's `@Int.0 > 0` fact was the
    second field's own refinement goal.  Refuted (E505); the literal
    field stays `verified`."""
    source = _chain_program(CHAIN_POS, TWO_LEVELS, (
        "match @Chain.0 { End -> 0, Link(@Int, @Chain) -> match @Chain.0"
        " { End -> 0, Link(@Int, @Chain) -> @Int.0 } }"))
    assert _chain_rows(source, TWO_LEVELS, "refine_bind") == [
        "verified", "violated/E505"]


def test_repro_a_nested_match_on_a_built_value_reading_no_field() -> None:
    """The inner arm binds the field and does not read it: the fact was
    asserted all the same, so the narrowing still proved itself."""
    source = _chain_program(CHAIN, TWO_LEVELS, (
        "match @Chain.0 { End -> 0, Link(@Nat, @Chain) -> match @Chain.0"
        " { End -> 0, Link(@Nat, @Chain) -> 1 } }"))
    assert _chain_rows(source, TWO_LEVELS) == ["violated/E503"]


CHAIN_OVER_A_PARAMETER = CHAIN + textwrap.dedent("""\
    private fn id(@Nat -> @Int)
      requires(true)
      ensures(@Int.result == @Nat.0)
      effects(pure)
    {
      @Nat.0
    }

    public fn k(@Chain -> @Int)
      requires(true)
      ensures(@Int.result >= 0)
      effects(pure)
    {
      let @Chain = Link(5, @Chain.0);
      match @Chain.0 { End -> 0, Link(@Nat, @Chain) -> match @Chain.0 { End -> 0, Link(@Nat, @Chain) -> id(@Nat.0) } }
    }
    """)


def test_a_parameter_wrapped_here_and_read_back_keeps_its_facts() -> None:
    """The cost the rule must not pay: `Link_1(Link(5, @Chain.0))` is the
    parameter, which no narrowing here built, so the inner arm's `@Nat`
    fact stands and the `ensures` that needs it stays `verified`.  The
    term is simplified before the accessor is followed; followed raw, the
    construction under it withheld the fact (E500)."""
    verified = _verify(CHAIN_OVER_A_PARAMETER)
    line = _line(CHAIN_OVER_A_PARAMETER, "ensures(@Int.result >= 0)")
    assert _at_line(verified, line, "ensures") == ["verified"]


BRANCH_BUILT = textwrap.dedent("""\
    private data Chain {
      End,
      Link(Nat, Chain)
    }

    public fn k(@Chain, @Int -> @Int)
      requires(true)
      ensures(true)
      effects(pure)
    {
      let @Chain = if @Int.0 < 10 then { Link(5, Link(@Int.0 - 1, End)) } else { Link(6, Link(@Int.0 - 2, End)) };
      match @Chain.0 { End -> 0, Link(@Nat, @Chain) -> match INNER { End -> 0, Link(@Nat, @Chain) -> @Nat.0 } }
    }
    """)
BRANCH_LET = ("let @Chain = if @Int.0 < 10 then { Link(5, Link(@Int.0 - 1, End)) }"
              " else { Link(6, Link(@Int.0 - 2, End)) };")


def _branch_rows(inner: str) -> list[str]:
    """The `let`'s `@Nat` rows, by column: the narrowing `@Int.0 - 1`,
    under `@Int.0 < 10`, then `@Int.0 - 2`, under `@Int.0 >= 10`, which
    holds."""
    source = BRANCH_BUILT.replace("INNER", inner)
    verified = _verify(source)
    rows = sorted((o.column, _status(o)) for o in verified.obligations
                  if o.kind == "nat_bind"
                  and o.line == _line(source, BRANCH_LET))
    return [s for _, s in rows]


def test_repro_a_nested_match_on_an_accessor_of_a_branch() -> None:
    """The construction is a branch's, so simplification leaves the inner
    scrutinee an accessor of an `ite`: it is followed to the
    construction, and the first narrowing is refuted (E503)."""
    assert _branch_rows("@Chain.0") == ["violated/E503", "verified"]


def test_repro_a_nested_match_on_a_branch_over_an_accessor() -> None:
    """A branch between the inner binder and a parameter: an `ite` one of
    whose arms is that accessor, followed on either arm."""
    assert _branch_rows(
        "(if @Int.0 < 10 then { @Chain.0 } else { @Chain.2 })") == [
        "violated/E503", "verified"]


def test_repro_a_nested_match_on_a_branch_whose_then_arm_is_the_accessor(
) -> None:
    """The twin with the accessor on the branch's `then` arm, as the solver
    keeps it (its condition, `@Int.0 >= 10`, is in the form simplification
    leaves): both arms are followed, not the `else` alone."""
    source = BRANCH_BUILT.replace(
        "Link(@Int.0 - 1, End)) } else { Link(6, Link(@Int.0 - 2, End))",
        "Link(@Int.0 - 20, End)) } else { Link(6, Link(5, End))").replace(
        "if @Int.0 < 10", "if @Int.0 >= 10").replace(
        "INNER", "(if @Int.0 >= 10 then { @Chain.0 } else { @Chain.2 })")
    let = _line(source, source.splitlines()[10])
    verified = _verify(source)
    assert sorted(_status(o) for o in verified.obligations
                  if o.kind == "nat_bind" and o.line == let) == [
        "violated/E503"]


def test_kills_1933_a_term_with_no_declaration_is_not_built_here() -> None:
    """A bound variable (a quantifier's) has no declaration to read: it is
    not a construction performed here."""
    assert verifier_mod._is_built_here(z3.Var(0, z3.IntSort())) is False


# The term sites' `own=` and the binder note are controls no program
# reaches yet: a binder's head row gets no record, so its term is never
# noted (#1542).  Each cell builds the situation by hand on a real
# `SmtContext` and calls the real function.
UNIT = textwrap.dedent("""\
    type Pos = { @Int | @Int.0 > 0 };

    public fn k(@Option<Int> -> @Int)
      requires(true)
      ensures(true)
      effects(pure)
    {
      let @Option<Pos> = @Option<Int>.0;
      0
    }
    """)


def _unit() -> tuple[verifier_mod.ContractVerifier, Any]:
    typed = pipeline.check(UNIT).typed
    v = verifier_mod.ContractVerifier(typed, source=UNIT)
    v.register_program(typed.program)
    decl = next(t.decl for t in typed.program.declarations
                if isinstance(t.decl, ast.FnDecl))
    return v, decl


def _owned(fact: Callable[[Any], Any], kept: bool) -> tuple[Any, Any]:
    """A context in which a term is noted narrowed by a narrowing (checked
    when *kept*) and holds the fact read off that type, kept or withheld,
    owned by the term."""
    smt = smt_mod.SmtContext()
    t = z3.Int("narrowed")
    smt.note_narrowed(t, established=kept)
    if kept:
        smt.assume_narrowed([fact(t)], {t.get_id()})
    else:
        smt.withhold_narrowed([fact(t)], {t.get_id()})
    return smt, t


def _projected_nat(kept: bool) -> list[str]:
    v, decl = _unit()
    smt, t = _owned(lambda x: x >= 0, kept)
    v._check_nat_binding_obligation_term(
        decl, t, smt, [], site="unit", node=decl.body)
    return [_status(o) for o in v.obligations]


def _projected_refinement(kept: bool) -> list[str]:
    v, decl = _unit()
    smt, t = _owned(lambda x: x > 0, kept)
    pos = v.env.type_aliases["Pos"].resolved_type
    v._check_refined_binding_obligation_term(
        decl, t, pos, smt, [], site="unit", node=decl.body)
    return [_status(o) for o in v.obligations]


def test_kills_1933_a_projected_nat_reads_not_its_own_fact() -> None:
    """`_check_nat_binding_obligation_term` asks its query with `own=` the
    projected term: the fact the term's own narrowing published is not a
    premise, so the bind is refuted (E503), never `verified` from a kept
    fact nor Tier 3 from a withheld one."""
    assert _projected_nat(kept=True) == ["violated/E503"]
    assert _projected_nat(kept=False) == ["violated/E503"]


def test_kills_1933_a_projected_refinement_reads_not_its_own_fact() -> None:
    """`_check_refined_binding_obligation_term`, as the `@Nat` site: E505."""
    assert _projected_refinement(kept=True) == ["violated/E505"]
    assert _projected_refinement(kept=False) == ["violated/E505"]


def _binder_note(steps: tuple[tuple[str, int], ...], frames: int = 1,
                 checked: bool = False) -> tuple[Any, Any, list[Any]]:
    """Call `_note_narrowed_binder` on a stand-in for `@Option<Int>.0`,
    the value the unchecked `let @Option<Pos>` narrowing row takes (taken
    as checked when *checked*), with *frames* frames of `k` open; the
    stand-in owns a withheld fact.  Every frame but the innermost holds the
    row as the other kind (checked where the innermost's is unchecked, and
    the reverse), so a note read off an outer frame differs from one read
    off the innermost."""
    v, decl = _unit()
    unchecked = v._table.rows_of_function(decl)
    as_checked = [dataclasses.replace(
        r, guard=dataclasses.replace(r.guard, check=True))
        for r in unchecked]
    rows, outer = (as_checked, unchecked) if checked else (
        unchecked, as_checked)
    value = next(
        n for n in fold.walk(decl.body)
        if isinstance(n, ast.SlotRef) and n.type_name == "Option")
    smt = smt_mod.SmtContext()
    stand_in = z3.Int("stand_in")
    fact = stand_in > 0
    smt.withhold_narrowed([fact], {stand_in.get_id()})
    v._fn_frames.extend(
        verifier_mod._FnFrame(decl, outer) for _ in range(frames - 1))
    if frames:
        v._fn_frames.append(verifier_mod._FnFrame(decl, rows))
    v._note_narrowed_binder(value, steps, stand_in, smt)
    return smt, stand_in, [fact]


def test_kills_1933_a_binder_under_a_narrowing_is_noted_its_owner() -> None:
    """A binder the walk cannot read, under the unchecked row's value: the
    stand-in is noted narrowed and unestablished, so the fact it owns is
    dropped from its own query (refuted, not `disclosed`) and read by any
    other (`disclosed`, Tier 3)."""
    smt, stand_in, (fact,) = _binder_note(())
    assert stand_in.get_id() in smt._narrowed_ids
    assert stand_in.get_id() in smt.unestablished_narrowed_ids()
    assert smt.check_valid(fact, [], own=stand_in).status == "violated"
    assert smt.check_valid(fact, []).status == "disclosed"


def test_kills_1933_a_binder_under_a_checked_narrowing_is_established(
) -> None:
    """Under a checked row the stand-in is noted narrowed and established:
    its own query still drops the fact it owns."""
    smt, stand_in, (fact,) = _binder_note((), checked=True)
    assert stand_in.get_id() in smt._narrowed_ids
    assert stand_in.get_id() not in smt.unestablished_narrowed_ids()
    assert smt.check_valid(fact, [], own=stand_in).status == "violated"


def test_kills_1933_a_binder_under_an_open_inner_frame_is_noted() -> None:
    """The innermost open frame is the one read: with two open, the note
    is made as with one, from the innermost's row, not the outer's (which
    holds the row as the other kind)."""
    smt, stand_in, _ = _binder_note((), frames=2)
    assert stand_in.get_id() in smt.unestablished_narrowed_ids()
    smt, stand_in, _ = _binder_note((), frames=2, checked=True)
    assert stand_in.get_id() in smt._narrowed_ids
    assert stand_in.get_id() not in smt.unestablished_narrowed_ids()


def test_kills_1933_a_binder_beside_the_narrowed_component_is_not_noted(
) -> None:
    """Steps that no row's steps begin with: nothing is noted, so the
    stand-in's own query reads its fact as any query does."""
    smt, stand_in, (fact,) = _binder_note((("Some", 0),))
    assert stand_in.get_id() not in smt._narrowed_ids
    assert smt.check_valid(fact, [], own=stand_in).status == "disclosed"


def test_kills_1933_a_binder_outside_a_function_is_not_noted() -> None:
    """No frame open: nothing is noted."""
    smt, stand_in, _ = _binder_note((), frames=0)
    assert stand_in.get_id() not in smt._narrowed_ids


def test_repro_a_withheld_callee_postcondition_names_the_narrowing() -> None:
    """`ok`'s `ensures` about its result is withheld by the call's
    translation (`SmtContext._assume_callee_facts`), not by the verifier,
    because the result is made from the unchecked `apply_fn` narrowing,
    and nothing else in `go` withholds a fact.  The E534 rationale names
    that narrowing, not a disclosed producer; the rows are as they were."""
    source = _callee_program("ok(@Option<Pos>.0)")
    verified = _verify(source)
    ensures = [_status(o) for o in verified.obligations
               if o.fn_name == "go" and o.kind == "ensures"]
    assert ensures == ["tier3/E534"], ensures
    unchecked = _line(source, "let @Option<Pos> = apply_fn(@MkO.0, @Int.0);")
    assert _at_line(verified, unchecked) == ["tier3_unguarded/E506"]
    assert _e534_rationales(source) == [
        _RATIONALE_OPENING
        + "This one is read off a type a narrowing in this function gave "
        "the value, and only that narrowing's own obligation, discharged "
        "without it, establishes it — so a proof resting on it is a Tier-3 "
        "truth, not a Tier-1 proof."]


VALUE_UNIT = textwrap.dedent("""\
    public fn n(@Int -> @Int)
      requires(true)
      ensures(true)
      effects(pure)
    {
      @Int.0
    }
    """)


def _bound_nat(kept: bool) -> list[str]:
    """`_check_nat_binding_obligation` on `@Int.0`, the slot bound to a term
    a narrowing gave its type (checked when *kept*); the term owns the fact
    read off that type, kept or withheld."""
    typed = pipeline.check(VALUE_UNIT).typed
    v = verifier_mod.ContractVerifier(typed, source=VALUE_UNIT)
    v.register_program(typed.program)
    decl = next(t.decl for t in typed.program.declarations
                if isinstance(t.decl, ast.FnDecl))
    value = next(n for n in fold.walk(decl.body)
                 if isinstance(n, ast.SlotRef))
    smt, t = _owned(lambda x: x >= 0, kept)
    v._check_nat_binding_obligation(
        decl, value, smt, smt_mod.SlotEnv().push("Int", t), [], site="unit")
    return [_status(o) for o in v.obligations]


def test_kills_1933_a_bound_nat_reads_not_its_own_fact() -> None:
    """`_check_nat_binding_obligation` asks its query with `own=` the bound
    value, as the term site does: the fact that value's own narrowing
    published is not a premise, so the bind is refuted (E503), never
    `verified` from a kept fact nor Tier 3 from a withheld one."""
    assert _bound_nat(kept=True) == ["violated/E503"]
    assert _bound_nat(kept=False) == ["violated/E503"]


_NARROWED_AGAIN = SMALL + textwrap.dedent("""\
    private fn mk(@Int -> @Tuple<Int, Int>)
      requires(true)
      ensures(true)
      effects(pure)
    {
      Tuple(@Int.0, 0)
    }

    private fn pair_of(@Tuple<Int, Int> -> @Tuple<Tuple<Int, Int>, Int>)
      requires(true)
      ensures(true)
      effects(pure)
    {
      Tuple(@Tuple<Int, Int>.0, 0)
    }

    public fn go(@Int -> @Int)
      requires(true)
      ensures(true)
      effects(pure)
    {
      let Tuple<@Tuple<Small, Int>, @Int> = pair_of(mk(@Int.0));
      let Tuple<@Int, @Int> = @Tuple<Small, Int>.0;
      let @Small = @Int.1;
      @Small.0
    }
    """)


def test_kills_1542_a_seed_over_a_destructure_narrowed_component_is_withheld(
) -> None:
    """A destructure narrows a component (a `Tuple<Int, Int>` taken at
    `@Tuple<Small, Int>`), a second destructure reads it, and what it read
    is narrowed again.  The first destructure's row (#1542) is one
    `_narrowed_at` indexes, so the component's stand-in is noted narrowed
    and unestablished and the second destructure's seed (the source
    component type's fact, #746) is withheld by the shared gate: the second
    narrowing is left to its check, never proved from the first.  With the
    seed appended past the gate that record is `verified`; before the row
    existed nothing was noted, and it was `verified` with the program
    accepted."""
    verified = _verify(_NARROWED_AGAIN)
    first = _line(
        _NARROWED_AGAIN,
        "let Tuple<@Tuple<Small, Int>, @Int> = pair_of(mk(@Int.0));")
    again = _line(_NARROWED_AGAIN, "let @Small = @Int.1;")
    assert _at_line(verified, first) == ["violated/E505"]
    assert _at_line(verified, again) == ["tier3/E506"]
    assert [(d.error_code, d.location.line)
            for d in verified.diagnostics if d.severity == "error"] == [
                ("E505", first)]
    assert _run(_NARROWED_AGAIN, [VIOLATING]).trap is not None
    assert _run(_NARROWED_AGAIN, [3]).value == 3
