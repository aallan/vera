"""The class instrument for #509's known values: what the verifier states of a
pure built-in's call on known arguments is what the program computes.

`SmtContext._known_call` gives such a call the stand-in any call has, and
records what the compiled built-in returns for its arguments
(`vera.evaluate`, spec §6.4.2), which `known_facts` states of it.  The class is every way that fact could reach
a verdict it does not decide.  The enumeration:

- which call asks (:data:`CALLS`): a precondition alone, an `assert`, a call
  inside another, a refinement's predicate, an `ensures`;
- which argument, known or not (:data:`INDICES`): a constant, a parameter,
  arithmetic on one, a user function's result, the text's own length;
- how the text arrives (:data:`ARRIVALS`): written there, by a `let`, as a
  helper's argument, from another built-in;
- what surrounds the call (:data:`SURROUNDINGS`): nothing, a `match` arm that
  runs and one that never does, an `if` or a `requires` the solver has no
  term for, plain arithmetic, a callee's `ensures`, a handler, a closure;
- the text (:data:`TEXTS`): one to four bytes a character, empty, a NUL, and
  a character past what the solver's strings hold;
- the setting: no `VERA_*` flag, and a collection at every allocation;
- long arguments (:data:`LONG`), whose allocation collects by itself.

The oracle is a run.  Each cell is compiled as written and again with the
call replaced by `assert(false)`, so the test knows which inputs reach the
call.  A cell is also verified with the fact switched off, which is the
verdict without #509.  Five properties hold of each:

1. a proved cell is broken by no run;
2. a cell undecided without the fact is refused only where every run that
   reaches the call stops, or where no run reaches it and the call alone
   stops on every input;
3. a refusal and a proof made without the fact are both kept, but that a
   proof made in code no run reaches may become the refusal of 2;
4. a call whose arguments are all known is decided;
5. `vera test` reports no failure of a function whose claim holds.

A second matrix holds the evaluator's value of every qualifying built-in to
what a program with the arguments written in it prints.
"""
from __future__ import annotations

import re
from collections.abc import Iterator
from contextlib import contextmanager
from typing import Any

import pytest

from tests import pipeline
from tests.codegen_helpers import under_handler
from vera import evaluate
from vera.codegen import CompileResult
from vera.environment import TypeEnv
from vera.smt import SmtContext

pytestmark = pytest.mark.matrix(decides=["vera/smt.py", "vera/evaluate.py"])

# =====================================================================
# The cells
# =====================================================================

HELPERS = '''\
type Short = { @String | string_length(@String.0) <= 2 };
private fn ok(@Nat -> @Bool) requires(true) ensures(true) effects(pure) { @Nat.0 == 2 }
private fn two(@Nat -> @Nat) requires(true) ensures(true) effects(pure) { 2 }
private fn chk(@Nat -> @Bool) requires(true) ensures(nat_to_string(@Nat.0) == "2") effects(pure) { assert(@Nat.0 == 2); true }
private fn less(@Nat -> @Nat) requires(true) ensures(true) effects(pure) { if @Nat.0 == 0 then { 0 } else { @Nat.0 - 1 } }
'''

#: Each call by its result type, the call on a text and an index, a value of
#: the type, and the `ensures` of the function it is the result of.
CALLS: dict[str, tuple[str, str, str, str]] = {
    "slice": ("String", "string_slice({s}, 0, {i})", '""', "true"),
    "code": ("Int", "string_char_code({s}, {i})", "0", "true"),
    "assert": ("Bool", "{{ assert(string_is_char_boundary({s}, {i})); true }}",
               "true", "true"),
    "nested": ("Int", "{{ assert(string_length(string_slice({s}, 0, {i})) <= 2);"
               " 1 }}", "0", "true"),
    "refined": ("Bool", "{{ let @Short = string_slice({s}, 0, {i}); true }}",
                "true", "true"),
    "ensures": ("Nat", "string_length(string_slice({s}, 0, {i}))", "0",
                "@Nat.result <= 2"),
}

#: Each index, and whether its value is known where the text's is.
INDICES: dict[str, tuple[str, bool]] = {
    "0": ("0", True), "1": ("1", True), "2": ("2", True),
    "length": ("string_length({s})", True),
    "sum": ("string_length({s}) - string_length({s}) + 1", True),
    "n": ("@Nat.0", False), "n+4": ("@Nat.0 + 4", False),
    "n%2": ("@Nat.0 % 2", False), "user": ("two(@Nat.0)", False),
    "less": ("less(string_length({s}))", False),
}

#: Each arrival by a prelude of the body, how the call names the text, and
#: whether its value is known there.
ARRIVALS: dict[str, tuple[str, str, bool]] = {
    "direct": ("", '"{t}"', True),
    "let": ('let @String = "{t}"; ', "@String.0", True),
    "built_in": ("", 'string_concat("{t}", "")', True),
    "helper": ("", "@String.0", False),
}

#: Each surrounding by the function's `requires` and its body around the
#: call, and whether the call is judged as it would be alone.
SURROUNDINGS: dict[str, tuple[str, str]] = {
    "none": ("true", "{e}"),
    "arm": ("true", 'match nat_to_string(@Nat.0) {{ "2" -> {e}, _ -> {d} }}'),
    "dead_arm": ("true", 'match nat_to_string(@Nat.0) '
                 '{{ "hello" -> {e}, _ -> {d} }}'),
    "known_dead": ("true", 'if string_upper("a") == "B" '
                   'then {{ {e} }} else {{ {d} }}'),
    "opaque_if": ("true", 'if nat_to_string(@Nat.0) == "2" '
                  'then {{ {e} }} else {{ {d} }}'),
    "requires_user": ("ok(@Nat.0)", "{e}"),
    "requires_built_in": ('nat_to_string(@Nat.0) == "2"', "{e}"),
    "requires_plain": ("@Nat.0 == 2", "{e}"),
    "callee": ("true", "let @Bool = if @Nat.0 == 2 then {{ chk(@Nat.0) }} "
               "else {{ false }}; if @Bool.0 then {{ {e} }} else {{ {d} }}"),
    "handler": ("true", "handle[State<Nat>](@Nat = 0) {{ get(@Unit) -> "
                "{{ resume(@Nat.0) }}, put(@Nat) -> {{ resume(()) }} "
                "with @Nat = @Nat.0 }} in {{ {e} }}"),
    "closure": ("true", "apply_fn(fn(@Unit -> @{ty}) effects(pure) "
                "{{ {e} }}, ())"),
}

#: The texts, as a literal writes each: ASCII, characters of two, three and
#: four bytes, one past U+2FFFF, a NUL, and the empty text.
TEXTS = ["abcd", "é x", "€x", "\U0001F600x", "\U00030000x", "a\\0b", ""]
WIDE = "\U00030000x"

INPUTS = range(6)

Cell = tuple[str, str, str, str, str]  # call, index, arrival, surrounding, text


def _function(k: int, cell: Cell, *, reach: bool = False) -> str:
    """The cell as one line of the program, `f<k>` over a `@Nat`; with
    *reach*, a failing assertion stands where the call does."""
    call, index, arrival, surrounding, text = cell
    ty, form, default, ensures = CALLS[call]
    prelude, named, _ = ARRIVALS[arrival]
    name = named.format(t=text)
    e = (f"{{ assert(false); {default} }}" if reach
         else form.format(s=name, i=INDICES[index][0].format(s=name)))
    helper = ""
    if arrival == "helper":
        helper = (f"private fn h{k}(@String, @Nat -> @{ty}) requires(true) "
                  f"ensures(true) effects(pure) {{ {e} }} ")
        e = f'h{k}("{text}", @Nat.0)'
    requires, around = SURROUNDINGS[surrounding]
    body = prelude.format(t=text) + around.format(e=e, d=default, ty=ty)
    return (f"{helper}public fn f{k}(@Nat -> @{ty}) requires({requires}) "
            f"ensures({ensures}) effects(pure) {{ {body} }}\n")


def _program(cells: list[Cell], *, reach: bool = False) -> str:
    return HELPERS + "".join(
        _function(k, c, reach=reach) for k, c in enumerate(cells))


@contextmanager
def _without_the_fact() -> Iterator[None]:
    """Verify as though no built-in's call had a known value."""
    with pytest.MonkeyPatch.context() as patch:
        patch.setattr(SmtContext, "_known_call", lambda *a, **k: None)
        yield


def _verdicts(source: str, count: int) -> list[str]:
    """Each cell's verdict: `violated` where a row of its line is, `tier3`
    where one is undecided, `verified` where each is proved.  The row of the
    function's own `requires` is its callers' to keep, and is not one."""
    first = HELPERS.count("\n") + 1
    lines: dict[int, list[str]] = {first + k: [] for k in range(count)}
    envelope = pipeline.verify(source).envelope()
    assert "obligations" in envelope, envelope["diagnostics"][:2]
    for o in envelope["obligations"]:
        if (o["location"]["line"] in lines and o["description"] != "true"
                and o["kind"] != "requires"):
            lines[o["location"]["line"]].append(o["status"])
    return ["violated" if "violated" in rows else
            "verified" if all(r == "verified" for r in rows) else "tier3"
            for rows in lines.values()]


def _stops(module: CompileResult, fn: str, argument: int) -> str | None:
    """How `fn(argument)` stops, or None where it returns."""
    trap = pipeline.run(module, fn, [argument]).trap
    return None if trap is None else str(trap)


def _runs(cells: list[Cell]) -> list[list[bool]]:
    """For each cell, whether each input that reaches the call returns."""
    real = pipeline.compile(_program(cells)).result
    marked = pipeline.compile(_program(cells, reach=True)).result
    results: list[list[bool]] = []
    for k in range(len(cells)):
        outcomes = []
        for n in INPUTS:
            stop = _stops(marked, f"f{k}", n)
            refused = (stop is not None and "recondition" in stop
                       and re.search(rf"\bf{k}\b", stop) is not None)
            if stop is not None and not refused:
                outcomes.append(_stops(real, f"f{k}", n) is None)
        results.append(outcomes)
    return results


def _known(cell: Cell) -> bool:
    """Whether every row of the cell reads known calls alone.  :data:`WIDE`
    is known where it is written in the call, since the solver's strings
    hold no term for it; the `ensures` row reads the function's result,
    which its surroundings choose."""
    call, index, arrival, surrounding, text = cell
    return (INDICES[index][1] and ARRIVALS[arrival][2]
            and surrounding not in ("handler", "closure")
            and (call != "ensures" or surrounding == "none")
            and (text != WIDE or (arrival == "direct"
                                  and call in ("slice", "code", "assert"))))


def _stops_alone(cell: Cell) -> bool:
    """Whether the cell's call stops on every input where nothing surrounds
    it."""
    module = pipeline.compile(_program([(*cell[:3], "none", cell[4])])).result
    return all(_stops(module, "f0", n) for n in INPUTS)


def _must_refuse(cell: Cell) -> bool:
    """Whether a cell no run reaches holds a goal the rule refuses all the
    same (spec §6.4.2; `tests/test_known_values_unreached_509.py` holds the
    rule itself): in a branch a known call shows is never entered, a
    built-in's call that is wrong, and in one the verifier cannot show that
    of, any goal that is.  A claim about the function's result is no claim
    about the call."""
    call = cell[0]
    if call == "ensures":
        return False
    if cell[3] == "known_dead":
        if call == "assert":
            return False
        if call in ("nested", "refined"):
            return _stops_alone(("slice", *cell[1:]))
    return _stops_alone(cell)


def _broken(cells: list[Cell]) -> list[str]:
    """Each property a cell of *cells* breaks, by name, and the last a
    wrong call in code that never runs must not be proved."""
    source = _program(cells)
    with_fact = _verdicts(source, len(cells))
    with _without_the_fact():
        without = _verdicts(source, len(cells))
    broken: list[str] = []
    for cell, new, old, runs in zip(
            cells, with_fact, without, _runs(cells), strict=True):
        dead = cell[3] in ("dead_arm", "known_dead")
        assert dead == (not runs), (cell, runs)
        fails = _stops_alone(cell) if dead else not any(runs)
        said = f"{cell}: {old} -> {new}, runs {runs}"
        if new == "verified" and not all(runs):
            broken.append(f"proved, and a run stops: {said}")
        if new == "violated" != old and not fails:
            broken.append(f"refused, and a run returns: {said}")
        if old == "violated" != new:
            broken.append(f"a refusal was lost: {said}")
        if old == "verified" != new and not (dead and new == "violated"):
            broken.append(f"a proof was lost: {said}")
        if _known(cell) and new == "tier3":
            broken.append(f"known, and undecided: {said}")
        if dead and new == "verified" and _must_refuse(cell):
            broken.append(f"wrong for every value, and proved: {said}")
    return broken


@pytest.mark.parametrize("setting", ["plain", "eager_gc"])
@pytest.mark.parametrize("arrival", ARRIVALS)
@pytest.mark.parametrize("call", CALLS)
def test_a_known_call_s_verdict_is_a_run_s(
    call: str, arrival: str, setting: str, monkeypatch: pytest.MonkeyPatch,
) -> None:
    if setting == "eager_gc":
        monkeypatch.setenv("VERA_EAGER_GC", "1")
    assert not _broken([(call, index, arrival, "none", text)
                        for index in INDICES for text in TEXTS])


@pytest.mark.parametrize("arrival", ["direct", "let"])
@pytest.mark.parametrize(
    "surrounding", [s for s in SURROUNDINGS if s != "none"])
@pytest.mark.parametrize("call", CALLS)
def test_a_known_call_s_surroundings_keep_its_verdict(
    call: str, surrounding: str, arrival: str,
) -> None:
    assert not _broken([(call, index, arrival, surrounding, text)
                        for index in INDICES for text in ("abcd", "é x", "")])


# =====================================================================
# Long arguments
# =====================================================================

A, B = "a", "b"

#: Claims over two texts of the given sizes, by the built-in each reads: a
#: true one, and one that is false.  A result is compared whole.  Whether a
#: string the solver has no value of starts or ends with a text of 32,000
#: characters takes it ten gibibytes, with a known value in sight or not.
LONG: dict[str, tuple[str, str]] = {
    "concat": ("string_concat({a}, {b}) == {ab}",
               "string_concat({a}, {b}) == {ba}"),
    "concat_length": ("string_length(string_concat({a}, {b})) == {n}",
                      "string_length(string_concat({a}, {b})) == {n} + 1"),
    "replace": ("string_replace({a}, {b}, \"\") == {a}",
                "string_replace({a}, {a}, {b}) == {a}"),
    "reverse": ("string_reverse(string_concat({a}, {b})) == {ba}",
                "string_reverse(string_concat({a}, {b})) == {ab}"),
    "boundary": ("string_is_char_boundary(string_concat({a}, {b}), {n} - 1)",
                 "!string_is_char_boundary(string_concat({a}, {b}), {n} - 1)"),
}
SIZES = [(24, 24), (1_000, 32_000), (32_000, 1_000), (20_000, 20_000)]


@pytest.mark.parametrize("setting", ["plain", "eager_gc"])
@pytest.mark.parametrize("sizes", SIZES, ids=lambda s: f"{s[0]}+{s[1]}")
@pytest.mark.parametrize("claim", LONG)
def test_a_long_argument_is_read_whole(
    claim: str, sizes: tuple[int, int], setting: str,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Handing a long argument over allocates, and may collect."""
    if setting == "eager_gc":
        monkeypatch.setenv("VERA_EAGER_GC", "1")
    evaluate._run.cache_clear()
    evaluate._module.cache_clear()
    first, second = sizes
    texts = {"a": f'"{A * first}"', "b": f'"{B * second}"', "n": first + second,
             "ab": f'"{A * first}{B * second}"',
             "ba": f'"{B * second}{A * first}"'}
    source = "".join(
        f"public fn {name}(@Unit -> @Bool) requires(true) ensures(true) "
        f"effects(pure) {{ assert({form.format(**texts)}); true }}\n"
        for name, form in zip(("holds", "fails"), LONG[claim], strict=True))
    rows = {o.fn_name: o.status for o in pipeline.verify(source).obligations
            if o.kind == "assert"}
    assert rows == {"holds": "verified", "fails": "violated"}
    if first + second < 100:  # an eager run of a long one takes a minute
        module = pipeline.compile(source).result
        assert pipeline.run(module, "holds").value == 1
        assert pipeline.run(module, "fails").trap is not None


# =====================================================================
# Every built-in that qualifies
# =====================================================================

QUALIFYING = sorted(n for n in TypeEnv().functions if evaluate.signature(n))

#: Argument values of each type, chosen so no two built-ins agree on all.
VALUES: dict[str, tuple[Any, ...]] = {
    "Bool": (True, False), "Byte": (0, 65, 255), "Nat": (0, 2, 5, 65),
    "Int": (0, 1, -3, 66), "String": ("", "x", "aB é", "É1", " \t"),
}


def _written(value: Any, ty: str) -> str:
    if ty == "Bool":
        return str(value).lower()
    if ty == "String":
        return '"' + value.replace("\t", "\\t") + '"'
    return f"0 - {-value}" if value < 0 else str(value)


def _argument_lists(name: str) -> list[tuple[Any, ...]]:
    """Each argument over its type's values, the others at each of two."""
    known = evaluate.signature(name)
    assert known is not None
    lists: list[tuple[Any, ...]] = []
    for at, ty in enumerate(known[0]):
        for value in VALUES[ty]:
            for other in (0, 1):
                row = tuple(value if i == at else VALUES[t][other]
                            for i, t in enumerate(known[0]))
                if row not in lists:
                    lists.append(row)
    return lists


@pytest.mark.parametrize("name", QUALIFYING)
def test_a_built_in_s_value_is_what_a_program_returns(name: str) -> None:
    known = evaluate.signature(name)
    assert known is not None
    parameters, returns = known
    rows = _argument_lists(name)
    lines = []
    for k, row in enumerate(rows):
        lets = "".join(
            f"let @{t} = {_written(v, t)}; "
            for v, t in zip(row, parameters, strict=True))
        slots = ", ".join(
            f"@{t}.{parameters[i + 1:].count(t)}"
            for i, t in enumerate(parameters))
        lines.append(
            f"public fn f{k}(@Unit -> @{returns}) requires(true) "
            f"ensures(true) effects(pure) {{ {lets}{name}({slots}) }}\n")
    module = pipeline.compile("".join(lines)).result
    answered = 0
    for k, row in enumerate(rows):
        ran = pipeline.run(module, f"f{k}")
        returned = None if ran.trap is not None else ran.value
        stated = evaluate.value(name, row)
        assert stated == returned, (name, row)
        answered += stated is not None
    assert answered, "no argument list has a value"


# =====================================================================
# `vera test`
# =====================================================================

#: Input constraints that hold of 0 to 6 at most, by whether every built-in's
#: call in each has a known value.
CONSTRAINTS: dict[str, tuple[str, bool]] = {
    "known_and": ('string_is_char_boundary("é x", 2) && @Nat.0 < 7', True),
    "known_or": ('string_is_char_boundary("é x", 1) || @Nat.0 < 7', True),
    "known_bound": ("@Nat.0 < string_length(nat_to_string(1234567))", True),
    "unknown": ('string_is_char_boundary("ééé", @Nat.0) && @Nat.0 < 7', False),
    "unknown_or": ('@Nat.0 < 7 || !string_is_char_boundary("ab", @Nat.0)', False),
    "mixed": ('string_length(nat_to_string(@Nat.0)) == '
              'string_length(nat_to_string(5)) && @Nat.0 < 7', False),
}


@pytest.mark.parametrize("place", ["requires", "type"])
@pytest.mark.parametrize("constraint", CONSTRAINTS)
def test_vera_test_reports_no_failure_of_a_claim_that_holds(
    constraint: str, place: str,
) -> None:
    """The fold keeps each claim from the solver, so a trial decides it."""
    states, known = CONSTRAINTS[constraint]
    declared = f"type In = {{ @Nat | {states} }};\n" if place == "type" else ""
    slot, requires = ("In", "true") if place == "type" else ("Nat", states)
    source = declared + "".join(
        f"public fn {name}(@{slot} -> @Int) requires({requires}) "
        f"ensures(@Int.result < {bound}) effects(pure) {{ array_fold([1], 0, "
        f"fn(@Int, @Int -> @Int) effects(pure) {{ @{slot}.0 }}) }}\n"
        for name, bound in (("holds", 7), ("fails", 0)))
    results = {f.fn_name: f for f in
               pipeline.contract_test(source, trials=20).result.functions}
    assert set(results) == {"holds", "fails"}
    for name, result in results.items():
        assert (result.category != "skipped") == known, result.reason
        if known:
            assert result.trials_run > 0
            assert result.trials_failed == (
                result.trials_run if name == "fails" else 0)


# =====================================================================
# Named programs, run on every pull request
# =====================================================================


def _one(body: str, ty: str = "Unit", returns: str = "Bool",
         requires: str = "true", ensures: str = "true") -> str:
    return (f"public fn f(@{ty} -> @{returns}) requires({requires}) "
            f"ensures({ensures}) effects(pure) {{ {body} }}\n")


def _rows(source: str) -> list[tuple[str, str, str | None]]:
    """The rows that state something, by kind, status and code."""
    return [(o.kind, o.status, o.error_code or None)
            for o in pipeline.verify(source).obligations
            if o.expr_text != "true"]


def test_repro_a_slice_of_a_literal_is_decided() -> None:
    cut = _one('string_slice("é x", 0, 1)', returns="String")
    whole = _one('string_slice("é x", 0, 2)', returns="String")
    assert _rows(cut) == [("call_pre", "violated", "E501")]
    assert _rows(whole) == [("call_pre", "verified", None)]
    assert pipeline.run(cut, "f", []).trap is not None
    assert pipeline.run(whole, "f", []).value == "é"


NON_EMPTY = "type NonEmpty = { @String | string_length(@String.0) > 0 };\n"


def test_repro_a_refinement_a_known_value_breaks_is_refused() -> None:
    for value, row in (
            ('""', ("refine_bind", "violated", "E505")),
            ('string_strip("  ")', ("refine_bind", "violated", "E505")),
            ('string_strip(" x ")', ("refine_bind", "verified", None))):
        source = NON_EMPTY + _one(f"let @NonEmpty = {value}; true")
        assert _rows(source) == [row], value


def test_repro_a_known_value_reaches_through_a_let_and_a_call() -> None:
    source = _one(
        'let @String = string_upper("é"); let @Nat = string_length(@String.0); '
        'assert(string_slice(@String.0, 0, @Nat.0) == "É"); true')
    assert _rows(source) and {s for _, s, _ in _rows(source)} == {"verified"}


@pytest.mark.parametrize("setting", ["plain", "eager_gc"])
@pytest.mark.parametrize("sizes", [(24, 24), (1_000, 32_000)])
def test_repro_an_argument_is_not_freed_as_the_next_is_handed_over(
    sizes: tuple[int, int], setting: str, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """With unrooted arguments the false claim was proved and the true one
    refused: at 33,000 bytes with no setting, at 48 with a collection at
    every allocation."""
    if setting == "eager_gc":
        monkeypatch.setenv("VERA_EAGER_GC", "1")
    evaluate._run.cache_clear()
    evaluate._module.cache_clear()
    first, second = A * sizes[0], B * sizes[1]
    claim = (f'string_starts_with(string_concat("{first}", "{second}"), '
             f'"{first}")')
    assert _rows(_one(f"assert(!{claim}); true")) == [
        ("assert", "violated", "E507")]
    assert _rows(_one(f"assert({claim}); true")) == [
        ("assert", "verified", None)]


@pytest.mark.parametrize("argument", [
    "if true then { 42 } else { 7 }",
    "pick(42)",
])
def test_repro_an_argument_the_spec_does_not_list_is_not_known(
    argument: str,
) -> None:
    """Spec §6.4.2 lists what is known.  An `if` is not in the list, though
    its term folds to a number, nor is a user function's result."""
    source = (
        "private fn pick(@Nat -> @Nat) requires(true) "
        "ensures(@Nat.result == @Nat.0) effects(pure) { @Nat.0 }\n"
        + _one(f'nat_to_string({argument}) == "42"', ensures="@Bool.result"))
    assert ("ensures", "tier3", "E522") in _rows(source)
    assert pipeline.run(source, "f", []).value == 1


@pytest.mark.parametrize("call", [
    'string_slice("é x", 1, @Nat.0)',
    'string_slice("é x", @Nat.0, 1)',
    'string_slice(string_lower("É x"), 1, @Nat.0)',
    'string_pad_start(nat_to_string(@Nat.0), 4294967298, '
    'nat_to_string(@Nat.0))',
])
def test_repro_a_clause_with_a_part_that_has_no_term_is_checked_at_run_time(
    call: str,
) -> None:
    """Spec §6.4.2: the part the verifier can state is false of every input,
    and the other has no term, so no question is asked of the whole."""
    source = _one(call, "Nat", "String")
    assert [r for r in _rows(source) if r[0] == "call_pre"] == [
        ("call_pre", "tier3", "E532")]
    assert pipeline.run(source, "f", [0]).trap is not None


#: Forms of an argument spec §6.4.2 does not list, each 65 when it runs.
UNLISTED = {
    "if": "if true then { 65 } else { 66 }",
    "block": "{ let @Nat = 65; @Nat.0 }",
    "match": "match Some(65) { Some(@Nat) -> @Nat.0, None -> 66 }",
    "under_an_operator": "1 + (if true then { 64 } else { 66 })",
    "user_call": "pick(65)",
}
#: Forms it does list, each 65 when it runs.
LISTED = {
    "literal": "65",
    "operator": "64 + 1",
    "built_in": 'string_char_code("A", 0)',
}
#: Each way the verifier comes to an argument: of a call with no declared
#: clause; of a call whose clause has been read over it; of the library
#: function that clause calls; and of a call that is itself an argument.
#: Each claim holds when it runs.
WAYS = {
    "no_clause": 'nat_to_string({}) == "65"',
    "clause": 'string_from_char_code({}) == "A"',
    "clause_refuted": '!(string_from_char_code({}) == "B")',
    "in_the_clause": 'string_length(string_slice("é x", 0, {})) == 4',
    "nested": 'string_length(string_from_char_code({})) == 1',
}
#: Each way the argument stands for the form's value: the form itself, and a
#: slot or `@Nat.result` that comes to stand for it.  `<form>` is the form,
#: and `<claim>` the claim over the name given first.  The member after it
#: says whether spec §6.4.2 lists the binder: a listed one is known where the
#: form is, and no other is ever known.
BINDERS: dict[str, tuple[str, bool, str]] = {
    "itself": ("<form>", True, _one("assert(<claim>); true")),
    "let": ("@Nat.0", True, _one(
        "let @Nat = <form>; assert(<claim>); true")),
    "let_of_a_let": ("@Nat.0", True, _one(
        "let @Nat = <form>; let @Nat = @Nat.0; assert(<claim>); true")),
    "let_past_another": ("@Nat.1", True, _one(
        "let @Nat = <form>; let @Nat = pick(66); assert(<claim>); true")),
    "refined_let": ("@Low.0", False, _one(
        "let @Low = <form>; assert(<claim>); true")),
    "narrowing_let": ("@Nat.0", False, _one(
        "let @Int = <form>; let @Nat = @Int.0; assert(<claim>); true")),
    "result": ("@Nat.result", True, _one(
        "<form>", returns="Nat", ensures="<claim>")),
    "result_after_a_let": ("@Nat.result", True, _one(
        "let @Nat = <form>; @Nat.0", returns="Nat", ensures="<claim>")),
    "result_after_a_call": ("@Nat.result", True, _one(
        "<form>", returns="Nat", ensures="pick(1) == 1 && <claim>")),
    "refined_return": ("@Nat.0", True, (
        "type Is = { @Nat | @Nat.0 < 128 && <claim> };\n"
        "private fn g(@Unit -> @Is) requires(true) ensures(true) "
        "effects(pure) { <form> }\n" + _one("let @Is = g(()); true"))),
    "refined_return_of_a_generic": ("@Nat.0", True, (
        "type Is = { @Nat | @Nat.0 < 128 && <claim> };\n"
        "private forall<T> fn g(@T -> @Is) requires(true) ensures(true) "
        "effects(pure) { <form> }\n" + _one("true"))),
    "measure": ("@Nat.0", True, (
        "private fn g(@Nat -> @Nat) requires(true) ensures(true) "
        "decreases(if @Nat.0 == 65 && <claim> then { 1 } else { 1000 }) "
        "effects(pure) { if @Nat.0 > 100 then { g(<form>) } else { 0 } }\n"
        + _one("g(101) == 0"))),
    "parameter_at_a_call": ("@Nat.0", True, (
        "private fn asks(@Nat -> @Bool) requires(@Nat.0 < 128 && <claim>) "
        "ensures(true) effects(pure) { true }\n" + _one("asks(<form>)"))),
    "refinement": ("@Nat.0", True, (
        "type Is = { @Nat | @Nat.0 < 128 && <claim> };\n"
        + _one("let @Is = <form>; true"))),
    "destructuring": ("@Nat.0", False, _one(
        "let Tuple<@Bool, @Nat> = Tuple(true, <form>); "
        "assert(<claim>); true")),
    "pattern": ("@Nat.0", False, _one(
        "match Some(<form>) { Some(@Nat) -> { assert(<claim>); true }, "
        "None -> true }")),
    "closure": ("@Nat.0", False, _one(
        "apply_fn(fn(@Nat -> @Bool) effects(pure) "
        "{ assert(<claim>); true }, <form>)")),
    "handler_clause": ("@Nat.0", False, _one(
        "handle[State<Nat>](@Nat = 65) { get(@Unit) -> { resume(@Nat.0) }, "
        "put(@Nat) -> { assert(<claim>); resume(()) } with @Nat = @Nat.0 } "
        "in { put(<form>); true }")),
    "handler_state": ("@Nat.0", False, _one(
        "handle[State<Nat>](@Nat = <form>) { get(@Unit) -> "
        "{ resume(@Nat.0) }, put(@Nat) -> { resume(()) } "
        "with @Nat = @Nat.0 } in { let @Nat = get(()); assert(<claim>); true }")),
    "parameter": ("@Nat.0", False, (
        "private fn g(@Nat -> @Bool) requires(@Nat.0 == 65) ensures(true) "
        "effects(pure) { assert(<claim>); true }\n" + _one("g(<form>)"))),
}
#: The rows a binder is read in, where they are not `f`'s: the function, and
#: the one kind of row (a measure is also read of its own function's
#: parameter, which is not known).
READERS = {
    "parameter": ("g", "assert"),
    "refined_return": ("g", "refine_bind"),
    "refined_return_of_a_generic": ("g", "refine_bind"),
    "measure": ("g", "decreases"),
}
BINDER_HELPERS = (
    "type Low = { @Nat | @Nat.0 < 100 };\n"
    "private fn pick(@Nat -> @Nat) requires(true) "
    "ensures(@Nat.result == @Nat.0) effects(pure) { @Nat.0 }\n")


def _bound(form: str, binder: str, way: str) -> str:
    name, _, program = BINDERS[binder]
    claim = WAYS[way].format(name)
    return (BINDER_HELPERS
            + program.replace("<claim>", claim).replace("<form>", form))


@pytest.mark.parametrize("way", WAYS)
@pytest.mark.parametrize("binder", BINDERS)
@pytest.mark.parametrize("form", [*UNLISTED, *LISTED])
def test_repro_an_argument_is_known_by_its_form_however_it_is_read(
    form: str, binder: str, way: str,
) -> None:
    """A slot was known where its term folded to a value, whatever
    expression it was bound to, and an argument where a clause had left a
    term for it."""
    source = _bound({**UNLISTED, **LISTED}[form], binder, way)
    reader, kind = READERS.get(binder, ("f", None))
    kinds = ((kind,) if kind is not None
             else ("assert", "call_pre", "ensures", "refine_bind"))
    statuses = {
        o.status for o in pipeline.verify(source).obligations
        if o.fn_name == reader and o.expr_text != "true" and o.kind in kinds}
    known = form in LISTED and BINDERS[binder][1]
    assert "violated" not in statuses
    assert ("tier3" in statuses) != known
    assert statuses
    assert pipeline.run(source, "f", []).trap is None


def test_repro_a_float_literal_is_no_known_part() -> None:
    """A `Float64` is no type a qualifying built-in takes, so a comparison of
    two is not known, by a `let` as where it is written."""
    for body in (
            'let @Bool = 0.5 < 1.5; assert(bool_to_string(@Bool.0) == "true")',
            'assert(bool_to_string(0.5 < 1.5) == "true")'):
        assert _rows(_one(f"{body}; true")) == [("assert", "tier3", "E535")]


def test_repro_a_let_of_an_if_is_not_known() -> None:
    """Proved for "A", and E507 for "B", where the `let` was read as the value
    its term folds to."""
    for text in "AB":
        source = _one("let @Nat = if true then { 65 } else { 66 }; "
                      f'assert(string_from_char_code(@Nat.0) == "{text}"); '
                      "true")
        rows = [r for r in _rows(source) if r[0] == "assert"]
        assert rows == [("assert", "tier3", "E535")], text


@pytest.mark.parametrize("program", [
    'private fn asks(@Nat -> @Bool) requires(nat_to_string(@Nat.0) == "65") '
    "ensures(true) effects(pure) { true }\n"
    + _one("let @Bool = asks(<a>); asks(<b>)"),
    'type Is = { @Nat | nat_to_string(@Nat.0) == "65" };\n'
    + _one("let @Is = <a>; let @Is = <b>; true"),
])
def test_repro_a_neighbour_s_known_value_is_not_another_reading_s(
    program: str,
) -> None:
    """One contract read of 65 and of a block whose term is 65: the block was
    known after the literal and not before it."""
    for first, second, statuses in (
            ("65", "{ 65 }", ["verified", "tier3"]),
            ("{ 65 }", "65", ["tier3", "verified"])):
        source = program.replace("<a>", first).replace("<b>", second)
        rows = [status for kind, status, _ in _rows(source)
                if kind in ("call_pre", "refine_bind")]
        assert rows == statuses


def test_repro_a_pure_call_s_result_is_another_s_on_an_equal_argument() -> None:
    """The contract reads the text through a pure function, whose result for 65
    is one value (#2107, spec §6.4.2): the first call's `ensures` says what it
    is, and the block's term is 65 too.  The block is still not known, so
    where no call before it is on the literal nothing says so."""
    program = (
        "private fn asks(@Nat -> @Bool) requires(is_a(@Nat.0)) "
        "ensures(true) effects(pure) { true }\n"
        "private fn is_a(@Nat -> @Bool) requires(true) "
        'ensures(@Bool.result == (nat_to_string(@Nat.0) == "65")) '
        'effects(pure) { nat_to_string(@Nat.0) == "65" }\n'
        + _one("let @Bool = asks(<a>); asks(<b>)"))
    for first, second, statuses in (
            ("65", "{ 65 }", ["verified", "verified"]),
            ("65", "{ 66 }", ["verified", "tier3"]),
            ("{ 65 }", "65", ["tier3", "verified"]),
            ("{ 65 }", "{ 65 }", ["tier3", "tier3"])):
        source = program.replace("<a>", first).replace("<b>", second)
        rows = [status for kind, status, _ in _rows(source)
                if kind == "call_pre"]
        assert rows == statuses, (first, second)


def test_repro_two_calls_that_differ_in_an_argument_are_two_values() -> None:
    """One node read at two values, and two nodes at one value."""
    source = (
        "private fn holds(@Nat -> @Bool) requires(true) "
        "ensures(@Bool.result == (@Nat.0 == 1)) effects(pure) "
        "{ @Nat.0 == 1 }\n" + _one(
            'let @Nat = 1; let @String = nat_to_string(@Nat.0); '
            'let @Nat = 2; let @String = nat_to_string(@Nat.0); '
            'assert(@String.0 == "2" && @String.1 == "1"); '
            'assert(@String.0 != @String.1); '
            'assert(nat_to_string(2) == @String.0); true'))
    assert [r for r in _rows(source) if r[0] == "assert"] == [
        ("assert", "verified", None)] * 3


def test_repro_a_call_s_two_readings_are_two_values() -> None:
    """A callee's `ensures` is one node, read once for each call's
    argument."""
    source = (
        "private fn same(@Nat, @String -> @Bool) requires(true) "
        "ensures(@Bool.result == (nat_to_string(@Nat.0) == @String.0)) "
        "effects(pure) { nat_to_string(@Nat.0) == @String.0 }\n" + _one(
            'assert(same(1, "1")); assert(same(2, "2")); '
            'assert(!same(2, "1")); true'))
    rows = [r for r in _rows(source) if r[0] == "assert"]
    assert rows == [("assert", "verified", None)] * 3


def test_repro_a_known_value_is_the_same_in_any_order_of_verification() -> None:
    """No row depends on what was asked before it."""
    pair = [_one('assert(string_upper("a") == "A"); true'),
            _one('assert(string_upper("b") == "A"); true')]
    first = [_rows(p) for p in pair]
    assert first == [[("assert", "verified", None)],
                     [("assert", "violated", "E507")]]
    assert [_rows(p) for p in reversed(pair)] == first[::-1]


def test_repro_a_value_past_a_limit_is_checked_when_it_runs() -> None:
    limit = evaluate.MAX_ARGUMENT_BYTES
    form = "assert(string_length(string_upper({})) == {}); true"
    inside = _one(form.format(f'"{A * limit}"', limit))
    past = _one(form.format(f'"{A * (limit + 1)}"', limit + 1))
    assert _rows(inside) == [("assert", "verified", None)]
    assert _rows(past) == [("assert", "tier3", "E535")]


def test_repro_a_user_function_s_result_is_what_its_contract_says() -> None:
    source = ("private fn two(@Unit -> @Nat) requires(true) ensures(true) "
              "effects(pure) { 2 }\n"
              + _one('string_slice("é x", 0, two(()))', returns="String"))
    assert _rows(source) == [("call_pre", "tier3", "E532")]


#: Programs whose arguments are not known.  The fact is about none of them,
#: so each has the rows it has without it, and no error where it says so.
UNKNOWN: dict[str, tuple[str, bool]] = {
    "match_arm": (_one(  # c4: right, as the arm runs for "2" alone
        'match nat_to_string(@Nat.0) { "2" -> string_slice("é x", 0, @Nat.0), '
        '_ -> "" }', "Nat", "String"), True),
    "requires_user": (  # a29
        "private fn ok(@Nat -> @Bool) requires(true) ensures(true) "
        "effects(pure) { @Nat.0 == 2 }\n" + _one(
            'string_slice("é x", 0, @Nat.0)', "Nat", "String", "ok(@Nat.0)"),
        True),
    "requires_built_in": (_one(  # a02
        'string_slice("é x", 0, @Nat.0)', "Nat", "String",
        'nat_to_string(@Nat.0) == "2"'), True),
    "state": (  # s5: false, as the two steps return 0 and 1
        "private fn step(@Unit -> @Nat) requires(true) "
        "ensures(@Nat.result == old(State<Nat>)) effects(<State<Nat>>) "
        "{ let @Nat = get(()); put(@Nat.0 + 1); @Nat.0 }\n"
        "public fn f(@Unit -> @Bool) requires(true) ensures(@Bool.result) "
        "effects(<State<Nat>>) { put(0); let @Nat = step(()); "
        "let @Nat = step(()); if @Nat.0 < 2 && @Nat.1 < 2 then { "
        'string_char_code("ab", @Nat.0) == string_char_code("ab", @Nat.1) } '
        "else { true } }\n", True),
    "ensures_no_check": (  # b04
        "private fn mk(@Int -> @String) requires(true) "
        "ensures(string_length(@String.result) < 4) effects(pure) "
        '{ if @Int.0 == 1 then { "no" } else { "yes" } }\n'
        "public fn greet(@Int -> @String) requires(true) "
        'ensures(@String.result == "yes") effects(pure) { mk(@Int.0) }\n'
        + _one('greet(1) == "yes"', ensures="@Bool.result"), False),
    "tuple_no_check": (  # b05
        'type Yes = { @String | @String.0 == "yes" };\n'
        "private fn mk(@Int -> @String) requires(true) "
        "ensures(string_length(@String.result) < 4) effects(pure) "
        '{ if @Int.0 == 1 then { "no" } else { "yes" } }\n'
        "private fn take(@Tuple<Int, Yes> -> @Bool) requires(true) "
        "ensures(@Bool.result) effects(pure) "
        "{ let Tuple<@Int, @Yes> = @Tuple<Int, Yes>.0; @Yes.0 == \"yes\" }\n"
        + _one("take(Tuple(1, mk(1)))"), False),
    "narrowed_argument": (  # b07
        "private fn low(@String, @Int -> @Int) requires(true) "
        "ensures(@Int.result <= @Int.0) "
        "ensures(@Int.result <= string_length(@String.0)) effects(pure) "
        "{ if @Int.0 <= string_length(@String.0) then { @Int.0 } "
        "else { string_length(@String.0) } }\n"
        "public fn f(@String, @Int -> @String) requires(true) ensures(true) "
        "effects(pure) { string_slice(@String.0, 0, low(@String.0, @Int.0)) }\n",
        False),
    "json": (  # n5
        "public fn avg(@Json -> @Int) requires(json_array_length(@Json.0) > 0) "
        "ensures(true) effects(pure) { 100 / json_array_length(@Json.0) }\n"
        "public fn same(@Json -> @Bool) requires(true) ensures(@Bool.result) "
        "effects(pure) { json_array_length(@Json.0) == "
        "json_array_length(@Json.0) }\n"
        "public fn bound(@String, @Nat -> @Bool) "
        "requires(string_is_char_boundary(@String.0, @Nat.0)) "
        "ensures(@Bool.result) effects(pure) "
        "{ string_is_char_boundary(@String.0, @Nat.0) }\n", True),
    "json_branch": (_one(  # n7
        "if json_array_length(@Json.0) > 0 then "
        "{ 100 / json_array_length(@Json.0) } else { 0 }", "Json", "Int"),
        True),
    "refined_parameter": (  # x1
        'type Edge = { @Nat | string_is_char_boundary("éx", @Nat.0) };\n'
        + _one('string_slice("éx", 0, @Edge.0)', "Edge", "String"), True),
    "refined_json": (  # x6
        "type Full = { @Json | json_array_length(@Json.0) > 0 };\n"
        + _one("json_array_length(@Full.0)", "Full", "Int"), True),
    "refined_text": (  # x8
        "type Cut1 = { @String | string_is_char_boundary(@String.0, 1) };\n"
        + _one("string_slice(@Cut1.0, 0, 1)", "Cut1", "String"), True),
    "refined_in_option": (  # x9
        'type Edge = { @Nat | string_is_char_boundary("éx", @Nat.0) };\n'
        + _one("match @Option<Edge>.0 { Some(@Edge) -> 1, None -> 0 }",
               "Option<Edge>", "Nat"), True),
    "refined_result": (  # y1
        "type Cut1 = { @String | string_is_char_boundary(@String.0, 1) };\n"
        + _one("@String.0", "String", "Cut1"), True),
    "long_text_in_a_type": (  # y2
        f'type Edge = {{ @Nat | string_is_char_boundary("{A * 2_000}", '
        "@Nat.0) };\n" + _one("@Nat.0", "Nat", "Edge"), True),
    "json_result": (_one(  # u2
        "json_array_length(@Json.0)", "Json", "Int",
        ensures="@Int.result == json_array_length(@Json.0)"), True),
}


@pytest.fixture(params=UNKNOWN)
def unknown_repro(request: pytest.FixtureRequest) -> tuple[str, bool]:
    return UNKNOWN[request.param]


def test_repro_a_program_with_no_known_argument_keeps_its_rows(
    unknown_repro: tuple[str, bool],
) -> None:
    source, no_error = unknown_repro
    rows = _rows(source)
    with _without_the_fact():
        assert _rows(source) == rows
    assert rows
    if no_error:
        assert "violated" not in {status for _, status, _ in rows}


def test_repro_two_steps_of_a_state_are_not_proved_equal() -> None:
    source, _ = UNKNOWN["state"]
    handled = source + under_handler("f(())", cell="Nat", returns="Bool")
    assert pipeline.run(handled, "main", []).trap is not None
    assert "verified" not in {
        o.status for o in pipeline.verify(source).obligations
        if o.fn_name == "f" and o.kind == "ensures"}


def test_repro_vera_test_reports_no_failure_of_t3() -> None:
    """Right for every input; the constraint reads an unknown argument, so
    each is skipped by the conjunct that stops it."""
    digits = 'string_char_code("0123456789abcdef", '
    fold = ("array_fold([1], 0, fn(@Int, @Int -> @Int) effects(pure) {{ {} }})")
    source = (
        f"type Letter = {{ @Nat | @Nat.0 < 16 && {digits}@Nat.0) >= 97 }};\n"
        "public fn by_type(@Letter -> @Int) requires(true) "
        "ensures(@Int.result >= 10) effects(pure) { "
        + fold.format("@Letter.0") + " }\n"
        f"public fn by_mod(@Nat -> @Int) requires({digits}@Nat.0 % 16) >= 97) "
        "ensures(@Int.result >= 10) effects(pure) { "
        + fold.format("@Nat.0 % 16") + " }\n"
        "public fn by_or(@Nat -> @Int) requires(@Nat.0 >= 16 || "
        f"{digits}@Nat.0) >= 97) ensures(@Int.result >= 10) effects(pure) {{ "
        + fold.format("@Nat.0") + " }\n")
    results = pipeline.contract_test(source).result.functions
    assert [(f.category, f.trials_failed) for f in results] == [
        ("skipped", 0)] * 3
    assert all("string_char_code" in f.reason for f in results)


def test_repro_the_tester_skips_a_constraint_that_reads_a_stand_in(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The guard, with a term where there is none today: an unknown call as
    a constant with no fact, which a solver gives any value it likes."""
    import z3

    real = SmtContext._known_call

    def loose(self: SmtContext, call: Any, env: Any, arguments: Any) -> Any:
        term = real(self, call, env, arguments)
        if term is None and call.name == "nat_to_string":
            term = z3.Const("unstated", z3.StringSort())
            self._taint(term)
        return term

    monkeypatch.setattr(SmtContext, "_known_call", loose)
    source = _one("array_fold([1], 0, fn(@Int, @Int -> @Int) effects(pure) "
                  "{ @Nat.0 })", "Nat", "Int", 'nat_to_string(@Nat.0) == "2"',
                  "@Int.result == 2")
    (result,) = pipeline.contract_test(source).result.functions
    assert (result.category, result.trials_run) == ("skipped", 0)
    assert "nat_to_string" in result.reason


def test_repro_the_tester_generates_from_a_known_value() -> None:
    """A constraint that reads a known call, in a type's predicate and in a
    `requires`: every input it generates meets it."""
    fold = ("array_fold([1], 0, fn(@Int, @Int -> @Int) effects(pure) "
            "{{ {} }})")
    length = 'string_length(string_upper("abc"))'
    source = (
        f"type Three = {{ @Int | @Int.0 == {length} }};\n"
        "public fn by_type(@Three -> @Int) requires(true) "
        "ensures(@Int.result == 3) effects(pure) { "
        + fold.format("@Three.0") + " }\n"
        f"public fn by_clause(@Int -> @Int) requires(@Int.0 == {length}) "
        "ensures(@Int.result == 3) effects(pure) { "
        + fold.format("@Int.2") + " }\n")
    results = pipeline.contract_test(source).result.functions
    assert [(f.category, f.trials_failed) for f in results] == [
        ("tested", 0)] * 2
    assert all(f.trials_run for f in results)


def _facts_in_each_query(
    source: str, monkeypatch: pytest.MonkeyPatch,
) -> list[tuple[set[str], set[str], set[str]]]:
    """For each query of a verification: the known calls whose value it is
    given, those the rest of it reads, by their stand-ins' names, and the
    texts among the values."""
    import z3

    asked: list[list[Any]] = []
    known: dict[str, Any] = {}
    check, facts = z3.Solver.check, SmtContext.known_facts

    def counted(self: Any, *extra: Any) -> Any:
        asked.append([*self.assertions(), *extra])
        return check(self, *extra)

    def noted(self: SmtContext, terms: Any) -> Any:
        known.update({term.decl().name(): value
                      for term, value in self._known_values.values()})
        return facts(self, terms)

    monkeypatch.setattr(z3.Solver, "check", counted)
    monkeypatch.setattr(SmtContext, "known_facts", noted)
    assert not pipeline.verify(source).errors

    def names(term: Any) -> set[str]:
        if term.num_args() == 0:
            return {term.decl().name()} & known.keys()
        return {n for kid in term.children() for n in names(kid)}

    queries = []
    for terms in asked:
        stated: set[str] = set()
        read: set[str] = set()
        for term in terms:
            # The fact `stand-in == value`, which Z3 may hold turned round.
            sides = term.children() if z3.is_eq(term) else []
            of = {side.decl().name() for side, other in zip(
                      sides, sides[::-1], strict=True)
                  if side.num_args() == 0
                  and side.decl().name() in known
                  and other.eq(known[side.decl().name()])}
            if of:
                stated |= of
            else:
                read |= names(term)
        queries.append(
            (stated, read, {n for n in stated if z3.is_string(known[n])}))
    return queries


def test_repro_a_query_is_given_the_known_values_it_reads_alone(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Each text was stated to every query, so what a program's texts cost
    grew with the queries times the texts.  Counted, not timed."""
    source = _one("".join(
        f'assert(string_length(string_repeat("a", {n})) == {n}); '
        for n in range(3, 23)) + "true")
    queries = _facts_in_each_query(source, monkeypatch)
    assert len(queries) > 20
    assert any(stated for stated, _, _ in queries)
    assert any(read and not stated for stated, read, _ in queries)  # withheld
    for stated, read, texts in queries:
        assert stated <= read
        assert not texts


@pytest.mark.parametrize("claim", [
    # By the goal, by a branch, by a fact before it, and by a clause.
    _one('string_upper("a") == "A"', ensures="@Bool.result"),
    _one('if string_upper("a") == "A" then { true } else { false }',
         ensures="@Bool.result"),
    _one('assert(@String.0 == string_upper("a")); @String.0 == "A"',
         "String", ensures="@Bool.result"),
    _one('@String.0 == "A"', "String", requires='@String.0 == string_upper("a")',
         ensures="@Bool.result"),
    # By what a narrowed value's type states.
    'type A = { @String | @String.0 == string_upper("a") };\n' + _one(
        'let @A = @String.0; @A.0 == "A"', "String", ensures="@Bool.result"),
])
def test_repro_each_place_a_query_reads_a_known_value_states_it(
    claim: str,
) -> None:
    assert ("ensures", "verified", None) in _rows(claim)


def test_repro_an_assume_a_known_value_contradicts_proves_nothing() -> None:
    """The screen of the premises is given the values they read: the false
    `assume` would otherwise prove the division."""
    source = _one('assume(string_length(string_upper("abc")) > 5); '
                  "100 / @Int.0", "Int", "Int")
    result = pipeline.verify(source)
    assert "E539" in [d.error_code for d in result.diagnostics]
    assert "verified" not in {
        o.status for o in result.obligations if o.expr_text != "true"}


@pytest.mark.parametrize(("hold", "status"), [
    (lambda smt, fact: smt.assume(fact), "verified"),
    (lambda smt, fact: smt.assume_narrowed([fact], {0}), "verified"),
    (lambda smt, fact: smt.withhold(fact), "disclosed"),
])
def test_repro_a_fact_held_apart_brings_the_known_value_it_reads(
    hold: Any, status: str,
) -> None:
    """The lists a query reads beside its path, each asked directly."""
    import z3

    smt = SmtContext()
    known, value = z3.Int("a call"), z3.Int("value")
    smt._known_values[known.get_id()] = (known, z3.IntVal(3))
    hold(smt, value == known)
    assert smt.check_valid(value == 3, []).status == status


# =====================================================================
# A call no value makes right
# =====================================================================

ALWAYS = "No input makes this {} right."
NEVER_RUNS = "It stands in code that never runs."


def _error(source: str) -> Any:
    (error,) = pipeline.verify(source).errors
    return error


def test_repro_a_call_no_value_makes_right_says_so() -> None:
    """The parameter decides whether the branch runs, so the verifier cannot
    say that it never does."""
    error = _error(_one(
        'match nat_to_string(@Nat.0) { "hello" -> string_slice("é x", 0, 1), '
        '_ -> "" }', "Nat", "String"))
    assert error.error_code == "E501"
    assert error.description.startswith(
        "Call to 'string_slice' in function 'f' violates the callee's "
        "precondition. No input makes this call right.\n")
    assert NEVER_RUNS not in error.description
    assert error.fix == (
        "Correct the call so that the precondition holds, or delete the "
        "branch that holds this call if it is never meant to run.")


@pytest.mark.parametrize("body", [
    'if string_upper("a") == "B" then { string_slice("é x", 0, 1) } '
    'else { "" }',
    'let @String = string_lower("ÉX"); if @String.0 == "B" then '
    '{ string_slice(@String.0, 0, 1) } else { "" }',
    'if string_upper("a") == "A" then { "" } else '
    '{ string_slice("é x", 0, 1) }',
    'if string_upper("a") == "B" then { nat_to_string(string_char_code("", 0)) '
    '} else { "" }',
])
def test_repro_a_wrong_call_in_a_dead_branch_is_not_silent(body: str) -> None:
    """The premises there contradict each other, and prove every goal."""
    source = _one(body, returns="String")
    error = _error(source)
    assert error.error_code == "E501"
    assert f" {ALWAYS.format('call')} {NEVER_RUNS}\n" in error.description
    assert "Counterexample" not in error.description
    assert error.fix == (
        "Delete the branch that holds this call, which never runs, or "
        "correct the call so that the precondition holds.")
    assert pipeline.run(source, "f", []).trap is None


DEAD = 'if string_upper("a") == "B" then {{ {} }} else {{ 0 }}'


@pytest.mark.parametrize("call", [
    'string_char_code("abcd", @Nat.0 + 4)',
    # Named by a `let`, the text's length has no term but its known value.
    'let @String = "abcd"; string_char_code(@String.0, @Nat.0 + 4)',
    "assert(@Nat.0 > 5); string_char_code(\"abcd\", @Nat.0)",
    'let @Nat = past(@Nat.0); string_char_code("abcd", @Nat.0)',
    # And one a plain condition already shows never to run.
    'if false then { string_char_code("abcd", @Nat.0 + 4) } else { 0 }',
    'if @Nat.0 < 0 then { string_char_code("abcd", @Nat.0 + 4) } else { 0 }',
])
def test_repro_a_call_wrong_for_every_input_of_a_dead_branch_is_refused(
    call: str,
) -> None:
    """No known value makes these wrong: a parameter's range does, or a fact
    the branch itself establishes.  The premises are read without the known
    call that shows the branch dead."""
    source = ("private fn past(@Nat -> @Nat) requires(true) "
              "ensures(@Nat.result > 4) effects(pure) { 5 }\n"
              + _one(DEAD.format(call), "Nat", "Nat"))
    error = _error(source)
    assert error.error_code == "E501"
    assert NEVER_RUNS in error.description


@pytest.mark.parametrize("call", [
    'string_char_code("abcd", 3)',
    'string_length(string_slice("é x", 0, 2))',
    'if @Nat.0 < 4 then { string_char_code("abcd", @Nat.0) } else { 0 }',
    'if @Nat.0 < 0 then { string_char_code("abcd", @Nat.0 + 3) } else { 0 }',
    'if false then { string_char_code("abcd", @Nat.0 + 3) } else { 0 }',
])
def test_repro_a_right_call_in_a_dead_branch_is_proved(call: str) -> None:
    """Some value of its arguments meets the precondition of each."""
    rows = _rows(_one(DEAD.format(call), "Nat", "Nat"))
    assert [r for r in rows if r[0] == "call_pre"] == [
        ("call_pre", "verified", None)]


@pytest.mark.parametrize(("source", "dead"), [
    (NON_EMPTY + _one('let @NonEmpty = ""; true'), False),
    (NON_EMPTY + _one('let @NonEmpty = string_strip(" "); true'), False),
    ("type Pos = { @Int | @Int.0 > 0 };\n" + _one(
        'if string_upper("a") == "B" && @Int.0 < 0 then '
        "{ let @Pos = @Int.0; true } else { true }", "Int"), True),
])
def test_repro_a_value_no_input_makes_right_says_so(
    source: str, dead: bool,
) -> None:
    error = _error(source)
    assert error.error_code == "E505"
    assert ALWAYS.format("value") in error.description
    assert (NEVER_RUNS in error.description) == dead
    assert "delete the branch" in error.fix.lower()
    assert "orrect the value so that the predicate holds" in error.fix


def test_repro_a_component_no_input_makes_right_says_so() -> None:
    error = _error(NON_EMPTY + _one(
        'let @Option<NonEmpty> = Some(string_strip(" ")); true'))
    assert error.error_code == "E505"
    assert ALWAYS.format("value") in error.description


def test_repro_a_call_some_input_breaks_keeps_its_counterexample() -> None:
    error = _error(_one('string_from_char_code(@Nat.0)', "Nat", "String"))
    assert error.error_code == "E501"
    assert "may violate" in error.description
    assert "Counterexample" in error.description
    assert ALWAYS.format("call") not in error.description
    assert error.fix.startswith("Guard the call")
