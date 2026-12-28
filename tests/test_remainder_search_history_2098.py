"""#2098: a search in a fresh context is a function of the query alone.

The search for a counterexample over a `Float64` remainder
(`vera.smt.refined_check`) runs in a new `z3.Context`, so that its rounds,
its verdict and the values it shows depend on the query and on nothing the
process did before.  `vera.smt.solver_in_fresh_context` made that context
with Z3's ``translate``, which also copies every data type the process ever
declared.  A process that had verified some hundreds of programs with data
types took another path through the same query, showed other values, and
could run out of rounds: a false `ensures` was an error in one process and a
Tier 3 warning in another.

The class is every query that crosses into a fresh context.  Two instruments
hold it.

1. `test_the_search_is_the_no_history_search`: every remainder program of
   `tests/test_refutation_stands_2013.py`, and one whose query holds
   constants Z3 named and numbered itself, times every history.  A cell
   compares the verdict, the number of solver checks each search took and
   the whole diagnostic, counterexample included, with a process that has no
   history.  Each history runs in its own interpreter, as in
   `tests/test_solver_history_1785.py`.
2. `test_a_query_is_carried_exactly`: `vera.crossing.Crossing` over every
   kind of term, compared with its source by a walk that shares no code with it
   (`_difference`).  A term it cannot build is refused, never dropped.
"""

from __future__ import annotations

import functools
import json
import subprocess
import sys
from collections.abc import Callable
from fractions import Fraction
from pathlib import Path
from typing import Any

import pytest
import z3

from tests import pipeline
from tests.test_refutation_stands_2013 import FLOAT_REM
from vera import smt
from vera.crossing import CannotCarry, Crossing
from vera.obligations.session import VerificationSession

pytestmark = pytest.mark.matrix(decides=["vera/smt.py", "vera/crossing.py"])

ROOT = Path(__file__).resolve().parent.parent

#: The issue's program.  Its first model is no counterexample, so its search
#: takes several rounds.
ZERO = """\
public fn f(@Float64, @Float64 -> @Float64)
  requires(@Float64.0 == 2.0)
  ensures(@Float64.result == 0.0)
  effects(pure)
{
  @Float64.1 % @Float64.0
}
"""

#: The binder's refinement is checked where it binds, so the query reads it as
#: a value Z3 names itself (`guarded!N`).  N counts every such name the process
#: asked for.
Z3_NAMED = """\
type Divisor = { @Float64 | @Float64.0 == 2.0 };

public fn f(@Option<Float64>, @Float64 -> @Float64)
  requires(true)
  ensures(@Float64.result == 0.0)
  effects(pure)
{
  match @Option<Float64>.0 {
    Some(@Divisor) -> @Float64.0 % @Divisor.0,
    None -> 0.0
  }
}
"""

PROGRAMS = {
    "issue": ZERO,
    "z3_named": Z3_NAMED,
    **{name: source for name, (_, _, source) in FLOAT_REM.items()},
}

# Run in a fresh interpreter: argv is HISTORY, and stdin the programs as one
# JSON object.  Prints, for each program, its obligations, its diagnostics
# whole, and the solver checks each remainder search took.
_DRIVER = r"""
import json, sys
import z3
from vera import smt
from vera.obligations.session import VerificationSession

history = sys.argv[1]
programs = json.load(sys.stdin)
check, search = z3.Solver.check, smt.refined_check
made, searches = [0], []


def counted(self, *a):
    made[0] += 1
    return check(self, *a)


def recorded(solver, result, *a, **kw):
    before = made[0]
    found = search(solver, result, *a, **kw)
    searches.append([made[0] - before, str(found[0])])
    return found


z3.Solver.check, smt.refined_check = counted, recorded


def nested(n):
    # Each data type holds the one before it.
    held = [z3.IntSort()]
    for i in range(n):
        made_here = z3.Datatype(f"N{i}")
        made_here.declare(f"E{i}")
        made_here.declare(f"F{i}", (f"v{i}", held[-1]))
        held.append(made_here.create())
    return held


def verified(n):
    # Programs that have nothing to do with a remainder, some with nested
    # data types of their own.
    session = VerificationSession()
    for name in ("closures", "factorial", "list_ops", "refinement_types"):
        path = f"examples/{name}.vera"
        session.verify_source(open(path, encoding="utf-8").read(), file=path)
    for k in range(n):
        lines = [f"private data B{k}x0 {{\n  E{k}x0,\n  F{k}x0(Int)\n}}\n"]
        lines += [
            f"private data B{k}x{i} {{\n  E{k}x{i},\n"
            f"  F{k}x{i}(B{k}x{i - 1})\n}}\n" for i in range(1, 5)]
        lines.append(
            f"public fn g{k}(@B{k}x4 -> @Int)\n  requires(true)\n"
            f"  ensures(@Int.result >= 0)\n  effects(pure)\n{{\n"
            f"  match @B{k}x4.0 {{\n    E{k}x4 -> 0,\n"
            f"    F{k}x4(@B{k}x3) -> 1\n  }}\n}}\n")
        out = session.verify_source("\n".join(lines), file="types.vera")
        assert [o.status for o in out.obligations] == ["verified"] * 2


kind, _, size = history.partition("-")
if kind == "nested":
    kept = nested(int(size))
elif kind == "verified":
    verified(int(size))
elif kind == "named":
    kept = [z3.FreshConst(z3.IntSort()) for _ in range(int(size))]
else:
    assert kind == "none"

shown = {}
for name, source in programs.items():
    searches.clear()
    out = VerificationSession().verify_source(source, file="c.vera")
    shown[name] = {
        "obligations": [[o.kind, o.status, o.error_code]
                        for o in out.obligations],
        "diagnostics": [[d.error_code, d.severity, d.description]
                        for d in out.diagnostics],
        "searches": list(searches),
    }
print(json.dumps(shown))
"""


def _shown(history: str, programs: dict[str, str]) -> dict[str, Any]:
    proc = subprocess.run(
        [sys.executable, "-c", _DRIVER, history], cwd=ROOT,
        input=json.dumps(programs), capture_output=True, text=True,
        encoding="utf-8", check=False)
    assert proc.returncode == 0, proc.stderr
    shown = json.loads(proc.stdout)
    assert isinstance(shown, dict)
    return shown


@functools.lru_cache(maxsize=None)
def _all_shown(history: str) -> dict[str, Any]:
    """What every program shows after *history*, in one process."""
    return _shown(history, PROGRAMS)


#: A history that loses the issue's refusal when the data types cross with
#: the query.
LOSES_THE_REFUSAL = "nested-400"


def test_repro_nested_data_types_do_not_lose_a_refusal() -> None:
    """The issue's program is refused in a process that has declared nested
    data types, by the search a process with no history makes."""
    alone = _shown("none", {"issue": ZERO})["issue"]
    after = _shown(LOSES_THE_REFUSAL, {"issue": ZERO})["issue"]
    assert after == alone
    assert [o[:2] for o in alone["obligations"]] == [
        ["requires", "verified"], ["ensures", "violated"]]
    assert [d[0] for d in alone["diagnostics"]] == ["E500"]


HISTORIES = ("nested-60", "nested-260", "nested-300", "nested-400",
             "nested-600", "verified-0", "verified-72", "named-900")


@pytest.mark.parametrize("history", HISTORIES)
@pytest.mark.parametrize("name", PROGRAMS)
def test_the_search_is_the_no_history_search(name: str, history: str) -> None:
    """The verdict, the checks of each search and the whole diagnostic are
    the ones a process with no history gives."""
    alone = _all_shown("none")[name]
    assert _all_shown(history)[name] == alone
    assert alone["searches"], alone
    assert "violated" in [status for _, status, _ in alone["obligations"]]


def test_a_search_of_several_rounds_is_among_the_programs() -> None:
    """The issue's first model is no counterexample, so its search is one a
    history could lead elsewhere."""
    [[checks, answer], *_] = _all_shown("none")["issue"]["searches"]
    assert checks > 0 and answer == "sat"


# =====================================================================
# The search's own question: the operands the solver met
# =====================================================================

def test_repro_an_input_the_search_meets_is_a_refusal() -> None:
    """A false claim whose search meets inputs that break it.  The solver
    guessed another remainder there, and the search asked only whether the
    guess was right, so it ran out of rounds."""
    source = ZERO.replace(
        "@Float64.0 == 2.0", "@Float64.0 == 3.0 && @Float64.1 >= 3.0").replace(
        "@Float64.result == 0.0", "@Float64.result + 3.0 == @Float64.1")
    out = VerificationSession().verify_source(source, file="c.vera")
    [row] = [o for o in out.obligations if o.kind == "ensures"]
    assert row.status == "violated", row.error_code
    assert [d.error_code for d in out.diagnostics] == ["E500"]


def _remainder_query(
    claim: Callable[[z3.FPRef, z3.FPRef, z3.FPRef], z3.BoolRef],
    *premises: Callable[[z3.FPRef, z3.FPRef], z3.BoolRef],
) -> tuple[z3.Solver, z3.FPRef, z3.FPRef]:
    """The question whether *claim* of `a`, `b` and `a % b` is false of some
    operands the *premises* allow."""
    a, b = z3.FP("a", z3.Float64()), z3.FP("b", z3.Float64())
    rem = z3.Function(smt.FLOAT_REM_SYMBOL, *[z3.Float64()] * 3)(a, b)
    term, fact = smt.float_rem_term(a, b, rem)
    solver = z3.Solver()
    solver.add(fact, z3.Not(claim(a, b, term)), *(p(a, b) for p in premises))
    return solver, a, b


def _exact_remainder(a: float, b: float) -> float:
    """Spec 4.4's remainder of finite operands, from exact rationals."""
    big = abs(Fraction(b))
    exact = Fraction(a) - (Fraction(a) // big) * big
    return float(exact)


def test_a_model_found_at_the_met_operands_is_true_of_the_operator() -> None:
    """The model returned breaks the claim with the operator's own value,
    worked out here from exact rationals."""
    solver, a, b = _remainder_query(
        lambda a, b, r: r == z3.FPVal(1.0, z3.Float64()),
        lambda a, b: z3.And(b >= 3.0, b <= 4.0, a >= 10.0, a <= 20.0))
    found, model = smt.refined_check(solver, solver.check())
    assert found == z3.sat and model is not None
    at_a, at_b = (smt._fp_float(model.eval(t)) for t in (a, b))
    assert 10.0 <= at_a <= 20.0 and 3.0 <= at_b <= 4.0
    [app] = smt.float_rem_apps(solver.assertions())
    read = smt._fp_float(model.eval(app))
    assert read == _exact_remainder(at_a, at_b) != 1.0


def _undecided_search() -> tuple[z3.Solver, z3.FPRef, z3.FPRef]:
    """The question whether `a % 2.0` is ever 1.5 for `a` from 4 to 7: it is
    at 5.5 alone."""
    one = z3.FPVal(1.5, z3.Float64())
    return _remainder_query(
        lambda a, b, r: r != one,
        lambda a, b: z3.And(b == z3.FPVal(2.0, b.sort()), a >= 4.0, a <= 7.0))


def test_a_question_at_one_point_is_a_premise_of_no_later_one() -> None:
    """The points are asked one by one: a point that contradicts the query
    leaves the solver as it was, the next is asked without it, and where none
    refutes the answer is `unknown`, never a proof."""
    solver, a, b = _undecided_search()
    [app] = smt.float_rem_apps(solver.assertions())
    held, scopes = len(solver.assertions()), solver.num_scopes()

    def point(at: float) -> list[smt._Met]:
        return [smt._Met(app, at, 2.0, True)]

    away = [point(5.0), point(6.0)]
    assert smt._model_at_a_met_point(solver, away) == (z3.unknown, None)
    assert (len(solver.assertions()), solver.num_scopes()) == (held, scopes)
    found, model = smt._model_at_a_met_point(solver, [*away, point(5.5)])
    assert found == z3.sat and model is not None
    assert smt._fp_float(model.eval(a)) == 5.5
    assert (len(solver.assertions()), solver.num_scopes()) == (held, scopes)


def test_a_question_at_a_point_holds_every_application() -> None:
    """A query of two applications is asked with the operands of both held,
    and with the value of each one the term reads.  `a % 2.0` and `b % 3.0`
    are both 1.0 at `a = 1.0` and `b = 7.0`, and at each other point here
    one of them is not."""
    a, b = z3.FP("a", z3.Float64()), z3.FP("b", z3.Float64())
    one, two, three = (z3.FPVal(v, z3.Float64()) for v in (1.0, 2.0, 3.0))
    rem = z3.Function(smt.FLOAT_REM_SYMBOL, *[z3.Float64()] * 3)
    of_a, of_b = rem(a, two), rem(b, three)
    r1, fact1 = smt.float_rem_term(a, two, of_a)
    r2, fact2 = smt.float_rem_term(b, three, of_b)
    solver = z3.Solver()
    solver.add(fact1, fact2, z3.Not(z3.Or(r1 != one, r2 != one)))

    def point(at_a: float, at_b: float) -> list[smt._Met]:
        # `a` is below its divisor, where the term is `a` itself.
        return [smt._Met(of_a, at_a, 2.0, False),
                smt._Met(of_b, at_b, 3.0, True)]

    for away in (point(1.0, 8.0), point(0.5, 7.0)):
        assert smt._model_at_a_met_point(solver, [away]) == (z3.unknown, None)
    found, model = smt._model_at_a_met_point(solver, [point(1.0, 7.0)])
    assert found == z3.sat and model is not None
    assert [smt._fp_float(model.eval(t)) for t in (a, b, r1, r2)] == [
        1.0, 7.0, _exact_remainder(1.0, 2.0), _exact_remainder(7.0, 3.0)]


def test_a_search_that_decides_asks_at_no_point(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The points are asked about only by a search that would answer
    `unknown`, so no answer it gave without them changes."""
    asked: list[Any] = []
    monkeypatch.setattr(
        smt, "_model_at_a_met_point",
        lambda solver, met: asked.append(met) or (z3.unknown, None))
    out = VerificationSession().verify_source(ZERO, file="c.vera")
    assert [o.status for o in out.obligations] == ["verified", "violated"]
    assert asked == []


# =====================================================================
# The crossing itself
# =====================================================================

FP = z3.Float64()
RM = z3.RNE()


def _data(name: str, *constructors: tuple[Any, ...]) -> z3.DatatypeSortRef:
    made = z3.Datatype(name)
    for c in constructors:
        made.declare(*c)
    return made.create()


def _integers() -> list[z3.ExprRef]:
    x, y = z3.Ints("@Int.0 @Int.1")
    r = z3.Real("r")
    return [x > -5, x * 3 + y <= -2**63, x / y == 2, x % y == 1, y > 2**70,
            z3.ToReal(x) / 3 >= z3.RealVal("-1/3"), r == z3.RealVal("-0.1"),
            z3.ToInt(r) == x, z3.Distinct(x, y, x + 1),
            z3.If(x > y, x, y) == -x]


def _booleans() -> list[z3.ExprRef]:
    p, q = z3.Bools("p q")
    return [z3.And(p, q, z3.BoolVal(True)), z3.Or(p), z3.Implies(p, q),
            z3.Xor(p, q), z3.Not(p), p == q, z3.BoolVal(False)]


def _floats() -> list[z3.ExprRef]:
    a, b = z3.FP("@Float64.0", FP), z3.FP("@Float64.1", FP)
    n = z3.BitVec("n", 64)
    values = [0.5, -0.1, 1e300, 5e-324, -5e-324, 2.2250738585072014e-308,
              2.225073858507201e-308, 1.7976931348623157e308, -7.25, 3.0]
    return [a == z3.FPVal(v, FP) for v in values] + [
        a == z3.fpNaN(FP), a == z3.fpPlusZero(FP), a == z3.fpMinusZero(FP),
        a == z3.fpPlusInfinity(FP), a == z3.fpMinusInfinity(FP),
        z3.fpIsNaN(b), z3.fpIsInf(b), z3.fpIsZero(b), z3.fpIsNegative(b),
        z3.fpAdd(z3.RTZ(), a, b) == z3.fpSub(z3.RNA(), a, b),
        z3.fpMul(z3.RTP(), a, b) == z3.fpDiv(z3.RTN(), a, b),
        z3.fpFMA(RM, a, b, a) == z3.fpSqrt(RM, a),
        z3.fpRem(a, b) == z3.fpNeg(a), z3.fpMin(a, b) == z3.fpMax(a, b),
        z3.fpRoundToIntegral(z3.RTZ(), a) == z3.fpAbs(a),
        z3.fpToReal(a) > z3.RealVal("1/3"), z3.fpEQ(a, b), z3.fpLEQ(a, b),
        z3.fpToIEEEBV(a) == z3.BitVecVal(-7, 64),
        z3.fpBVToFP(n, FP) == a, z3.fpToFP(RM, z3.Real("r"), FP) == a,
        z3.fpToFP(RM, a, z3.Float32()) == z3.FPVal(1e-45, z3.Float32()),
        z3.fpToSBV(z3.RTZ(), a, z3.BitVecSort(64)) == n]


def _strings() -> list[z3.ExprRef]:
    s, x = z3.String("@String.0"), z3.Int("x")
    quoted = z3.StringVal('a"b\\u{5c}n\n\t\\u{1F600}é\\u{5c}u{41}|; \\u{0}')
    return [s == quoted, s != z3.StringVal(""), z3.Length(s) > 2,
            z3.PrefixOf(z3.StringVal('""'), s), z3.Contains(s, quoted),
            z3.SubString(s, x, 1) == z3.IntToStr(x), z3.StrToCode(s) == 65,
            s[x] == s[0], z3.Concat(s, quoted) == s]


def _data_types() -> list[z3.ExprRef]:
    # `Some` and `None` are constructors of two sorts, and `List` is a sort
    # Z3's own SMT-LIB parser has: it ends the process where it meets one
    # with other constructors.
    ints = _data("Option<Int>", ("None",), ("Some", ("Some_0", z3.IntSort())))
    floats = _data("Option<Float64>", ("None",), ("Some", ("Some_0", FP)))
    items = z3.Datatype("List")
    items.declare("List$Nil")
    items.declare("List$Cons", ("head", ints), ("tail", items))
    items = items.create()
    left, right = z3.Datatype("Left"), z3.Datatype("Right")
    left.declare("L0")
    left.declare("L1", ("l", right))
    right.declare("R", ("r", left), ("s", z3.StringSort()))
    left, right = z3.CreateDatatypes(left, right)
    i, f = z3.Const("i", ints), z3.Const("f", floats)
    many, a = z3.Const("many", items), z3.Const("a", left)
    return [ints.is_Some(i), ints.Some_0(i) > -3,
            i != ints.constructor(0)(), f == floats.Some(z3.FPVal(0.5, FP)),
            f != floats.constructor(0)(), items.recognizer(1)(many),
            items.head(many) == i, items.tail(many) == items.constructor(0)(),
            left.is_L1(a), right.r(left.l(a)) == left.L0,
            z3.K(z3.IntSort(), i)[3] == i, z3.Distinct(i, ints.Some(1)),
            z3.If(z3.Bool("p"), i, ints.Some(2)) == i]


def _functions() -> list[z3.ExprRef]:
    # One name at two signatures, names SMT-LIB text reads as its own, and
    # names it has no spelling for.
    x, r = z3.Int("same"), z3.Real("r")
    array = z3.DeclareSort("Array_Int")
    a = z3.Const("@Array<Int>.0", array)
    ints, reals = z3.IntSort(), z3.RealSort()
    g, h = (z3.Function("g", s, z3.BoolSort()) for s in (ints, reals))
    store = z3.Const("store", z3.ArraySort(ints, ints))
    return [z3.Bool("same"), x > 1, g(x), h(r),
            z3.Function("abs", ints, ints)(x) == -9, z3.Int("and") > 1,
            z3.Int("a b") > 0, z3.Int("we|ird\\") > 1, z3.Int("é") > 1,
            z3.Function("array_length", array, ints)(a) >= 0,
            z3.Function(smt.FLOAT_REM_SYMBOL, FP, FP, FP)(
                z3.FP("p", FP), z3.FP("q", FP)) == z3.FPVal(1.0, FP),
            z3.Store(store, x, 2)[x] == store[0]]


def _quantifiers() -> list[z3.ExprRef]:
    x, y, z = z3.Ints("x y z")
    p = z3.Bool("p")
    at = z3.Function("index", z3.IntSort(), z3.IntSort(), z3.IntSort())
    # A free `x` under a binder that is also called `x`.
    shadowed = z3.substitute(z3.ForAll([x], at(z, x) > y), (y, x))
    return [z3.ForAll([x], z3.Implies(x >= 0, at(y, x) <= 50),
                      patterns=[at(y, x)], weight=3),
            z3.ForAll([x, y], z3.Or(p, at(x, y) > x),
                      patterns=[z3.MultiPattern(at(x, y), at(y, x))]),
            z3.Not(z3.ForAll([x], z3.Exists([y], at(x, y) == z))),
            shadowed, x > 1, z3.Lambda([x], x + z)[3] == 4]


def _simplified() -> list[z3.ExprRef]:
    return [z3.simplify(z3.And(*make())) for make in (
        _integers, _strings, _data_types, _functions, _quantifiers)]


QUERIES: dict[str, Callable[[], list[z3.ExprRef]]] = {
    "integers": _integers, "booleans": _booleans, "floats": _floats,
    "strings": _strings, "data_types": _data_types, "functions": _functions,
    "quantifiers": _quantifiers, "simplified": _simplified,
}


def _carried(terms: list[z3.ExprRef]) -> list[z3.ExprRef]:
    return Crossing(z3.main_ctx(), z3.Context()).there(terms)


def _difference(
    theirs: list[z3.ExprRef], ours: list[z3.ExprRef],
) -> str | None:
    """The first place two lists of terms differ, or None: their shape, every
    declaration with its sorts, every literal, and that no two sorts or
    declarations of the one are one of the other."""
    if len(theirs) != len(ours):
        return f"{len(theirs)} terms, {len(ours)} carried"
    # An id is given out again once its object is freed, so each is held.
    held: list[z3.AstRef] = []
    there: dict[tuple[str, int], int] = {}
    back: dict[tuple[str, int], int] = {}

    def paired(what: str, a: z3.AstRef, b: z3.AstRef) -> bool:
        held.extend((a, b))
        i, j = a.get_id(), b.get_id()
        return (there.setdefault((what, i), j) == j
                and back.setdefault((what, j), i) == i)

    def sorts(a: z3.SortRef, b: z3.SortRef) -> bool:
        new = ("sort", a.get_id()) not in there
        if (not paired("sort", a, b) or a.kind() != b.kind()
                or a.sexpr() != b.sexpr()):
            return False
        if new and a.kind() == z3.Z3_DATATYPE_SORT:
            return a.num_constructors() == b.num_constructors() and all(
                decls(a.constructor(i), b.constructor(i))
                and decls(a.recognizer(i), b.recognizer(i))
                and all(decls(a.accessor(i, j), b.accessor(i, j))
                        for j in range(a.constructor(i).arity()))
                for i in range(a.num_constructors()))
        return True

    def decls(a: z3.FuncDeclRef, b: z3.FuncDeclRef) -> bool:
        return (paired("decl", a, b) and a.name() == b.name()
                and a.kind() == b.kind() and a.arity() == b.arity()
                and sorts(a.range(), b.range())
                and all(sorts(a.domain(i), b.domain(i))
                        for i in range(a.arity())))

    seen: set[tuple[int, int]] = set()
    todo = list(zip(theirs, ours))
    while todo:
        a, b = todo.pop()
        if (a.get_id(), b.get_id()) in seen:
            continue
        seen.add((a.get_id(), b.get_id()))
        place = f"{a.sexpr()} / {b.sexpr()}"
        if a.sexpr() != b.sexpr():
            return place
        if z3.is_quantifier(a):
            if not (z3.is_quantifier(b) and a.is_lambda() == b.is_lambda()
                    and a.is_forall() == b.is_forall()
                    and a.weight() == b.weight()
                    and a.num_vars() == b.num_vars()
                    and a.num_patterns() == b.num_patterns()
                    and all(sorts(a.var_sort(i), b.var_sort(i))
                            for i in range(a.num_vars()))):
                return place
            todo.append((a.body(), b.body()))
            for i in range(a.num_patterns()):
                left, right = a.pattern(i).children(), b.pattern(i).children()
                if len(left) != len(right):
                    return place
                todo.extend(zip(left, right))
        elif z3.is_var(a):
            if not (z3.is_var(b) and sorts(a.sort(), b.sort())
                    and z3.get_var_index(a) == z3.get_var_index(b)):
                return place
        else:
            if not (z3.is_app(b) and a.num_args() == b.num_args()
                    and decls(a.decl(), b.decl())):
                return place
            todo.extend(zip(a.children(), b.children()))
    return None


@pytest.mark.parametrize("name", QUERIES)
def test_a_query_is_carried_exactly(name: str) -> None:
    query = QUERIES[name]()
    ctx = z3.Context()
    crossing = Crossing(z3.main_ctx(), ctx)
    carried = crossing.there(query)
    assert all(term.ctx == ctx for term in carried)
    assert _difference(query, carried) is None
    # And back again: the very terms.
    assert all(a.eq(b) for a, b in zip(query, crossing.back(carried)))


def test_every_kind_of_term_crosses_in_one_query() -> None:
    """The queries together: a name one of them uses is another's too."""
    query = [term for name in QUERIES for term in QUERIES[name]()]
    assert _difference(query, _carried(query)) is None


def test_repro_a_name_z3_numbered_is_numbered_by_the_query() -> None:
    """The number in a name Z3 made counts the names the process asked for.
    Two queries that differ in it alone are one query there, and two names of
    one query stay two, a constant declared by such a name included."""
    def query(names: int) -> list[z3.ExprRef]:
        for _ in range(names):
            z3.FreshConst(z3.IntSort())
        a, b = (z3.FreshConst(z3.IntSort(), "guarded") for _ in range(2))
        # A number no process reaches, so neither is a name made above.
        zero, real = z3.Int("guarded!999999999"), z3.Real("guarded!999999999")
        return [b > a, a > 3, zero < b, real > 0.5,
                z3.ForAll([a], z3.Function("p", z3.IntSort(), z3.BoolSort())(a))]

    asked = [query(names) for names in (0, 7)]
    assert asked[0][0].sexpr() != asked[1][0].sexpr()
    carried = [_carried(terms) for terms in asked]
    first, second = ([t.sexpr() for t in terms] for terms in carried)
    assert first == second
    ((b, a), zero, real) = (
        carried[0][0].children(), carried[0][2].arg(0), carried[0][3].arg(0))
    assert carried[0][1].arg(0).eq(a) and carried[0][2].arg(1).eq(b)
    held = [x.decl() for x in (a, b, zero, real)]
    assert len({d.get_id() for d in held}) == 4
    # Back again each constant is the one it was.  A binder's name says
    # nothing of the term, and stays as it is there.
    crossing = Crossing(z3.main_ctx(), z3.Context())
    constants = asked[1][:4]
    assert all(t.eq(back) for t, back in zip(
        constants, crossing.back(crossing.there(constants)), strict=True))


def test_the_comparison_sees_a_difference() -> None:
    """`_difference` is no yes-man: a dropped assertion, another order,
    another rounding mode, and one constant for two are each reported."""
    a, b = z3.FP("a", FP), z3.FP("b", FP)
    one, two = z3.fpAdd(RM, a, b) == a, z3.fpAdd(z3.RTZ(), a, b) == a
    assert _difference([one, two], [one, two]) is None
    assert _difference([one, two], [one]) is not None
    assert _difference([one, two], [two, one]) is not None
    assert _difference([one], [two]) is not None
    x, y = z3.Int("x"), z3.Real("x")
    assert _difference([x == x, y == y], [x == x, x == x]) is not None


def test_repro_no_assertion_is_dropped_in_the_crossing() -> None:
    """Every assertion of a contradiction is needed for it: the fresh solver
    refutes the whole, and is satisfied by the whole less any one."""
    x, y = z3.Ints("x y")
    r = z3.FP("r", FP)
    core = [x > 3, y == x + 1, z3.Implies(y > 4, z3.fpIsNaN(r)),
            z3.fpLT(r, z3.FPVal(1.0, FP))]
    for left_out in (None, *range(len(core))):
        solver = z3.Solver()
        solver.add(*(c for i, c in enumerate(core) if i != left_out))
        fresh = smt.solver_in_fresh_context(solver, 60_000)
        assert len(fresh.assertions()) == len(solver.assertions())
        assert fresh.check() == (z3.unsat if left_out is None else z3.sat)


def test_a_model_found_there_is_read_back_here() -> None:
    """A model of the carried query, brought back, gives the source's own
    terms their values, a function of an opaque sort's included."""
    others = [z3.DeclareSort(f"Opaque_{i}") for i in range(3)]
    array = z3.DeclareSort("Array_Int")
    length = z3.Function("array_length", array, z3.IntSort())
    at = z3.Function("index", array, z3.IntSort(), z3.IntSort())
    data = _data("Option<Int>", ("None",), ("Some", ("Some_0", z3.IntSort())))
    # Z3 numbers the opaque sorts of a context, and the number is part of the
    # sort: `Array_Int` is not the first one here, and is the first one there.
    a, d = z3.Const("a", array), z3.Const("d", data)
    b, named = z3.Const("b", array), z3.FreshConst(z3.IntSort(), "shadow")
    solver = z3.Solver()
    solver.add(length(a) == 7, length(b) == 3, at(a, 1) == 9, named == 41,
               data.is_Some(d), data.Some_0(d) == named + 1)
    fresh = smt.solver_in_fresh_context(solver, 60_000)
    assert fresh.check() == z3.sat
    model = fresh.model_here(fresh.model())

    def read(term: z3.ExprRef) -> z3.ExprRef:
        value = model.evaluate(term, model_completion=True)
        assert value.ctx == z3.main_ctx() and value.sort().eq(term.sort())
        return value

    assert [read(t).as_long() for t in (length(a), named, data.Some_0(d),
                                        at(a, z3.IntVal(1)))] == [7, 41, 42, 9]
    assert read(d).eq(data.Some(42))
    # Two elements of the opaque sort, each read back as the one it is.
    one, two = read(a), read(b)
    assert not one.eq(two)
    assert [read(length(v)).as_long() for v in (one, two)] == [7, 3]
    assert {c.name() for c in model.decls()} >= {
        "a", "b", "d", named.decl().name(), "array_length", "index"}
    # A term the query never held: read with a value the solver leaves free.
    assert z3.is_int_value(read(z3.Int("unread") + 1))
    assert len(others) == 3


def _recursive() -> z3.ExprRef:
    f = z3.RecFunction("rec_2098", z3.IntSort(), z3.IntSort())
    x = z3.Int("x")
    z3.RecAddDefinition(f, x, z3.If(x <= 0, 0, f(x - 1)))
    return f(x) == 0


def _two_argument_array() -> z3.ExprRef:
    i = z3.IntSort()
    return z3.Const("two", z3.ArraySort(i, i, i))[1, 2] == 3


def _sequence_of_data() -> z3.ExprRef:
    data = _data("Option<Int>", ("None",), ("Some", ("Some_0", z3.IntSort())))
    return z3.Length(z3.Const("seq", z3.SeqSort(data))) == 0


@pytest.mark.parametrize(
    "make", [_recursive, _two_argument_array, _sequence_of_data])
def test_a_term_that_cannot_be_built_is_refused(
    make: Callable[[], z3.ExprRef],
) -> None:
    """No solver comes back that holds the other assertions alone."""
    solver = z3.Solver()
    solver.add(z3.Int("x") > 1, make())
    with pytest.raises(z3.Z3Exception):
        smt.solver_in_fresh_context(solver, 60_000)


def test_a_value_is_never_taken_for_a_constant_of_its_name() -> None:
    """A model names an opaque sort's elements `Array_Int!val!0` and on.  A
    constant the query declares by that name is another thing, so the element
    is refused and not read as the constant."""
    array = z3.DeclareSort("Array_Int")
    length = z3.Function("array_length", array, z3.IntSort())
    named = [z3.Const(f"Array_Int!val!{i}", array) for i in range(2)]
    solver = z3.Solver()
    solver.add(length(named[0]) == 7, length(named[1]) == 3)
    fresh = smt.solver_in_fresh_context(solver, 60_000)
    assert fresh.check() == z3.sat
    model = fresh.model_here(fresh.model())
    assert model.evaluate(length(named[0])).as_long() == 7
    for constant in named:
        with pytest.raises(CannotCarry):
            model.evaluate(constant)


def test_two_declarations_never_become_one() -> None:
    """An operator read back as another is refused, not used."""
    x = z3.Int("x")
    real = z3.parse_smt2_string

    def misread(text: str, **kw: Any) -> Any:
        return real(text.replace("(<= ", "(>= "), **kw)

    with pytest.MonkeyPatch.context() as mp:
        mp.setattr(z3, "parse_smt2_string", misread)
        with pytest.raises(CannotCarry):
            _carried([x <= 1])
        with pytest.raises(CannotCarry):
            _carried([x <= 1, x >= 1])


def _refuses(self: Crossing, terms: Any) -> list[z3.ExprRef]:
    raise CannotCarry("refused by the test")


def test_a_remainder_query_that_cannot_cross_is_undecided(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The safe answer: Tier 3 (E522), checked at run time, never a proof
    and never a search in the shared context, whose answer would be the
    process's."""
    monkeypatch.setattr(Crossing, "there", _refuses)
    searched: list[z3.Solver] = []
    real = smt.refined_check

    def recorded(solver: z3.Solver, *a: Any, **kw: Any) -> Any:
        searched.append(solver)
        return real(solver, *a, **kw)

    monkeypatch.setattr(smt, "refined_check", recorded)
    out = VerificationSession().verify_source(ZERO, file="c.vera")
    [row] = [o for o in out.obligations if o.kind == "ensures"]
    assert (row.status, row.error_code) == ("tier3", "E522")
    assert searched == []


def test_the_tester_does_not_search_what_cannot_cross(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """`vera test` runs no trial on an input it could not search for, and
    does not fail."""
    monkeypatch.setattr(Crossing, "there", _refuses)
    source = ("public fn f(@Int -> @Int)\n  requires(@Int.0 > 3)\n"
              "  ensures(@Int.result > 3)\n  effects(pure)\n"
              "{\n  @Int.0\n}\n")
    result = pipeline.contract_test(source, distrust=True).result
    [found] = result.functions
    assert found.trials_run == 0
    assert "inconclusive" in found.reason
