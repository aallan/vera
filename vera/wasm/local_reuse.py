"""The locals a finished function declares, and which one holds each value.

``WasmContext.alloc_local`` gives every temporary a local of its own and
never hands an index out twice, so no emitter needs a rule about when a
local may be written again.  Left at that, a function declares as many
locals as it has temporaries, and the engine's memory follows locals times
branches (#2046).  :func:`finish_function` finishes the function: it reads
the body once, gives locals of one type whose values are never live together
one index, and checks the result before anything else sees it.

**The pass** (:func:`plan`).  A local is held from its first occurrence in
the text to its last.  WebAssembly's branches all go forward except the one
back to a ``loop``, so that is the whole of its life unless a loop carries
it: when a loop holds an occurrence and the first one stands before the
loop, the local is held to the loop's end.  A local first written inside a
loop is written again before it is read on every turn, because no read of an
unwritten local is allowed, so its value never crosses the back edge.  A
parameter keeps its index, and nothing else is ever put in it.

**The check** (:func:`check`), always on, is a second computation and not a
second reading of the first.  It runs the structured code forward, keeps for
each new local the old local that wrote it last, joins the states wherever
two paths meet, repeats a loop until its state stops changing, and refuses
the function unless every read of old local *v* finds *v*.  "Never written"
is a state like any other, and no read may find it: WebAssembly zeroes a
local at entry, and a reused one holds another value's leftover instead.

**The reader** (:func:`read`) is shared by the two, so a line it misread
would mislead both.  It refuses an instruction :data:`INSTRUCTIONS` does not
name, and what it read is held to a plain text search (:func:`searched`)
that shares neither its tokens nor its table: the same local references with
the same operands, and the same control instructions with the same labels, in
the same order, in the text it was given and again in the text that leaves.

Every failure is a :class:`LocalReuseRefusal`, reported as one ``[E699]``
and no module.  Nothing here moves, adds or removes an instruction: the
operand of a ``local.*`` is all that changes, so the shadow stack and every
root are what they were at every instruction.
"""

from __future__ import annotations

import enum
import functools
import heapq
import re
from bisect import bisect_right
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from typing import NamedTuple

from vera.skip import CodegenInvariantError


class LocalReuseRefusal(CodegenInvariantError):
    """The refusal of one function's code, *why* being what was found, and
    all that the ``[E699]`` says of it, whichever text it was found in."""

    rationale = (
        "The program is valid and this is a defect in the compiler.  It "
        "renumbers the locals of the code it generates and checks that every "
        "read still finds the value it was given; that check refused the "
        "code of this function, so no module is produced (#2046).")
    fix = (
        "Nothing in the program needs to change.  Please file a bug report "
        "with the program and this diagnostic at "
        "https://github.com/aallan/vera/issues")

    def __init__(self, why: str) -> None:
        super().__init__(
            f"the compiler's check of its own output refused it: {why}")


class Form(enum.Enum):
    """What follows an instruction's name, and what it does to control."""

    PLAIN = enum.auto()     # no operand
    OPERAND = enum.auto()   # one operand
    MEMORY = enum.auto()    # `offset=` and `align=`, each optional
    LOCAL = enum.auto()     # one local
    OPEN = enum.auto()      # an optional label and a block type
    TRY = enum.auto()       # the same, then catch clauses
    ELSE = enum.auto()
    END = enum.auto()
    BRANCH = enum.auto()    # one label; `br_if` goes on, `br` does not
    TABLE = enum.auto()     # one label or more
    CALL = enum.auto()      # may throw, else goes on
    THROW = enum.auto()     # throws, and does not go on
    LEAVE = enum.auto()     # leaves the function, or traps


def _instructions() -> dict[str, Form]:
    table = {
        "local.get": Form.LOCAL, "local.set": Form.LOCAL,
        "local.tee": Form.LOCAL,
        "block": Form.OPEN, "loop": Form.OPEN, "if": Form.OPEN,
        "try_table": Form.TRY, "else": Form.ELSE, "end": Form.END,
        "br": Form.BRANCH, "br_if": Form.BRANCH, "br_table": Form.TABLE,
        "call": Form.CALL, "call_indirect": Form.CALL,
        "throw": Form.THROW, "throw_ref": Form.THROW,
        "return": Form.LEAVE, "return_call": Form.LEAVE,
        "return_call_indirect": Form.LEAVE, "unreachable": Form.LEAVE,
        "global.get": Form.OPERAND, "global.set": Form.OPERAND,
        "nop": Form.PLAIN, "drop": Form.PLAIN, "select": Form.PLAIN,
        "memory.size": Form.PLAIN, "memory.grow": Form.PLAIN,
        "memory.copy": Form.PLAIN, "memory.fill": Form.PLAIN,
    }
    whole = ("add sub mul div_s div_u rem_s rem_u and or xor shl shr_s shr_u "
             "rotl rotr clz ctz popcnt eqz eq ne lt_s lt_u gt_s gt_u le_s "
             "le_u ge_s ge_u trunc_f64_s trunc_f64_u trunc_sat_f64_s "
             "trunc_sat_f64_u extend8_s extend16_s").split()
    plain = {
        "i32": [*whole, "wrap_i64"],
        "i64": [*whole, "extend_i32_s", "extend_i32_u", "extend32_s",
                "reinterpret_f64"],
        "f64": ("abs neg ceil floor trunc nearest sqrt add sub mul div min "
                "max copysign eq ne lt gt le ge convert_i32_s convert_i32_u "
                "convert_i64_s convert_i64_u reinterpret_i64").split(),
    }
    narrow = "load8_s load8_u load16_s load16_u store8 store16".split()
    memory = {
        "i32": ["load", "store", *narrow],
        "i64": ["load", "store", *narrow, "load32_s", "load32_u", "store32"],
        "f64": ["load", "store"],
    }
    for ty in ("i32", "i64", "f64"):
        table[f"{ty}.const"] = Form.OPERAND
        table.update({f"{ty}.{op}": Form.PLAIN for op in plain[ty]})
        table.update({f"{ty}.{op}": Form.MEMORY for op in memory[ty]})
    return table


#: Every instruction the reader knows.  ``tests/test_local_reuse_2046.py``
#: holds it to every instruction ``vera/codegen/`` and ``vera/wasm/`` spell.
INSTRUCTIONS: dict[str, Form] = _instructions()


class Step(NamedTuple):
    """One local reference or control instruction, as the reader read it."""

    word: str
    form: Form
    #: The index of a ``local.*``; -1 for a control instruction.
    local: int = -1
    #: A block's own label, a branch's targets, a throw's tag.
    names: tuple[str, ...] = ()
    #: A ``try_table``'s clauses: the tag (None catches every exception) and
    #: the label each goes to.
    catches: tuple[tuple[str | None, str], ...] = ()


# =====================================================================
# The reader
# =====================================================================

#: A comment, a parenthesis, a word, or a character no other part takes.
_TOKEN = re.compile(r"\(;.*?;\)|;;.*|[()]|[^\s();]+|\S")
_INDEX = re.compile(r"\d+")
_LABEL = re.compile(r"\$[^\s()]+|\d+")
_ANY = re.compile(r"[^()]+")


def _refuse(line: str, why: str) -> LocalReuseRefusal:
    return LocalReuseRefusal(
        f"the local-reuse reader cannot read '{line.strip()}': {why}")


class _Line:
    """The tokens of one line, taken from the left."""

    def __init__(self, line: str) -> None:
        self.line = line
        self.tokens = [t for t in _TOKEN.findall(line)
                       if not t.startswith(("(;", ";;"))]
        self.at = 0

    @property
    def next(self) -> str:
        """The next token, or the empty string at the line's end."""
        return self.tokens[self.at] if self.at < len(self.tokens) else ""

    def take(self, pattern: re.Pattern[str]) -> str:
        token = self.next
        if not pattern.fullmatch(token):
            raise _refuse(self.line, f"'{token}' where an operand stands")
        self.at += 1
        return token

    def group(self) -> list[str]:
        """The words of the parenthesised group that starts here.  No group
        code generation writes in a body holds another."""
        words = []
        self.at += 1
        while self.next not in ("", "(", ")"):
            words.append(self.next)
            self.at += 1
        if self.next != ")" or not words:
            raise _refuse(self.line, "an unreadable group")
        self.at += 1
        return words


@functools.lru_cache(maxsize=16384)
def _read_line(line: str) -> tuple[Step, ...]:
    """The local references and control instructions of one line, which may
    hold any number of instructions."""
    rest = _Line(line)
    steps: list[Step] = []
    while rest.next:
        word = rest.take(_TOKEN)
        form = INSTRUCTIONS.get(word)
        if form is None:
            raise _refuse(line, f"unknown instruction '{word}'")
        if form is Form.LOCAL:
            steps.append(Step(word, form, int(rest.take(_INDEX))))
        elif form is Form.OPERAND:
            rest.take(_ANY)
        elif form is Form.MEMORY:
            while rest.next.startswith(("offset=", "align=")):
                rest.at += 1
        elif form is not Form.PLAIN:
            steps.append(_control(word, form, rest))
    return tuple(steps)


def _control(word: str, form: Form, rest: _Line) -> Step:
    names: list[str] = []
    catches: list[tuple[str | None, str]] = []
    if form in (Form.OPEN, Form.TRY):
        if rest.next.startswith("$"):
            names.append(rest.take(_LABEL))
        while rest.next == "(":
            group = rest.group()
            if group[0] in ("param", "result"):
                continue
            if form is Form.TRY and len(group) == 3 \
                    and group[0] in ("catch", "catch_ref"):
                catches.append((group[1], group[2]))
            elif form is Form.TRY and len(group) == 2 \
                    and group[0] in ("catch_all", "catch_all_ref"):
                catches.append((None, group[1]))
            else:
                raise _refuse(rest.line, f"unknown clause '{group[0]}'")
    elif form is Form.BRANCH or word in ("call", "return_call", "throw"):
        names.append(rest.take(_LABEL))
    elif form is Form.TABLE:
        names.append(rest.take(_LABEL))
        while _LABEL.fullmatch(rest.next):
            names.append(rest.take(_LABEL))
    elif word in ("call_indirect", "return_call_indirect"):
        if rest.next.startswith("$"):
            rest.take(_LABEL)
        while rest.next == "(":
            if rest.group()[0] not in ("type", "param", "result"):
                raise _refuse(rest.line, "an unknown type use")
    return Step(word, form, names=tuple(names), catches=tuple(catches))


def read(text: str) -> list[Step]:
    """Every local reference and control instruction of *text*, in order."""
    return [step for line in text.split("\n") for step in _read_line(line)]


# =====================================================================
# The plain text search the reader is held to
# =====================================================================

#: A local reference with its operand, or a control instruction with the
#: label it opens, the labels it goes to or the tag it throws; and what each
#: clause of a ``try_table`` names, its tag and its label.  A symbol that
#: spells one (`$:local.get`) follows a `$`, never a space.
_PLAIN = re.compile(
    r"(?<![^\s(])(?:(?:local\.\w+|br|br_if|throw) \S+"
    r"|br_table(?: (?:\$[^\s()]+|\d+))+"
    r"|(?:block|loop|if|try_table)(?!\S)(?: \$[^\s()]+)?"
    r"|(?:else|end|try|call|return|rethrow|unreachable)(?!\S)"
    r"|(?:try|br|call|return|throw)_\w+)"
    r"|(?:(?<=\(catch )|(?<=\(catch_ref )|(?<=\(catch_all )"
    r"|(?<=\(catch_all_ref ))[^()]+")


def searched(text: str) -> list[str]:
    """What a plain search of *text* finds, knowing nothing of its shape."""
    return _PLAIN.findall(text)


def _spelled(step: Step, index: Mapping[int, int] | None) -> list[str]:
    """What :func:`searched` finds where *step* stands, a local under its
    number in *index* (its own where there is none)."""
    if step.form is Form.LOCAL:
        return [f"{step.word} "
                f"{step.local if index is None else index[step.local]}"]
    if step.form in (Form.CALL, Form.LEAVE):
        return [step.word]  # where it goes is no block of the function
    return [" ".join((step.word, *step.names)),
            *(label if tag is None else f"{tag} {label}"
              for tag, label in step.catches)]


def _hold(text: str, steps: Sequence[Step], index: Mapping[int, int] | None,
          where: str) -> None:
    """Refuse *steps* unless they are what :func:`searched` finds in *text*,
    each local under its number in *index*."""
    found = searched(text)
    expected = [word for step in steps for word in _spelled(step, index)]
    if found == expected:
        return
    at = next((i for i, (a, b) in enumerate(zip(found, expected)) if a != b),
              min(len(found), len(expected)))
    raise LocalReuseRefusal(
        f"the local-reuse reader and a plain search of {where} disagree at "
        f"instruction {at}: {len(expected)} read, {len(found)} found")


# =====================================================================
# The pass
# =====================================================================


def lifetimes(steps: Sequence[Step]) -> dict[int, tuple[int, int]]:
    """For each local, in the order they first occur, the first and the last
    step it is held across."""
    first: dict[int, int] = {}
    last: dict[int, int] = {}
    #: The outermost loop that holds the local's latest occurrence inside a
    #: loop and starts after its first one.  A later such loop ends later.
    carried: dict[int, int] = {}
    blocks: list[int] = []
    loops: list[int] = []
    loop_end: dict[int, int] = {}
    for at, step in enumerate(steps):
        if step.form is Form.LOCAL:
            start = first.setdefault(step.local, at)
            last[step.local] = at
            if loops and loops[-1] > start:
                carried[step.local] = loops[bisect_right(loops, start)]
        elif step.form in (Form.OPEN, Form.TRY):
            blocks.append(at)
            if step.word == "loop":
                loops.append(at)
        elif step.form is Form.END:
            if not blocks:
                raise LocalReuseRefusal(
                    "an `end` closes no block of its function")
            if steps[blocks.pop()].word == "loop":
                loop_end[loops.pop()] = at
    if blocks:
        raise LocalReuseRefusal("a block of the function has no `end`")
    return {v: (start, max(last[v], loop_end.get(carried.get(v, -1), -1)))
            for v, start in first.items()}


def plan(steps: Sequence[Step], n_params: int, types: Mapping[int, str],
         ) -> tuple[dict[int, int], list[str]]:
    """The new index of every local, and the types of the locals to declare
    after the parameters, which keep their own indices."""
    index = {p: p for p in range(n_params)}
    declared: list[str] = []
    busy: dict[str, list[tuple[int, int]]] = {}
    idle: dict[str, list[int]] = {}
    for v, (start, end) in lifetimes(steps).items():
        if v < n_params:
            continue
        if v not in types:
            raise LocalReuseRefusal(f"local {v} is used and not declared")
        held = busy.setdefault(types[v], [])
        free = idle.setdefault(types[v], [])
        while held and held[0][0] < start:
            heapq.heappush(free, heapq.heappop(held)[1])
        if free:
            new = heapq.heappop(free)
        else:
            new = n_params + len(declared)
            declared.append(types[v])
        index[v] = new
        heapq.heappush(held, (end, new))
    return index, declared


# =====================================================================
# The check
# =====================================================================

#: What a new local holds before any write, and after paths that disagree.
_UNWRITTEN, _MIXED = -1, -2


@dataclass
class _Frame:
    """An open block, while the check runs through it."""

    step: Step
    at: int
    #: Whether a path enters the block at all.
    live: bool
    #: What each new local changed since the block's entry held there.
    before: dict[int, int] = field(default_factory=dict)
    #: The join of the states that go to the block's end, as the new locals
    #: that differ from its entry; None while no path does.
    out: dict[int, int] | None = None
    #: Whether an `if` has met its `else`.
    both_arms: bool = False


class _Check:
    """One run of the check over a function.

    The state is one list, changed in place.  Each frame remembers what its
    block changed, so a join costs what the paths wrote and not the number
    of locals."""

    def __init__(self, steps: Sequence[Step], index: Mapping[int, int],
                 n_params: int, n_locals: int) -> None:
        self.steps = steps
        self.index = index
        #: For each new local, the old local that wrote it last.
        self.state = [*range(n_params), *([_UNWRITTEN] * n_locals)]
        self.live = True
        self.frames = [_Frame(Step("func", Form.OPEN), -1, True)]
        #: For each loop, the new locals its turns disagree on.  One once
        #: here stays, so a loop in a loop is not solved from the start again.
        self.mixed: dict[int, set[int]] = {}

    def _write(self, new: int, value: int) -> None:
        if self.state[new] != value:
            self.frames[-1].before.setdefault(new, self.state[new])
            self.state[new] = value

    def _target(self, label: str, depth: int) -> int:
        """The frame *label* names, seen from inside frame *depth*."""
        if label.startswith("$"):
            for at in range(depth, 0, -1):
                if self.frames[at].step.names == (label,):
                    return at
        elif int(label) <= depth:
            return depth - int(label)
        raise LocalReuseRefusal(f"a branch to no open block: '{label}'")

    def _branch(self, target: int) -> None:
        """Join the state here into what frame *target*'s label receives."""
        frame = self.frames[target]
        before: dict[int, int] = {}
        for inner in reversed(self.frames[target:]):
            before.update(inner.before)
        if frame.step.word == "loop":
            self.mixed.setdefault(frame.at, set()).update(
                new for new, was in before.items() if self.state[new] != was)
            return
        if frame.out is None:
            frame.out = {new: self.state[new] for new in before}
            return
        for new, was in before.items():
            if frame.out.get(new, was) != self.state[new]:
                frame.out[new] = _MIXED
        for new, value in frame.out.items():
            if new not in before and value != self.state[new]:
                frame.out[new] = _MIXED

    def _throw(self, tag: str | None) -> None:
        """Give the state here to every catch that an exception thrown here
        can reach: one of *tag*, or of any tag where that is None."""
        for depth in range(len(self.frames) - 1, 0, -1):
            for caught, label in self.frames[depth].step.catches:
                if caught is None or tag is None or caught == tag:
                    # A clause's label is read outside its `try_table`.
                    self._branch(self._target(label, depth - 1))
                if caught is None or caught == tag:
                    return

    def _open(self, at: int, step: Step) -> None:
        for new in self.mixed.get(at, ()):
            self._write(new, _MIXED)
        self.frames.append(_Frame(step, at, self.live))

    def _rewind(self, frame: _Frame) -> None:
        """Go back to the state *frame*'s block was entered with."""
        for new, was in frame.before.items():
            self.state[new] = was
        frame.before = {}

    def _else(self) -> None:
        frame = self.frames[-1]
        if frame.step.word != "if" or frame.both_arms:
            raise LocalReuseRefusal("an `else` that belongs to no `if`")
        if self.live:
            self._branch(len(self.frames) - 1)
        self._rewind(frame)
        self.live = frame.live
        frame.both_arms = True

    def _end(self, at: int) -> int:
        """The `end` at step *at*; returns the step to go on from."""
        frame = self.frames[-1]
        if frame.step.word == "loop":
            changed = any(frame.before.get(new, self.state[new]) != _MIXED
                          for new in self.mixed.get(frame.at, ()))
            if changed:
                self._rewind(frame)
                self.frames.pop()
                self.live = frame.live
                self._open(frame.at, frame.step)
                return frame.at + 1
            # The one way out of a loop but a branch is off its end.
            self.frames.pop()
            for new, was in frame.before.items():
                self.frames[-1].before.setdefault(new, was)
            return at + 1
        if self.live:
            self._branch(len(self.frames) - 1)
        self._rewind(frame)
        if frame.step.word == "if" and frame.live and not frame.both_arms:
            self._branch(len(self.frames) - 1)  # the arm that is not there
        self.frames.pop()
        self.live = frame.out is not None
        for new, value in (frame.out or {}).items():
            self._write(new, value)
        return at + 1

    def _local(self, step: Step) -> None:
        new = self.index[step.local]
        if step.word != "local.get":
            self._write(new, step.local)
            return
        held = self.state[new]
        if held != step.local:
            what = {_UNWRITTEN: "nothing written",
                    _MIXED: "a value that depends on the path"}.get(
                        held, f"the value of local {held}")
            raise LocalReuseRefusal(
                f"a read of local {step.local} finds {what} in the local "
                f"{new} it was given")

    def run(self) -> None:
        at = 0
        while at < len(self.steps):
            step = self.steps[at]
            form = step.form
            if form is Form.END:
                at = self._end(at)
                continue
            if form is Form.OPEN or form is Form.TRY:
                self._open(at, step)
            elif form is Form.ELSE:
                self._else()
            elif not self.live:
                pass
            elif form is Form.LOCAL:
                self._local(step)
            elif form is Form.CALL:
                self._throw(None)
            else:
                if form is Form.BRANCH or form is Form.TABLE:
                    for label in step.names:
                        self._branch(self._target(label, len(self.frames) - 1))
                elif form is Form.THROW:
                    self._throw(step.names[0] if step.names else None)
                self.live = step.word == "br_if"
            at += 1


def check(steps: Sequence[Step], index: Mapping[int, int], n_params: int,
          types: Mapping[int, str], declared: Sequence[str]) -> None:
    """Refuse the numbering unless every read finds the value it is of, in a
    local declared with that value's type."""
    for old, new in index.items():
        if old < n_params:
            kept = new == old
        else:
            kept = new >= n_params and types[old] == declared[new - n_params]
        if not kept:
            raise LocalReuseRefusal(
                f"local {old} was given local {new}, which is "
                "a parameter's or of another type")
    _Check(steps, index, n_params, len(declared)).run()


# =====================================================================
# Finishing a function
# =====================================================================

_REFERENCE = re.compile(r"(?<![^\s(])(local\.\w+ )(\d+)")


def finish_function(n_params: int, allocated: Sequence[tuple[str, str]],
                    body: Sequence[str]) -> list[str]:
    """The lines of a function after its header, indented under it: the
    locals it declares, then *body* with each value in the local the pass
    gave it.

    *allocated* is each local ``WasmContext`` handed out, as its name
    (``$l<index>``) and its type; the parameters are the *n_params* indices
    below them.  Raises :class:`LocalReuseRefusal` when the reader cannot
    read the body or the check refuses the numbering."""
    lines = "\n".join(body).split("\n")
    # An arm nested deep is mostly indentation, which nothing here reads.
    text = "\n".join([line.lstrip() for line in lines])
    steps = read(text)
    _hold(text, steps, None, "the function")
    types = {int(name.removeprefix("$l")): ty for name, ty in allocated}
    index, declared = plan(steps, n_params, types)
    check(steps, index, n_params, types, declared)
    finished = _REFERENCE.sub(lambda m: f"{m[1]}{index[int(m[2])]}", text)
    _hold(finished, steps, index, "the renumbered function")
    return [*(f"    (local $l{n_params + i} {ty})"
              for i, ty in enumerate(declared)),
            *(f"    {line[:len(line) - len(line.lstrip())]}{new}"
              for line, new in zip(lines, finished.split("\n"), strict=True)
              if new)]
