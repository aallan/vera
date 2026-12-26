"""Shared helpers and data classes for the WASM translation layer.

Contains WasmSlotEnv, StringPool, and module-level helper functions
used by multiple wasm submodules.  Kept separate to avoid circular
imports between context.py and the mixin modules.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable
from dataclasses import dataclass, field

from vera import ast
from vera.envflags import flag_enabled
from vera.skip import CodegenInvariantError
from vera.types import (
    Type,
    wasm_representation,
)

# #705: Vera type names that compile to ``i32`` WASM type but are
# inline values (not heap pointers).  Bindings of these types — at
# match arms, let statements, and let-destruct field extractions —
# do NOT need to be shadow-pushed onto the GC stack, because
# reclaiming an inline value is a no-op (the value isn't a pointer
# to anything).
#
# Hoisted to ``helpers.py`` so ``data.py`` and ``context.py`` share
# the same authoritative set — previously duplicated in both files
# with cross-referencing comments, which would silently drift if
# someone added a new inline-i32 type (e.g. a hypothetical ``Char``
# primitive) to one but not the other.
_INLINE_I32_TYPES = frozenset({"Bool", "Byte", "Unit"})


def type_implicit_range(
    predicate: ast.Expr, base: ast.TypeExpr,
    built: Callable[[ast.Expr, Type], ast.Expr],
) -> ast.Expr:
    """*predicate*, a refinement guard's predicate as
    :func:`vera.naming.refinement_binder_parts` returns it, with the types of
    the nodes it built around the written one recorded through *built*
    (#1525): a `Nat` or `Byte` base's implicit range (`@Base.0 >= 0`, and
    `@Base.0 <= 255` for a `Byte`) conjoined to it, whose binder references
    and literals are of the base type and whose comparisons and
    conjunctions are `Bool`.  A built node is one with no identity; the
    written predicate's nodes are the checker's, typed where they were
    checked.  *base* is the alias-chased base the parts name."""
    from vera.types import BOOL, BYTE, NAT

    name = base.name if isinstance(base, ast.NamedType) else ""
    base_ty = {"Nat": NAT, "Byte": BYTE}.get(name)
    stack: list[ast.Expr] = [predicate]
    while stack:
        node = stack.pop()
        if node.node_id is not None:
            continue
        if isinstance(node, ast.BinaryExpr):
            built(node, BOOL)
            stack.extend((node.left, node.right))
        elif isinstance(node, (ast.SlotRef, ast.IntLit)) and base_ty is not None:
            built(node, base_ty)
    return predicate


# =====================================================================
# Slot environment — De Bruijn → WASM local mapping
# =====================================================================

@dataclass
class WasmSlotEnv:
    """Maps Vera typed De Bruijn indices to WASM local indices.

    Mirrors SlotEnv in smt.py.  Maintains a stack per type name.
    Index 0 = most recent binding (last element in the list),
    matching De Bruijn convention.
    """

    _stacks: dict[str, list[int]] = field(default_factory=dict)
    #: The checked type of each bound local, by the local (#1525): what a
    #: binding's width and GC-root-ness are read off, its slot name being
    #: the type's spelling, which a parameterised alias's has no width for.
    _types: dict[int, Type] = field(default_factory=dict)

    def resolve(self, type_name: str, index: int) -> int | None:
        """Look up @Type.index → WASM local index."""
        stack = self._stacks.get(type_name, [])
        pos = len(stack) - 1 - index
        if 0 <= pos < len(stack):
            return stack[pos]
        return None

    def push(self, type_name: str, local_idx: int,
             ty: Type | None = None) -> WasmSlotEnv:
        """Return a new environment with *local_idx* pushed for *type_name*,
        holding a value of the checked type *ty*."""
        new_stacks = {k: list(v) for k, v in self._stacks.items()}
        new_stacks.setdefault(type_name, []).append(local_idx)
        types = self._types
        if ty is not None:
            types = {**types, local_idx: ty}
        return WasmSlotEnv(new_stacks, types)

    def type_at(self, local_idx: int) -> Type | None:
        """The checked type of the value bound at *local_idx*, or ``None``
        for a binding pushed with none."""
        return self._types.get(local_idx)

    def bindings_added_since(
        self, older: WasmSlotEnv
    ) -> list[tuple[str, int]]:
        """The ``(type_name, local_idx)`` bindings this env has and *older*
        does not, in binding order.

        The statement-scoped GC rooting (#1371) asks exactly this question:
        a statement reclaims every shadow root its lowering made and then
        re-roots what it BOUND, and what it bound is the environment delta.
        Reading the delta is what lets one rule serve `let`, pair-`let` and
        `let`-destructure alike, instead of each producer remembering to
        root its own binding and each then having to remember not to.

        A binding only ever appends to its type's stack, so the delta is
        the tail of each stack past the older env's length.
        """
        added: list[tuple[str, int]] = []
        for type_name, stack in self._stacks.items():
            previous = len(older._stacks.get(type_name, ()))
            added.extend((type_name, idx) for idx in stack[previous:])
        return added


# =====================================================================
# The two names one State cell answers to (#1218)
# =====================================================================

@dataclass(frozen=True)
class CellNames:
    """A State cell's IDENTITY and its REPRESENTATION, carried together.

    *family* is :func:`vera.naming.family_name` — what the checker's cell
    type renders to, what the host symbol is mangled from, and the ONLY
    thing two cells are ever compared on.  *base* is
    :func:`vera.naming.family_base_name` — the same type with its
    refinements stripped, which decides the WASM value type, pointer-ness,
    and which #1203 write guard applies.

    They differ exactly when the cell type is refined (#1218): `State<Pos>`,
    `State<Neg>` and `State<Int>` are three cells that are all i64.  Before
    #1218 one string did both jobs, so making it discriminate the predicate
    would have silently switched off every decision keyed on `"Nat"` /
    `"Int"` / `"Byte"` / `"Bool"` / `"String"` — the guards would stop being
    emitted while the verifier went on recording them as `tier3_runtime`.

    Recorded per OP NAME in ``WasmContext._effect_op_cells``, in lock-step
    with ``_effect_ops``, so a `get`/`put` call site can ask what cell it
    dispatches to WITHOUT parsing the mangled import name back out of its
    own dispatch target.  That parse was a second, independent derivation of
    the family — the seam #1233's round-5 review found re-mangling an
    already-mangled name at — and it is gone: one canonical family is
    threaded to both consumers.

    *type_expr* is the cell type as it was WRITTEN, carried for the one
    question neither name can answer: a refined cell's PREDICATE (#1268).
    ``family`` renders it and ``base`` strips it, but the #1268 payload guard
    has to LOWER it, so the guard reads the type expression its producer
    already held rather than parsing a predicate back out of a mangled family
    — the second-derivation trap #1218/#1233 closed everywhere else.  Excluded
    from equality (``compare=False``): a cell's identity is its family, and a
    ``TypeExpr`` carries source spans, so comparing it would make two cells of
    one family differ by where each was written.
    """

    family: str
    base: str
    type_expr: ast.TypeExpr | None = field(default=None, compare=False)


# =====================================================================
# State handler clause registry entry (#976 / #1211)
# =====================================================================

@dataclass(frozen=True)
class StateClauseEntry:
    """One ``handle[State<T>]`` clause, plus the scope it compiles in.

    Registered per op name by ``_translate_handle_state`` and consumed by
    ``_translate_state_clause_op``, which inlines the clause body at each
    get/put call site in the handled body (#976 intrinsic-hybrid semantics).

    Everything after ``put_import`` is the handler-DECLARATION scope — the
    context that existed at the ``handle`` expression, before this handler
    installed its own bindings and op registries.  The checker checks clause
    bodies THERE (§7.5.2): a clause is not part of the body it refines, so
    both an outer slot reference and a bare ``get``/``put`` in a clause body
    resolve against the enclosing context, not against this handler.  Keeping
    the whole declaration-time scope in one record is what stops the two
    halves drifting — ``decl_env`` alone was threaded first (#1202) and the
    op registries were left at the innermost handler's, so a bare op in a
    nested handler's clause body wrote the WRONG CELL (#1211).

    Fields (each has a consumer — the tuple this replaced also carried the
    effect argument's alias-opaque source spelling, which nothing unpacking
    it ever read):
        clause: the ``HandlerClause`` to inline.
        family: the resolved cell family — the cell's IDENTITY, so import
            naming and every comparison against another cell (#1218).
        family_type_expr: the cell's DECLARED type expression, refinement
            intact (#1439).  `family_base` deliberately strips it, because
            every #1203 decision is a width; the §2.6.5 predicate guard is
            the one consumer that needs the predicate itself, and no
            derived name can reconstruct it.
        family_base: the same family with its refinements stripped — the
            cell's REPRESENTATION, so WASM value type, pointer-ness, and
            which #1203 write guard applies.  Both are carried because a
            refined cell needs both and they differ: `State<Pos>` is its own
            cell (identity) and is an i64 taking the plain `Int` guards
            (representation).
        state_slot_name: the state annotation's slot name; ``None`` for a
            stateless handler, which binds no state slot in the checker.
        decl_env: the declaration scope's slot environment.
        get_import / put_import: this handler's own host-cell imports — the
            intrinsic read/store the clause refines, not a declaration-time
            value.
        decl_effect_ops / decl_effect_op_cells:
            the two op registries as they stood at the declaration.
        decl_state_clause_ops: the clause registry as it stood at the
            declaration — the ENCLOSING handlers' clauses, never this
            handler's own, so re-entering an op from inside a clause body
            walks strictly outwards and terminates.
        decl_addressable_from: how many host cells were pushed at the
            declaration — the index into ``_pushed_cell_families`` from which
            this clause body's cells are SHADOWS.  A bare op in the clause
            body resolves into the declaration scope, but the host intrinsics
            address only the innermost cell of a family, so an op whose family
            appears at or after this index cannot reach its cell (#1233).
    """

    clause: ast.HandlerClause
    family: str
    family_base: str
    state_slot_name: str | None
    decl_env: WasmSlotEnv
    get_import: str
    put_import: str
    decl_effect_ops: dict[str, tuple[str, bool]]
    decl_effect_op_cells: dict[str, CellNames]
    decl_state_clause_ops: dict[str, "StateClauseEntry"]
    decl_addressable_from: int
    family_type_expr: ast.TypeExpr | None = None


# =====================================================================
# String pool — deduplicated string constants
# =====================================================================

@dataclass
class StringPool:
    """Manages string literal constants in the WASM data section.

    Deduplicates identical strings and tracks their offsets in
    linear memory.
    """

    _strings: dict[str, tuple[int, int]] = field(default_factory=dict)
    _offset: int = 0
    _named: dict[str, int] = field(default_factory=dict)

    def intern(self, value: str) -> tuple[int, int]:
        """Return (offset, length) for a string, deduplicating."""
        if value in self._strings:
            return self._strings[value]
        encoded = value.encode("utf-8")
        entry = (self._offset, len(encoded))
        self._strings[value] = entry
        self._offset += len(encoded)
        return entry

    def reserve(self, size: int) -> int:
        """Offset of *size* zero bytes in the data region that no interned
        string shares — scratch a module may write at run time (#1479: the
        message an entry point's exception boundary builds).  Never emitted
        as a data segment; linear memory starts zeroed."""
        offset = self._offset
        self._offset += size
        return offset

    def reserve_once(self, name: str, size: int) -> int:
        """:meth:`reserve`, once per module for *name*: every caller naming
        it is given the same region (a generated function's working memory,
        whose text is emitted once and must name one address, #1869)."""
        if name not in self._named:
            self._named[name] = self.reserve(size)
        return self._named[name]

    def entries(self) -> list[tuple[str, int, int]]:
        """Return all (value, offset, length) sorted by offset."""
        return [
            (value, offset, length)
            for value, (offset, length) in sorted(
                self._strings.items(), key=lambda x: x[1][0]
            )
        ]

    def has_strings(self) -> bool:
        """Whether any strings have been interned."""
        return len(self._strings) > 0

    @property
    def heap_offset(self) -> int:
        """First byte after all string data — heap starts here."""
        return self._offset


# =====================================================================
# Alignment helper
# =====================================================================

def _align_up(offset: int, align: int) -> int:
    """Round *offset* up to the next multiple of *align*."""
    return (offset + align - 1) & ~(align - 1)


# =====================================================================
# The heap-field layout, and the locals one value occupies (#1466)
# =====================================================================

#: Bytes one value of each WASM representation occupies in a heap field, and
#: the alignment it is stored at.  THE layout: `_translate_constructor_call`
#: builds it, the destructure and the boundary-guard decomposition walk it,
#: and each used to carry its own copy of these two dicts — three statements
#: of one fact, which is the shape of defect this module exists to remove.
#:
#: A ``"unit"`` field is zero-size: it neither aligns nor advances the offset,
#: which is how construction, extraction and the guard decomposition all skip
#: an erased component.
FIELD_SIZES: dict[str, int] = {
    "i32": 4, "i64": 8, "f64": 8, "i32_pair": 8, "unit": 0,
}
FIELD_ALIGNS: dict[str, int] = {
    "i32": 4, "i64": 8, "f64": 8, "i32_pair": 4, "unit": 1,
}

#: Where a pair's LENGTH sits, relative to its pointer — in a heap field, and
#: (as a local INDEX offset) in the slot environment.  The two are the same
#: number by coincidence of width, and they are different facts; naming it
#: once keeps the guard's load and the slot's read in step.
PAIR_LEN_FIELD_OFFSET = 4
PAIR_LEN_LOCAL_OFFSET = 1


def constructed_size(fields_end: int) -> int:
    """The bytes a constructed object takes whose last field ends at
    *fields_end*: rounded up to eight, and never less than eight."""
    return ((fields_end + 7) & ~7) if fields_end > 0 else 8


def field_layout(offset: int, wt: str) -> tuple[int, int]:
    """``(this field's offset, the next field's running offset)`` for *wt*.

    The one statement of the constructor layout's advance rule: align up,
    take the slot, advance by the representation's size.  An unrecognised
    representation is given the widest size and alignment, exactly as the
    three hand-written copies did, so an unknown component cannot silently
    share a slot with its neighbour.
    """
    aligned = _align_up(offset, FIELD_ALIGNS.get(wt, 8))
    return aligned, aligned + FIELD_SIZES.get(wt, 8)


@dataclass(frozen=True)
class SlotValueBinding:
    """The locals ONE value occupies, and the local its slot binds (#1466).

    A value's WASM representation is not one local for every base.  A scalar
    is one local of its own width; a `String` or an `Array<T>` is a
    ``(ptr, len)`` PAIR in two CONSECUTIVE i32 locals, of which the slot
    environment holds only the pointer — `_translate_slot_ref` reads the
    length from ``ptr + 1`` — and a `Map`, `Set`, ADT or `Tuple` handle is a
    single i32.

    Everything that materialises a value for a slot to bind states that
    layout, and before #1466 each stated it separately: the boundary guard's
    tuple decomposition allocated ONE local for a pair component and bound
    it, so the predicate read the pointer and whatever local followed it, and
    a `{ @String | string_length(@String.0) > 0 }` component refused `"x"`.
    """

    #: The local the slot environment binds — the value's first local.
    slot_local: int
    #: Every local the value occupies, in representation order.
    locals: tuple[int, ...]
    #: Instructions that fill those locals from the value's source.
    load: tuple[str, ...]
    #: What to emit AFTER the checks when the value was teed rather than
    #: consumed (:func:`bind_slot_value_from_stack` with *keep_on_stack*):
    #: the halves the tee could not leave behind.  Empty otherwise.
    tail: tuple[str, ...] = ()

    @property
    def push(self) -> list[str]:
        """Instructions putting the value back on the operand stack."""
        return [f"local.get {idx}" for idx in self.locals]


def slot_value_locals(alloc_local: Callable[[str], int], wt: str) -> tuple[int, ...]:
    """The local(s) one value of representation *wt* occupies.

    A pair's two locals MUST be consecutive, because that adjacency is what
    the slot environment reads a length through.  Both allocations come from
    the one monotonic counter, so they are — and the check is an explicit
    ``raise`` rather than an ``assert`` so it survives ``python -O``
    (ruff S101).
    """
    if wt == "i32_pair":
        ptr = alloc_local("i32")
        length = alloc_local("i32")
        if length != ptr + PAIR_LEN_LOCAL_OFFSET:  # pragma: no cover
            raise CodegenInvariantError(
                f"a pair's locals must be consecutive: ptr={ptr} "
                f"len={length}", None,
            )
        return (ptr, length)
    return (alloc_local(wt),)


def bind_slot_value_from_field(
    alloc_local: Callable[[str], int], wt: str, base_local: int, offset: int,
) -> SlotValueBinding:
    """Materialise a HEAP FIELD's value into the locals its slot binds.

    *base_local* holds the pointer to the object, *offset* the field's own
    offset within it — the layout :func:`field_layout` computes and
    ``_translate_constructor_call`` builds.  A pair field is two i32 words,
    the pointer at *offset* and the length at
    *offset* + :data:`PAIR_LEN_FIELD_OFFSET`; every other representation is
    one load at its own width.
    """
    locals_ = slot_value_locals(alloc_local, wt)
    load: list[str] = []
    if wt == "i32_pair":
        for index, local_idx in enumerate(locals_):
            load.extend([
                f"local.get {base_local}",
                f"i32.load offset={offset + index * PAIR_LEN_FIELD_OFFSET}",
                f"local.set {local_idx}",
            ])
    else:
        load.extend([
            f"local.get {base_local}",
            f"{wt}.load offset={offset}",
            f"local.set {locals_[0]}",
        ])
    return SlotValueBinding(locals_[0], locals_, tuple(load))


def bind_slot_value_from_locals(
    alloc_local: Callable[[str], int], wt: str, source_local: int,
) -> SlotValueBinding:
    """Copy a value out of the locals it ALREADY occupies into the locals its
    slot binds.

    The third source, beside a heap field and the operand stack: a match
    scrutinee arrives in locals of its own, and a guard over it needs the
    whole value under one slot binding.  A pair's halves are read from
    *source_local* and *source_local* + :data:`PAIR_LEN_LOCAL_OFFSET`, the
    same adjacency the slot environment reads them by.
    """
    locals_ = slot_value_locals(alloc_local, wt)
    load: list[str] = []
    for index, local_idx in enumerate(locals_):
        load.extend([
            f"local.get {source_local + index}",
            f"local.set {local_idx}",
        ])
    return SlotValueBinding(locals_[0], locals_, tuple(load))


def bind_slot_value_from_stack(
    alloc_local: Callable[[str], int], wt: str, *,
    keep_on_stack: bool = False,
) -> SlotValueBinding:
    """Spill a value from the OPERAND STACK into the locals its slot binds.

    The value is on top of the stack, a pair as ``(ptr, len)`` with the
    length uppermost, so the locals are filled in reverse.  The caller pushes
    it back with :attr:`SlotValueBinding.push` once the guard has run.

    *keep_on_stack* is for a guard that sits IN THE MIDDLE of an expression —
    a `State` write on its way to the cell (#1439) — where the value has to
    survive the check: every half but the first is spilled, the first is
    ``local.tee``-d, and :attr:`SlotValueBinding.tail` pushes the rest back
    afterwards.  For a one-local representation that is the single
    ``local.tee`` such a site has always emitted; the pair form is what
    stops the shape from being a convention again.
    """
    locals_ = slot_value_locals(alloc_local, wt)
    if not keep_on_stack:
        return SlotValueBinding(
            locals_[0], locals_,
            tuple(f"local.set {idx}" for idx in reversed(locals_)),
        )
    load = [f"local.set {idx}" for idx in reversed(locals_[1:])]
    load.append(f"local.tee {locals_[0]}")
    return SlotValueBinding(
        locals_[0], locals_, tuple(load),
        tuple(f"local.get {idx}" for idx in locals_[1:]),
    )


# =====================================================================
# GC shadow stack helper
# =====================================================================

# The shadow stack is a chain of chunks (#1719), each ``GC_STACK_CHUNK`` bytes
# and aligned to its size, so ``$gc_sp`` stands at a chunk's end exactly when
# ``$gc_sp & (GC_STACK_CHUNK - 1)`` is zero.  A chunk opens with a header of
# ``GC_STACK_CHUNK_HEADER`` bytes: the next chunk's address (0 while none is
# linked) and the address of the heap block the chunk lies in (0 for the first
# chunk, which the layout places below the heap).  Its roots follow.  Chunks
# never move and, once linked, are kept, so a ``$gc_sp`` a frame saved is an
# address that stays valid for as long as the run.  Read through the module
# at each use, so a test can make the chunks small enough to cross a boundary
# every few roots; the size is a power of two no smaller than 16.
GC_STACK_CHUNK = 16384
GC_STACK_CHUNK_HEADER = 8

# The line every ``gc_shadow_push`` sequence holds and nothing else does: its
# call to the slow path.  Named once so the emitter below and
# :func:`contains_shadow_push` read the SAME spelling — two
# independently-maintained copies would let a reworded emitter silently stop
# being detected, and the detector's caller (#1322's match scoping) would then
# emit no ``$gc_sp`` restore for a match that does push.
_SHADOW_PUSH_MARKER = "call $gc_push_slow"


def alloc_elements(count: list[str], size: list[str] | int) -> list[str]:
    """Allocate *count* elements of *size* bytes each (#1502).

    *count* pushes an i64: a length widened by :func:`widen_count`, or a sum
    of such.  *size* is the element's byte size, or instructions pushing it
    as an i32.  The product is formed by ``$alloc_n``
    (``vera/codegen/assembly.py``), in 64 bits, and a request that cannot
    fit is the allocator's own ``heap_exhausted``: no emitter multiplies or
    adds a size it hands ``$alloc``.  Leaves the block's pointer on the
    stack."""
    size_instrs = [f"i32.const {size}"] if isinstance(size, int) else size
    return [*count, *size_instrs, "call $alloc_n"]


def widen_count(value: list[str]) -> list[str]:
    """*value* (an i32 length or count, read unsigned) as the i64 an element
    count is summed in (#1502).  Fewer than 2^31 terms each below 2^32 sum
    below 2^63, so a count summed after this cannot wrap, where the same sum
    in 32 bits was reduced modulo 2^32."""
    return [*value, "i64.extend_i32_u"]


def copy_bytes(dst: Iterable[str], src: Iterable[str],
               n: Iterable[str]) -> list[str]:
    """Copy *n* bytes from *src* to *dst*: the module's one copy,
    ``$copy`` (``vera/codegen/assembly.py``), which every built-in calls
    for every run of bytes it copies unchanged.  Each argument is the
    instructions that push it."""
    return [*dst, *src, *n, "call $copy"]


def repeat_bytes(dst: str, src: str, n: str, total: str, done: str,
                 step: str) -> list[str]:
    """Fill the *total* bytes at *dst* with the *n* bytes at *src* repeated,
    the last repetition cut short, through :func:`copy_bytes`: one copy of
    the pattern, then copies of what is filled so far, each doubling it.
    The arguments are i32 locals, *done* and *step* scratch; *n* is not 0
    unless *total* is."""
    return [
        f"local.get {total}", "if",
        # done = min(n, total): the pattern, once
        f"  local.get {n}", f"  local.get {total}",
        f"  local.get {n}", f"  local.get {total}", "  i32.lt_u", "  select",
        f"  local.set {done}",
        *(f"  {line}" for line in copy_bytes(
            [f"local.get {dst}"], [f"local.get {src}"], [f"local.get {done}"])),
        "  block $rb_done", "  loop $rb_loop",
        f"    local.get {done}", f"    local.get {total}", "    i32.ge_u",
        "    br_if $rb_done",
        # step = min(total - done, done)
        f"    local.get {total}", f"    local.get {done}", "    i32.sub",
        f"    local.tee {step}", f"    local.get {done}",
        f"    local.get {step}", f"    local.get {done}", "    i32.lt_u",
        "    select", f"    local.set {step}",
        *(f"    {line}" for line in copy_bytes(
            [f"local.get {dst}", f"local.get {done}", "i32.add"],
            [f"local.get {dst}"], [f"local.get {step}"])),
        f"    local.get {done}", f"    local.get {step}", "    i32.add",
        f"    local.set {done}",
        "    br $rb_loop", "  end", "  end",
        "end",
    ]


def extend_value(ptr: int | str, n_bytes: int | str, k_bytes: int | str,
                 into: int | str) -> list[str]:
    """``into = $extend(ptr, n_bytes, k_bytes)``, from locals: a block whose
    first *n_bytes* bytes are the value at *ptr* and whose used length is
    ``n_bytes + k_bytes`` (spec §12.5.2).  The one way a built-in extends a
    value: the caller writes the *k_bytes* bytes at ``into + n_bytes``
    before it allocates again, and roots *into* as it roots an
    allocation's result (``gc_shadow_push``).  It may allocate: the caller
    has rooted the value at *ptr* and whatever it copies in after."""
    return [f"local.get {ptr}", f"local.get {n_bytes}", f"local.get {k_bytes}",
            "call $extend", f"local.set {into}"]


def gc_shadow_push(local_idx: int | str) -> list[str]:
    """Generate WAT instructions to push an i32 value onto the GC shadow stack.

    The one push (#1719): every root a compiled program pushes goes through
    this sequence, and the module's ``$gc_push`` export, which the hosts and
    the WASI adapter call, is this sequence too (``_assemble_module``).

    Stores the value from ``local_idx`` (a local's index, or its ``$name``
    in a generated helper that names its locals) at ``$gc_sp`` and advances
    ``$gc_sp`` by 4 bytes, unless ``$gc_sp`` stands at its chunk's end: then
    ``$gc_push_slow`` moves to the next chunk, linking one when none is, and
    pushes the value there.  The test comes before the store, so after any
    push ``$gc_sp - 4`` is the slot it wrote.  Nothing bounds the stack but
    the heap the chunks are allocated in.

    THE INVARIANT: a push never collects.  ``$gc_push_slow`` allocates a
    chunk through ``$alloc_with`` with *collect* 0, so the allocation takes
    a free block or grows memory; the choice is the call's argument, so a
    trap inside it leaves no state behind.  A run of pushes is therefore atomic with respect to the
    collector, and every emitter and host may push several values held only
    in locals, one after another, with nothing else rooting the ones not yet
    pushed.  The prologue of a function a ``return_call`` enters depends on
    it: its caller restored ``$gc_sp`` before the call, so the callee's
    pushes overwrite the slots that rooted its arguments, and an argument
    read out of an array is rooted by nothing else at all (#1719; spec
    §12.5).  A push that could collect would free the arguments it had not
    pushed yet.
    """
    return [
        "global.get $gc_sp",
        f"i32.const {GC_STACK_CHUNK - 1}",
        "i32.and",
        "if",
        "  global.get $gc_sp",
        f"  local.get {local_idx}",
        "  i32.store",
        "  global.get $gc_sp",
        "  i32.const 4",
        "  i32.add",
        "  global.set $gc_sp",
        "else",
        f"  local.get {local_idx}",
        f"  {_SHADOW_PUSH_MARKER}",
        "end",
    ]


def gc_shadow_push_slot(local_idx: int | str, slot_local: int | str) -> list[str]:
    """:func:`gc_shadow_push`, then the address of the slot it wrote into
    *slot_local*, for a root that is overwritten in place later.

    The address is ``$gc_sp - 4`` AFTER the push: the push may open a new
    chunk, so ``$gc_sp`` before it is not where the value goes (#1719).
    """
    return [
        *gc_shadow_push(local_idx),
        "global.get $gc_sp",
        "i32.const 4",
        "i32.sub",
        f"local.set {slot_local}",
    ]


def contains_shadow_push(instructions: Iterable[str]) -> bool:
    """Whether *instructions* contains at least one :func:`gc_shadow_push`.

    Answers the one question #1322's match scoping needs: did lowering this
    sub-expression put anything on the shadow stack that a ``$gc_sp`` restore
    would have to reclaim?  A match that pushed nothing gets no wrapper, so
    the emitted WAT of a non-rooting match is unchanged and — decisively — a
    function whose lowering never sets ``needs_alloc`` never acquires a
    reference to ``$gc_sp``, a global that only exists when it does.

    Several call sites indent the emitted lines before appending them, so the
    match is on the stripped line.  ``$gc_push_slow`` is called nowhere else
    inside a function body: its one other caller is the module's ``$gc_push``,
    which is assembled whole and never flows through an instruction list.
    """
    return any(i.strip() == _SHADOW_PUSH_MARKER for i in instructions)


# =====================================================================
# Work counters (VERA_WORK_COUNTERS)
# =====================================================================

#: The runtime's work counters, each an exported mutable ``i64`` global
#: ``$work_<name>`` (export ``vera.work.<name>``) when the module is compiled
#: with ``VERA_WORK_COUNTERS`` set, and absent otherwise.  Each is added to
#: by :func:`work_count` at the site that does the work:
#:
#: ``alloc_calls``      ``$alloc_with``'s entry: one an allocation
#: ``alloc_bytes``      the same: the request's span, ``align_up(size + 4, 8)``
#: ``collections``      ``$gc_collect``'s entry: one a collection
#: ``walked_bytes``     the same: ``$heap_ptr - $gc_heap_start``, the span
#:                      the clear phase and the sweep each walk
#: ``marked_bytes``     the sweep's end: the spans of the blocks it found
#:                      marked, the bytes that survived the collection
#: ``free_list_steps``  a step of any of ``$alloc_with``'s walks of the
#:                      free list
#: ``copied_bytes``     ``$copy``'s entry: the bytes it copies, which are
#:                      every run of bytes the module copies unchanged
#:
#: A new counter is a name here and a :func:`work_count` at its site; the
#: globals, their exports and ``ExecuteResult.work`` are derived from this
#: tuple.
WORK_COUNTERS = (
    "alloc_calls",
    "alloc_bytes",
    "collections",
    "walked_bytes",
    "marked_bytes",
    "free_list_steps",
    "copied_bytes",
)


def work_counters_enabled() -> bool:
    """Whether the module being compiled carries the work counters: the
    compile-time switch ``VERA_WORK_COUNTERS`` (ENVIRONMENT.md)."""
    return flag_enabled("VERA_WORK_COUNTERS")


def work_count(name: str, value: list[str], indent: str = "") -> str:
    """The WAT text that adds the ``i32`` *value* (its instructions) to the
    work counter *name*, at *indent*; the empty string when the counters
    are off, so a module compiled without them holds none of it."""
    if name not in WORK_COUNTERS:
        raise CodegenInvariantError(f"no work counter named {name!r}")
    if not work_counters_enabled():
        return ""
    return "".join(
        f"{indent}{instr}\n"
        for instr in (f"global.get $work_{name}", *value, "i64.extend_i32_u",
                      "i64.add", f"global.set $work_{name}"))


# =====================================================================
# Whitespace predicate emitter
# =====================================================================

def emit_is_ascii_whitespace(byte_local: int | str, indent: str = "") -> list[str]:
    """Generate WAT instructions for the canonical ASCII-whitespace
    predicate.

    Reads the byte value from ``byte_local`` (a local's index, or its
    ``$name`` in a generated helper that names its locals) and leaves a
    0/1 i32 on the operand stack.  The set is spec §9.6.22's:
    ``{tab(9), LF(10), VT(11), FF(12), CR(13), space(32)}`` (Python's
    ``str.isspace()`` also takes ``0x1C..0x1F``, which this set does not).  The
    four contiguous control codes 9..=13 collapse into a single
    branchless range check ``(byte - 9) < 5``.

    All three sites that test for ASCII whitespace
    (``_translate_trim``'s ``_is_ws_inline`` closure, which
    ``string_strip``, the trims and the library's
    ``string_is_whitespace`` all reach, and the count and emit passes
    inside ``_translate_structural_split`` for ``string_words``), and the
    four parsing built-ins (``vera/wasm/calls_parsing.py`` and the
    ``parse_float64`` helper in ``vera/wasm/float_parse.py``, #1869),
    MUST go through this helper rather than re-encoding the byte
    literals.
    Open-coded copies will silently diverge — see PR #510 round 2,
    where ``_translate_strip`` open-coded a narrower set
    {32, 9, 10, 13} that lacked VT/FF.

    The helper does NOT load the byte from memory (callers vary on
    whether they read via ``i32.load8_u`` then ``local.set`` or are
    handed the byte some other way) and does NOT consume the result
    (callers may ``i32.eqz`` it for early-exit, ``if``-test it, or
    OR it into a running accumulator).
    """
    return [
        f"{indent}local.get {byte_local}",
        f"{indent}i32.const 32",
        f"{indent}i32.eq",
        f"{indent}local.get {byte_local}",
        f"{indent}i32.const 9",
        f"{indent}i32.sub",
        f"{indent}i32.const 5",
        f"{indent}i32.lt_u",
        f"{indent}i32.or",
    ]


# =====================================================================
# Type mapping helpers
# =====================================================================

def wasm_type(t: Type) -> str | None:
    """Map a Vera Type to a WAT value type string.

    Returns "i64" for Int/Nat, "f64" for Float64, "i32" for Bool and for a
    function type (a closure pointer), "i32_pair" for String, None for Unit,
    and "unsupported" for everything else — an ADT included, which is why a
    caller that needs an ADT's width asks codegen's `_type_expr_to_wasm_type`
    instead (:func:`vera.types.wasm_representation`).
    """
    return wasm_representation(t)


def wasm_type_or_none(t: Type) -> str | None:
    """Like wasm_type but returns None for both Unit and unsupported."""
    result = wasm_type(t)
    if result == "unsupported":
        return None
    return result


def is_compilable_type(t: Type) -> bool:
    """Check if a Vera type can be compiled to WASM."""
    wt = wasm_type(t)
    return wt is not None and wt != "unsupported"


# =====================================================================
# Array element helpers
# =====================================================================

def _strip_future(name: str) -> str:
    """Strip representation-transparent ``Future<…>`` wrappers (#1045).

    ``Future<T>`` has the SAME array-element representation as its payload
    ``T`` (#841), so the element sizing / load / store / wasm-type
    decisions below must see through the wrapper and key on ``T``.
    Loops so nested futures (``Future<Future<Int>>``) collapse fully.

    String-form only — aliases are pre-resolved by the caller
    (``vera/wasm/data.py`` canonicalizes via ``_canonicalize_alias_slot_name``
    then ``_resolve_base_type_name`` before these helpers), so an *aliased*
    future (``type Fut = Future<Int>``) arrives as the FULL compound
    spelling ``"Future<Int>"`` and is stripped normally here (#1058); the
    canonicaliser is what recovers the payload the name-only resolve
    dropped.
    """
    while name.startswith("Future<") and name.endswith(">"):
        name = name[7:-1]
    return name


# Opaque host-handle types: i32 indices into Python-side host stores
# (`_map_store`, `_set_store`, `_decimal_store` in
# `vera/codegen/api.py`).  These look like i32 heap pointers to the
# default GC heuristic but are NOT pointers into the Vera GC heap, so:
#
#   - Pushing them onto the GC shadow stack as roots wastes shadow-
#     stack space (#347), and a handle index in the heap-pointer
#     range with valid alignment would cause spurious marks of
#     unrelated heap objects during the conservative mark phase.
#
#   - Treating them as ADT heap pointers in `array_fold` /
#     `array_map` rooting heuristics (#490) extends the same problem
#     into the iterative-builder loops.
#
# String/Array (pair types) ARE GC-managed and remain rooted.  ADT
# types (Option, Result, user data, Json, Html, etc.) are
# GC-managed.  Only the three host-handle types below are excluded.
#
# Note: per-execute() handle leaks for these stores are tracked
# separately as #346 — that's an active-reclamation problem
# distinct from the rooting decision the classifier informs.
#
# #573 phases 1-3: ``Map``, ``Set``, and ``Decimal`` have all
# migrated to the heap-wrap-as-ADT scheme.  Their values are now
# pointers to GC-managed wrapper ADTs (8-byte objects holding the
# real i32 host handle in field 0); they ARE Vera-heap pointers
# and MUST be rooted, so the set is empty.  Any future host-
# handle type added without wrapper migration would be added
# here, but in practice all host-handle types should follow the
# wrap-as-ADT pattern from the start.
_HOST_HANDLE_TYPES: frozenset[str] = frozenset()


def _is_host_handle_type(type_name: str | None) -> bool:
    """Return True if `type_name` names an opaque host-handle type
    that should be excluded from GC-rooting decisions.

    Pre-#573 (v0.0.132): used to exclude ``Map`` / ``Set`` /
    ``Decimal`` handles from shadow-stack rooting because those
    values lowered to raw i32 host-store indices — not Vera-heap
    pointers — and the conservative GC's mark phase would either
    reject them via the heap-range check (the common case) or
    spuriously mark an unrelated heap object whose address
    happened to match a handle value.

    Post-#573 (v0.0.134): all three types migrated to the
    heap-wrap-as-ADT scheme.  Their values are now pointers to
    GC-managed wrapper ADTs and DO require rooting, so the
    underlying ``_HOST_HANDLE_TYPES`` set is empty and this
    helper always returns False.  The function is kept rather
    than deleted so future host-handle types added without
    wrapper migration have an obvious place to register their
    exclusion.

    Parametric forms like `Map<K, V>` strip to the bare head; we
    match on prefix.  ``Regex`` was historically discussed for
    inclusion but Vera doesn't expose a `Regex` value type —
    regex operations take pattern strings and return Result, with
    no persistent host-side handle.
    """
    if type_name is None:
        return False
    if type_name in _HOST_HANDLE_TYPES:
        return True
    # Parametric form: Map<K, V>, Set<T>, etc.
    head = type_name.split("<", 1)[0]
    return head in _HOST_HANDLE_TYPES


# The inline i32 scalars, as a REPRESENTATION question — `Unit` is absent
# because it has no WASM value at all, so no boundary ever asks whether one
# is a pointer (`_INLINE_I32_TYPES` above answers the different question of
# which BINDINGS need no push, and a Unit binding is one of them).
_NON_POINTER_I32_BASES = frozenset({"Bool", "Byte"})

# The largest value an inline i32 scalar can hold: `@Byte` is 0..255 and
# `@Bool` is 0/1 (spec §11).  Read by the heap-layout guard in
# `vera/codegen/assembly.py`, which keeps the GC heap above this range so a
# scalar that reached the shadow stack could never be mistaken for a
# pointer by the conservative mark phase.
MAX_INLINE_I32_VALUE = 255


def is_gc_pointer_base(base_name: str) -> bool:
    """Whether an ``i32``-lowered value is a Vera-heap pointer to be rooted.

    THE pointer-ness rule (#1255), stated once.  An ``i32`` is either an
    inline scalar (``@Bool`` / ``@Byte``), an opaque host handle, or a
    pointer into the GC heap; only the last must go on the shadow stack,
    and pushing one of the others costs a slot and a spurious mark
    candidate.  Callers pair it with their own ``wt == "i32"`` test — the
    pair convention (String / Array) is a pointer by construction and is
    decided by width, not by name.

    *base_name* MUST be the REPRESENTATION base — the name after alias
    chasing and refinement stripping, which is
    :func:`vera.naming.family_base_name` from a type expression and
    ``WasmContext._resolve_base_type_name`` from a slot name.  The
    syntactic head is what #1255 was: ``type SmallByte = { @Byte | … }``
    answers ``SmallByte``, which is in neither set, so every closure
    parameter, return and capture of a refined or aliased scalar was rooted
    as though it were a heap pointer.  Inert, because the mark phase's
    first guard rejects anything below the heap (see the layout invariant
    in ``vera/codegen/assembly.py``) — but a classification rule cannot
    rely on a downstream range check to be right.

    The parameter is a plain ``str``, not ``str | None``: both admissible
    producers are total — ``family_base_name`` falls back to
    :func:`vera.slots.family_fallback_name` rather than returning ``None``,
    and ``_resolve_base_type_name`` returns its input unchanged when it
    resolves no further.  An optional parameter here would have been a
    branch no caller can reach, and one that quietly invited a caller to
    hand over ``_type_expr_to_slot_name``'s optional result — the very
    syntactic-head spelling this replaces.
    """
    return (base_name not in _NON_POINTER_I32_BASES
            and not _is_host_handle_type(base_name))


def state_type_arg(effect_ref: ast.EffectRefNode) -> ast.TypeExpr:
    """The single type argument of a ``State<T>`` effect reference.

    Shape validation only, shared by the two sides that name that argument
    (#1208): the ``WasmContext`` translating ``old(State<T>)`` and the
    ``CodeGenerator`` collecting which snapshots to allocate.  The NAMING is
    deliberately not done here — each side renders through its own alias
    environment, and the whole point of the one renderer is that a name is a
    function of the environment it is asked in.
    """
    if not isinstance(effect_ref, ast.EffectRef):
        raise CodegenInvariantError(  # pragma: no cover
            "State type ref is not an EffectRef", effect_ref)
    if effect_ref.name != "State":
        raise CodegenInvariantError(  # pragma: no cover
            "State type ref name is not 'State'", effect_ref)
    if not effect_ref.type_args or len(effect_ref.type_args) != 1:
        raise CodegenInvariantError(  # pragma: no cover
            "State<T> must have exactly one type argument", effect_ref)
    return effect_ref.type_args[0]


def element_sequence_loop(
    *,
    idx_local: int,
    ptr_local: int,
    len_local: int,
    elem_local: int,
    load_wt: str,
    load_op: str,
    stride: int,
    check: list[str],
) -> list[str]:
    """The ``for i in 0 .. len`` walk every ELEMENT guard emits (#1430).

    One derivation of the walk, because the layers that plant these guards
    cannot share a predicate-check primitive: a function or closure boundary
    checks through ``ContractsMixin._emit_refinement_check``, a handler
    clause binder through the WASM layer's ``_emit_bind_refine_guard``.  What
    they DO share is the walk — the index local, the bounds test, the strided
    load — and a second copy of that is how a stride or a bound goes stale in
    one place and not the other.

    *check* is the caller's per-element instructions, run with the element
    already in *elem_local*; they are indented into the loop body.  Labels
    carry the index local's number, so two element guards in one function — a
    parameter's and a return's — cannot collide.

    *load_op* is the caller's, not derived from *load_wt*: a `Bool` or `Byte`
    element is stored one byte wide and read into an `i32` local, so deriving
    the opcode from the local's TYPE reads four bytes — the predicate would
    see three adjacent elements, and the last iteration would read past the
    sequence.  The width belongs with the stride, and both come from the same
    resolved element base (CodeRabbit, PR #1447).
    """
    brk, lp = f"$brk_elem{idx_local}", f"$lp_elem{idx_local}"
    instrs = [
        "i32.const 0",
        f"local.set {idx_local}",
        f"block {brk}",
        f"  loop {lp}",
        f"    local.get {idx_local}",
        f"    local.get {len_local}",
        "    i32.ge_s",
        f"    br_if {brk}",
        f"    local.get {ptr_local}",
        f"    local.get {idx_local}",
        f"    i32.const {stride}",
        "    i32.mul",
        "    i32.add",
        f"    {load_op} offset=0",
        f"    local.set {elem_local}",
    ]
    instrs.extend(f"    {line}" for line in check)
    instrs.extend([
        f"    local.get {idx_local}",
        "    i32.const 1",
        "    i32.add",
        f"    local.set {idx_local}",
        f"    br {lp}",
        "  end",
        "end",
    ])
    return instrs


def utf8_scan(
    src: int | str, n: int | str, i: int | str, lead: int | str,
    need: int | str, lo: int | str, hi: int | str, second: int | str,
) -> list[str]:
    """Scan the *n* bytes at *src* for UTF-8, from a zero *i*.

    The one test of well-formed UTF-8, by Unicode's table of well-formed
    byte sequences (§3.9, Table 3-7).  A lead byte from ``C2`` to ``F4``
    names how many continuation bytes follow it and the range its second
    byte must be in: ``A0``..``BF`` after ``E0``, ``80``..``9F`` after ``ED``
    (no surrogate), ``90``..``BF`` after ``F0``, ``80``..``8F`` after ``F4``
    (nothing above U+10FFFF), ``80``..``BF`` otherwise; every later byte is
    in ``80``..``BF``.  ``80``..``C1`` and ``F5``..``FF`` lead nothing, and a
    sequence the bytes end inside is not well formed.

    Falls through when every byte is read, and branches to the caller's
    ``block $u8_bad`` with *i* at the first byte of the first sequence that
    is not well formed.  The arguments are i32 locals, by index or ``$name``.
    """
    def at(offset: int) -> list[str]:
        # The byte `offset` past the sequence's first.
        return [f"local.get {src}", f"local.get {i}", "i32.add",
                f"i32.load8_u offset={offset}"]

    def continuation(offset: int) -> list[str]:
        # Leave the decode unless the byte is in 80..BF.
        return [*at(offset), "i32.const 192", "i32.and", "i32.const 128",
                "i32.ne", "br_if $u8_bad"]

    ins: list[str] = []
    ins.append("block $u8_ok")
    ins.append("loop $u8_next")
    # Every sequence read: well formed.
    ins.extend([f"local.get {i}", f"local.get {n}", "i32.ge_u",
                "br_if $u8_ok"])
    ins.extend([*at(0), f"local.set {lead}"])
    # ASCII is a sequence of one byte.
    ins.extend([f"local.get {lead}", "i32.const 128", "i32.lt_u", "if",
                f"  local.get {i}", "  i32.const 1", "  i32.add",
                f"  local.set {i}", "  br $u8_next", "end"])
    # 80..C1 and F5..FF lead no sequence.
    ins.extend([f"local.get {lead}", "i32.const 194", "i32.lt_u",
                "br_if $u8_bad",
                f"local.get {lead}", "i32.const 244", "i32.gt_u",
                "br_if $u8_bad"])
    ins.extend(["i32.const 128", f"local.set {lo}",
                "i32.const 191", f"local.set {hi}"])
    ins.extend([
        f"local.get {lead}", "i32.const 224", "i32.lt_u", "if",
        "  i32.const 1", f"  local.set {need}",
        "else",
        f"  local.get {lead}", "  i32.const 240", "  i32.lt_u", "  if",
        "    i32.const 2", f"    local.set {need}",
        f"    local.get {lead}", "    i32.const 224", "    i32.eq", "    if",
        "      i32.const 160", f"      local.set {lo}", "    end",
        f"    local.get {lead}", "    i32.const 237", "    i32.eq", "    if",
        "      i32.const 159", f"      local.set {hi}", "    end",
        "  else",
        "    i32.const 3", f"    local.set {need}",
        f"    local.get {lead}", "    i32.const 240", "    i32.eq", "    if",
        "      i32.const 144", f"      local.set {lo}", "    end",
        f"    local.get {lead}", "    i32.const 244", "    i32.eq", "    if",
        "      i32.const 143", f"      local.set {hi}", "    end",
        "  end",
        "end",
    ])
    # The sequence's last byte, `i + need`, is inside the array.
    ins.extend([f"local.get {i}", f"local.get {need}", "i32.add",
                f"local.get {n}", "i32.ge_u", "br_if $u8_bad"])
    # The second byte in [lo, hi].
    ins.extend([*at(1), f"local.tee {second}", f"local.get {lo}",
                "i32.lt_u", "br_if $u8_bad",
                f"local.get {second}", f"local.get {hi}", "i32.gt_u",
                "br_if $u8_bad"])
    # The third and fourth, continuation bytes.
    ins.extend([f"local.get {need}", "i32.const 2", "i32.ge_u", "if",
                *("  " + line for line in continuation(2)), "end"])
    ins.extend([f"local.get {need}", "i32.const 3", "i32.eq", "if",
                *("  " + line for line in continuation(3)), "end"])
    ins.extend([f"local.get {i}", f"local.get {need}", "i32.add",
                "i32.const 1", "i32.add", f"local.set {i}",
                "br $u8_next"])
    ins.append("end")  # loop $u8_next
    ins.append("end")  # block $u8_ok
    return ins
