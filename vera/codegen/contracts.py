"""Mixin for runtime contract insertion.

Compiles requires/ensures clauses into WASM precondition and
postcondition checks with informative failure messages.
"""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass
from typing import ClassVar

from vera import ast, carriers, naming
from vera.codegen.assembly import heap_trap
from vera.monomorphize import mangle_type_name
from vera.obligations.table import ENTRY, MEASURE, RETURN, Evaluation, Row
from vera.skip import CodegenSkip
from vera.types import BOOL, INT, NAT
from vera.wasm import WasmContext, WasmSlotEnv
from vera.wasm.helpers import (
    CellNames,
    bind_slot_value_from_field,
    bind_slot_value_from_stack,
    element_sequence_loop,
    field_layout,
    gc_shadow_push,
    state_type_arg,
    type_implicit_range,
)
from vera.wasm.inference import substitute_type_vars

# Recursion bound for tuple-component boundary guards (#746).  A *finite* tuple
# type can nest only as deep as it is written, so any real program stays well
# under this; the limit exists to halt infinite recursion through mutually-
# recursive type aliases (which the checker currently accepts) and is failed
# CLOSED, never silently skipped — see `_emit_component_refinement_guards`.
_MAX_COMPONENT_GUARD_DEPTH = 16


@dataclass(frozen=True)
class _ComponentGuardSite:
    """One component of a boundary tuple the guard layer acts on (#1210).

    Yielded by :meth:`ContractsMixin._tuple_component_guard_sites`, which is
    the ONE decomposition three consumers read: the guard EMITTER, the
    has-guardable predicate that decides whether the return epilogue runs at
    all, and the host-import PRE-SCAN.  Carrying the layout (*field_offset*,
    *wt*) alongside the classification (*guard*, *nested*) is what lets
    the emitter consume the same enumeration rather than re-deriving it: a
    component this record does not describe is one no guard is emitted for,
    and one the pre-scan therefore need not register.
    """

    #: The component's position among the tuple's type arguments — the
    #: constructor argument it is built from, and the step its guard names
    #: in the check's path (`EmittedCheck.path`).
    index: int
    field_offset: int
    #: The component's WASM REPRESENTATION, as `_type_expr_to_wasm_type`
    #: reports it — not "the load to emit" (#1466).  A pair component is
    #: ``i32_pair``: two words, of which one load reads half the value, so a
    #: site saying ``i32`` here let the emitter bind a `@String` component's
    #: pointer alone and evaluate the predicate against it.  What the
    #: representation means in locals and loads is
    #: :func:`vera.wasm.helpers.bind_slot_value_from_field`.
    wt: str
    #: `(predicate, base slot-name)` — the pair `_refinement_guard_parts`
    #: returns, or the synthesized `@Nat.0 >= 0` for a bare-`@Nat` component.
    #: None when the component is guarded only through its inner components.
    guard: tuple[ast.Expr, str] | None
    #: The component's own type expression when it wraps a further tuple, so
    #: the caller can recurse; None otherwise.
    nested: ast.TypeExpr | None


@dataclass(frozen=True)
class _ElementGuardSite:
    """One ELEMENT position of one carrier the boundary guard checks (#1430).

    *projection* is the built-in that turns the container into an array of
    these elements, or None when the container IS that array — the only thing
    the carriers differ by, which is why it is data here rather than a branch
    in the emitter.
    """

    #: The position's name in `vera.carriers`, for the trap message.
    kind: str
    projection: str | None
    predicate: ast.Expr
    #: The slot name the predicate's binder reads, as
    #: `_refinement_guard_parts` returns it.
    base_name: str
    load_wt: str
    #: The WASM load for ONE element.  Not derived from `load_wt`: a `Bool` or
    #: `Byte` is stored one byte wide and read into an `i32` local, so the
    #: local's type is the wrong width to read with.
    load_op: str
    stride: int
    #: The element's RESOLVED base name, which is what names the host
    #: import's type tag for a projected carrier.
    element_base: str


class ContractsMixin:
    """Methods for compiling runtime contract checks."""

    #: The slot each projection's generated function is named by (#1430,
    #: #1676).  Data rather than a branch per carrier, keyed by the SAME
    #: projection string `vera.carriers` records the position under, so a
    #: carrier added to that registry without an entry here declines its
    #: guard instead of calling a function nothing generated.
    _PROJECTION_SLOTS: ClassVar[dict[str, str]] = {
        "map_keys": "k",
        "map_values": "v",
        "set_to_array": "e",
    }

    #: The element stride per RESOLVED element base — the same set the
    #: verifier's `_GUARDABLE_ELEMENT_BASES` names, and the reason a
    #: pair-represented base is declined rather than half-checked.
    _ELEMENT_STRIDES: ClassVar[dict[str, int]] = {
        "Int": 8, "Nat": 8, "Float64": 8, "Bool": 1, "Byte": 1,
    }

    #: The load for one element of each base, paired with the stride above so
    #: the two cannot disagree about a width.
    _ELEMENT_LOADS: ClassVar[dict[str, str]] = {
        "Int": "i64.load", "Nat": "i64.load", "Float64": "f64.load",
        "Bool": "i32.load8_u", "Byte": "i32.load8_u",
    }

    def _refinement_guard_parts(
        self, te: ast.TypeExpr,
    ) -> tuple[ast.Expr, str] | None:
        """(predicate, base slot-name) if *te* is a refinement, else None
        (#746) — the codegen counterpart of the verifier's ``_refined_parts``.

        The DERIVATION is :func:`vera.naming.refinement_binder_parts` (#1208):
        chase the alias chain (``type PosInt = { @Int | ... }``; also
        ``type P2 = PosInt``) to the underlying ``RefinementType``, name its
        base with the ONE renderer, and conjoin the ``@Nat`` / ``@Byte`` base's
        implicit range so a value satisfying the written predicate but outside
        the base's range cannot launder past the guard.  It used to be a second
        hand-maintained copy of that walk, and the two had already drifted
        apart at the erased-base and nested-refinement corners; layering
        codegen's two WASM-specific decisions ON TOP of one shared derivation
        is what keeps the guard's binder equal to the key the predicate's
        ``@Base.n`` resolves to (and to the key the checker bound it under).

        The two decisions that stay here, because they are about a type's WASM
        REPRESENTATION and :mod:`vera.naming` must not import the backend:

        * a nested refinement base is rejected LOUDLY (E618) — naming reports
          the shape, codegen decides what to do about it;
        * an erased base emits NO guard at all.
        """
        parts = naming.refinement_binder_parts(te, self._alias_env)
        if parts is None:
            return None
        if parts.base_is_refinement:
            # Refinement-over-refinement (e.g. `type Tiny = { @Pos |
            # @Pos.0 < 10 }` where `Pos = { @Int | @Int.0 > 0 }`): the
            # outer guard would compile only the outer predicate and
            # silently DROP the inner `> 0` membership — a soundness
            # hole that wrongly accepts `f(-1)`.  The verifier records
            # such a narrowing Tier-3 and, since #1268,
            # **UNGUARDED** — `_refined_boundary_codegen_guardable` bails
            # on a refinement base for exactly this reason.  It used to
            # claim `guarded`, so `vera verify` exited 0 promising a
            # runtime check for a program `vera compile` then refuses:
            # a promise about a run that can never happen.  Reject it
            # loudly here at codegen (the "reject before codegen"
            # choice) with a clean E618 — a non-zero-exit diagnostic,
            # not a partial guard.  Returns None after
            # recording the error so the helper stays total; the
            # recorded error fails the compile.  This IS reachable.
            # `base` IS the inner `RefinementType` on this branch; the
            # isinstance keeps the unwrap total rather than asserting it.
            inner = ast.format_type_expr(
                parts.base.base_type
                if isinstance(parts.base, ast.RefinementType)
                else parts.base
            )
            # Once per SITE, not once per visit (PR #1224 review).  This
            # helper is consulted from several places per declaration — and,
            # since round 7, from the import pre-scan's derivation as well —
            # and a generic carrying a concrete nested-refinement parameter is
            # compiled once per instantiation from the SAME spans, so
            # `forall<T> fn g(@T, @Tiny -> @Int)` used at two types reported
            # the one declaration twice.  `_error_once` keys on the resolved
            # diagnostic location, which carries the owning file — two modules
            # whose declarations happen to share a line/column stay distinct.
            self._error_once(
                te,
                f"Refinement base '{parts.binder_name}' resolves to another "
                f"refinement ({{ {inner} | ... }}); a refinement base "
                "must not itself resolve to a refinement.",
                rationale="Composing nested refinement membership "
                "predicates is unsupported — the runtime guard would "
                "silently drop the inner base predicate, so codegen "
                "rejects this rather than emit a partial guard.",
                error_code="E618",
            )
            return None
        if self._type_expr_to_wasm_type(parts.base) is None:
            # A zero-size / erased base — `@Unit`, or a `Future`
            # transparently wrapping one (`Future<Unit>`; #841/#943):
            # there is no WASM local to load into a boundary predicate
            # check, so emit NO guard (the verifier records such a
            # refinement `tier3_unguarded` rather than claiming a runtime
            # check; CR db24433).  Keyed on codegen's OWN erasure
            # (`_type_expr_to_wasm_type` returns None iff a type has no
            # WASM representation), so the guard-skip set is exactly the
            # set with no runtime local — #943 review found the literal
            # `base_node.name == "Unit"` keying missed `Future<Unit>`,
            # which erases identically and raised a raw `ValueError` at
            # the `wt is None` invariant in `_compile_fn` below.
            return None
        return (type_implicit_range(parts.predicate, parts.base, self._built),
                parts.binder_name)

    def _emit_refinement_check(
        self,
        ctx: WasmContext,
        predicate: ast.Expr,
        base_name: str,
        value_local: int,
        message: str,
        base_env: WasmSlotEnv,
        *,
        row: Row | None,
        at: ast.Node | None,
        path: tuple[str, ...] = (),
    ) -> list[str] | None:
        """Compile a refinement-predicate runtime guard over *value_local*
        (#746).

        *row* is the obligation table's `refine_bind` row the guard is the
        runtime half of (#1695): none, or one the table holds unguardable,
        emits nothing, and the predicate's own operations are lowered under
        the row's evaluation, so their checks name the rows of that
        evaluation.  *at* is the node the per-module record locates the
        check at and *path* where inside that node's value the checked
        value sits (``EmittedCheck.path``): a signature's guards all stand
        at its type, and the path tells the top-level predicate from a
        component's or an element's.

        The predicate is closed over the binder ``@<base>.0``; translating it
        against *base_env* extended with that base bound to *value_local* reads
        the value and yields an i32 boolean, exactly like a ``requires``
        clause.  Extending the function's own slot env (rather than a bare one)
        preserves the surrounding type context a pair value such as ``Array``
        needs — its ``(ptr, len)`` representation — so ``array_length`` and the
        like translate.  Traps via the ``$vera.contract_fail`` host import (the
        same channel used for precondition / postcondition failures) when the
        predicate is false.  Returns None when the predicate falls outside the
        compilable fragment (no guard emitted).

        A predicate that *raises* ``CodegenSkip`` while lowering (most commonly
        a generic / monomorphised function call whose instance isn't registered
        in this guard's context) is surfaced as a loud E617 error rather than
        (a) crashing ``vera compile`` with a raw traceback — the guard-emission
        sites sit outside the function-body ``CodegenSkip`` handler — or (b)
        being swallowed to ``return None``, which would silently DROP the guard
        the verifier recorded as runtime-checked (a true boundary silent
        failure).  CR PR-review."""
        if not ctx._checked(row):
            return None
        assert row is not None  # noqa: S101 — `_checked`
        guard_env = base_env.push(base_name, value_local)
        try:
            with ctx._evaluating(("predicate", row.id)):
                cond = ctx.translate_expr(predicate, guard_env)
        except CodegenSkip as skip:
            self._error(
                predicate,
                "Refinement predicate cannot be compiled to a runtime guard "
                f"at this boundary ({skip}); the verifier recorded it as "
                "runtime-checked, but codegen cannot emit the guard.",
                rationale="A refined parameter / return is guarded at the "
                "boundary by lowering its predicate to WebAssembly.  This "
                "predicate calls a construct the backend cannot lower here "
                "(e.g. a generic / monomorphised function call whose instance "
                "is not registered in this context), so the promised guard "
                "cannot be emitted — rejected loudly rather than silently "
                "dropped.",
                error_code="E617",
            )
            return None
        if cond is None:
            return None
        trap = ctx._emit_trap(
            "codegen/contracts.py:_emit_refinement_check", row=row, at=at,
            message=message, path=path)
        return [*cond, "i32.eqz", "if", *(f"  {i}" for i in trap), "end"]

    def _emit_boundary_refinement_guard(
        self,
        ctx: WasmContext,
        te: ast.TypeExpr,
        value_local: int,
        message_head: str,
        env: WasmSlotEnv,
        at: ast.Node | None,
        row: Row | None = None,
    ) -> list[str] | None:
        """The two guard halves — classify then lower — as ONE call, for a
        boundary that reaches this layer from inside expression translation
        (#1268).  *row* is the obligation table's row of the binding
        (#1695), which decides whether the guard is emitted.

        Every other §2.6.5 guard site is CodeGenerator code that already
        holds both halves and calls them in sequence.  A ``throw`` payload is
        not: it is discovered mid-expression by :class:`WasmContext`, which
        owns the representation decisions (which local, at what width) but
        none of the lowering machinery — the string pool the trap message
        interns into, the ``$vera.contract_fail`` import flag, the E617/E618
        diagnostics.  So the context is handed this bound pair via
        ``set_refinement_guard_emitter`` and supplies only the local.

        Returns ``None`` for an unrefined *te* and for the two refined shapes
        :meth:`_refinement_guard_parts` emits no guard for — an erased
        ``@Unit`` base, and a nested refinement (which it also reports as a
        loud E618).  The verifier's ``_refined_boundary_codegen_guardable``
        mirrors exactly that set, so a caller recording the obligation
        ``guarded`` is making a claim this method keeps.  The nested-refinement
        half of that mirror is #1268's: it answered ``True`` there, so a
        program `vera compile` refuses outright (E618) verified clean while
        recording a Tier-3 runtime check that could never run.

        *message_head* is everything before the predicate in the trap text,
        so the message reads in the same shape as every other boundary's
        (``Refinement violation in <where>\\n  <role>: <predicate> failed``).
        *at* is the node the per-module record locates the check at (#1479):
        the value the boundary binds.
        """
        parts = self._refinement_guard_parts(te)
        if parts is None:
            return None
        predicate, base_name = parts
        message = f"{message_head}: {ast.format_expr(predicate)} failed"
        return self._emit_refinement_check(
            ctx, predicate, base_name, value_local, message, env, row=row,
            at=at,
        )

    def _resolve_type_alias(self, te: ast.TypeExpr) -> ast.TypeExpr:
        """Walk a ``type Foo = Bar`` alias chain to the underlying TypeExpr,
        applying each *generic* alias's type-argument substitution (cycle-
        guarded).  ``type Box<T> = Tuple<T, Int>`` resolves ``Box<PosInt>`` to
        ``Tuple<PosInt, Int>`` — NOT ``Tuple<T, Int>`` — so a refined argument
        isn't silently dropped, leaving the component unclassified and its guard
        unemitted (CR PR-review).  Mirrors the substituting alias walk in
        ``registration._resolves_to_nat`` (``substitute_type_vars`` with the
        alias's ``type_params`` → the use-site ``type_args``).  The codegen
        counterpart of the alias walk inside ``_refinement_guard_parts``,
        hoisted so the component-guard helper can classify a tuple component's
        resolved shape."""
        node: ast.TypeExpr = te
        seen: set[str] = set()
        while (isinstance(node, ast.NamedType)
               and node.name in self._type_aliases
               and node.name not in seen):
            seen.add(node.name)
            body = self._type_aliases[node.name]
            params = self._type_alias_params.get(node.name)
            if (params and node.type_args
                    and len(params) == len(node.type_args)):
                body = substitute_type_vars(
                    body, dict(zip(params, node.type_args)))
            node = body
        return node

    def _resolve_tuple_type(self, te: ast.TypeExpr) -> ast.NamedType | None:
        """Resolve aliases AND unwrap a refinement to the underlying
        ``Tuple<...>`` NamedType, else None.  A refinement OVER a tuple base
        (``type Pair = { @Tuple<PosInt, Int> | P }``) carries no top-level
        Tuple shape, so without unwrapping its refined *components* would cross
        a boundary unguarded even though the top-level predicate is checked (CR
        PR-review)."""
        node = self._resolve_type_alias(te)
        if isinstance(node, ast.RefinementType):
            node = self._resolve_type_alias(node.base_type)
        if (isinstance(node, ast.NamedType)
                and node.name == "Tuple"
                and node.type_args):
            return node
        return None

    def _resolve_carrier_type(self, te: ast.TypeExpr) -> ast.NamedType | None:
        """Resolve aliases AND unwrap a refinement to the underlying CARRIER
        (`Array` / `Map` / `Set`) NamedType, else None.

        The twin of :meth:`_resolve_tuple_type`, for the same reason: a
        refinement OVER a container (`type NonEmpty = { @Array<PosInt> | ... }`)
        carries no top-level container shape, so without unwrapping, its
        refined ELEMENTS would cross a boundary unguarded even though the
        top-level predicate is checked.

        Which names are carriers is read from :data:`vera.carriers.
        CARRIER_POSITIONS`, the same table the verifier's walk reads, because
        the two components hold different things — type expressions and an
        alias table here, the checker's semantic types there — and what must
        not differ between them is the list.
        """
        node = self._resolve_type_alias(te)
        if isinstance(node, ast.RefinementType):
            node = self._resolve_type_alias(node.base_type)
        if (isinstance(node, ast.NamedType)
                and node.name in carriers.CARRIER_POSITIONS
                and node.type_args):
            return node
        return None

    def _element_guard_parts(
        self, te: ast.TypeExpr,
    ) -> list[_ElementGuardSite]:
        """One entry per ELEMENT position of *te* a boundary guard checks, or
        EMPTY when any refined position cannot be checked (#1430).

        The container counterpart of the tuple decomposition.  An
        ``Array<PosInt>`` or ``Map<String, PosInt>`` boundary carries no
        top-level refinement, so the top-level guard does not fire and the
        tuple decomposition does not reach it either — which is exactly the
        hole #1430 stage 1 opened: the verifier began ASSUMING the element
        refinement under R1 while no boundary checked it, so a violating
        element laundered through an opaque producer reached a Tier-1-clean
        callee and refuted its postcondition at run time.

        ALL OR NOTHING, mirroring the verifier's ``all()``: a
        ``Map<NonEmpty, PosInt>`` has a checkable value position and an
        unguardable key one, and checking half of it while the status records
        the obligation guarded would promise more than it delivers.  What
        makes a position unguardable is a pair-shaped element
        (``Array<Array<T>>``, ``Array<String>``): its ptr half alone does not
        carry the value the predicate reads.
        """
        node = self._resolve_carrier_type(te)
        if node is None or not node.type_args:
            return []
        type_args = node.type_args
        sites: list[_ElementGuardSite] = []
        for kind, index, projection in carriers.CARRIER_POSITIONS[node.name]:
            if index >= len(type_args):
                return []
            elem_te = type_args[index]
            parts = self._refinement_guard_parts(elem_te)
            if parts is None:
                continue  # this position carries no predicate to check
            if (projection is not None
                    and projection not in self._PROJECTION_SLOTS):
                return []
            predicate, base_name = parts
            load_wt = self._type_expr_to_wasm_type(elem_te)
            if load_wt is None or load_wt == "i32_pair":
                return []
            resolved = self._resolve_type_alias(elem_te)
            if isinstance(resolved, ast.RefinementType):
                resolved = self._resolve_type_alias(resolved.base_type)
            if not isinstance(resolved, ast.NamedType):
                return []
            # The element stride, keyed on the RESOLVED element name.  Inlined
            # rather than calling `_element_mem_size`: that helper lives on the
            # WASM inference mixin, which the contract layer does not compose.
            # Kept to the same table, and deliberately fail-closed — an element
            # whose size is not one of these yields no guard rather than a guard
            # walking the wrong stride.
            stride = self._ELEMENT_STRIDES.get(resolved.name)
            load_op = self._ELEMENT_LOADS.get(resolved.name)
            if stride is None or load_op is None:
                return []
            sites.append(_ElementGuardSite(
                kind=kind, projection=projection, predicate=predicate,
                base_name=base_name, load_wt=load_wt, load_op=load_op,
                stride=stride, element_base=resolved.name,
            ))
        return sites

    def _emit_element_guards(
        self,
        ctx: WasmContext,
        sig_text: str,
        te: ast.TypeExpr,
        ptr_local: int,
        len_local: int | None,
        env: WasmSlotEnv,
        role: str,
    ) -> list[str]:
        """Element-wise refinement guard for a carrier boundary (#1430).

        Walks each element SEQUENCE and runs that position's predicate on
        every element, trapping through the same ``$vera.contract_fail`` path
        the scalar and tuple-component guards use, so a violating element
        traps AT THE BOUNDARY rather than surfacing later as a postcondition
        refutation inside a callee that assumed it.

        *len_local* None means *ptr_local* holds a container HANDLE rather
        than an array's pointer: the sequence is then obtained by calling the
        position's projection host import (`map_values` and its siblings),
        which returns exactly the `(ptr, len)` pair the walk needs.  That call
        allocates, so the context is marked — the pointer parameters are
        already shadow-pushed by the GC prologue, which runs before any of
        these guards.

        A loop rather than the tuple guard's unrolled loads, because the
        length is a runtime value; the walk itself is
        :py:func:`vera.wasm.helpers.element_sequence_loop`, shared with the
        other layer that plants one.

        Costs one pass over the elements at each guarded boundary, plus one
        projection call for a `Map` or `Set`.  That is the same bargain the
        scalar guard makes at a smaller size, and it is what the R1 element
        assumption is paid for: without it the assumption is licensed by
        nothing, which is the defect this repairs.
        """
        sites = self._element_guard_parts(te)
        if not sites:
            return []
        # Every position's PREDICATE is lowered before anything is
        # registered: `_project_element_sequence` adds a host import, marks
        # the op used and sets `needs_alloc`, and a later position declining
        # would leave the module carrying an import and an allocator nothing
        # calls (CodeRabbit, PR #1447).  The checks are compiled against
        # locals that belong to the guard either way, so a declined site
        # costs two unused locals and no module-level state.
        prepared: list[tuple[_ElementGuardSite, int, int, list[str]]] = []
        for site in sites:
            idx = ctx.alloc_local("i32")
            elem = ctx.alloc_local(site.load_wt)
            msg = (
                f"Refinement violation in {sig_text}\n"
                f"  {role} ({site.kind}): "
                f"{ast.format_expr(site.predicate)} failed"
            )
            check = self._emit_refinement_check(
                ctx, site.predicate, site.base_name, elem, msg, env,
                row=ctx.obligations.row(te, "refine_bind", (site.kind,),
                                        self._boundary_evaluation(role)),
                at=te, path=(site.kind,))
            if check is None:
                return []
            prepared.append((site, idx, elem, check))
        instrs: list[str] = []
        for site, idx, elem, check in prepared:
            if site.projection is None:
                if len_local is None:  # pragma: no cover — caller invariant
                    return []
                prologue: list[str] = []
                seq_ptr, seq_len = ptr_local, len_local
            else:
                projected = self._project_element_sequence(
                    ctx, site, ptr_local)
                if projected is None:
                    return []
                seq_ptr, seq_len, prologue = projected
            instrs.extend(prologue)
            instrs.extend(element_sequence_loop(
                idx_local=idx, ptr_local=seq_ptr, len_local=seq_len,
                elem_local=elem, load_wt=site.load_wt, load_op=site.load_op,
                stride=site.stride, check=check,
            ))
        return instrs

    def _project_element_sequence(
        self, ctx: WasmContext, site: _ElementGuardSite, handle_local: int,
    ) -> tuple[int, int, list[str]] | None:
        """``(ptr local, len local, instructions)`` for the projected element
        sequence of a `Map` or `Set` handle (#1430).

        The projections are the module's generated functions returning an
        array's `(ptr, len)` pair, requested through the same helper an
        ordinary `map_values(m)` call uses — so a guard calls exactly the
        function the program would, and the closure layer's existing helper
        propagation carries it out of a lifted body.

        None when the element's tag has no generated operation, which is a
        DECLINE rather than a skip: the verifier's mirror declines the same
        shapes and records the obligation `tier3_unguarded`, where a
        `CodegenSkip` would drop the whole function over a guard.
        """
        slot = self._PROJECTION_SLOTS[site.projection or ""]
        tag = ctx._map_wasm_tag(site.element_base)
        if tag is None:
            return None
        wasm_name = ctx._collection_fn(site.projection or "", **{slot: tag})
        ctx.needs_alloc = True  # the projection allocates the array it returns
        seq_ptr = ctx.alloc_local("i32")
        seq_len = ctx.alloc_local("i32")
        return seq_ptr, seq_len, [
            f"local.get {handle_local}",
            f"call {wasm_name}",
            f"local.set {seq_len}",
            f"local.set {seq_ptr}",
            # ROOTED before the walk.  The projection allocates the array it
            # returns, and that array is reachable from nothing else: a
            # per-element predicate that allocates — a `where` helper building
            # a string, a concatenation — can collect it mid-loop and the walk
            # then reads swept memory (CodeRabbit, PR #1447).  A WASM local is
            # not a GC root; the shadow stack is, and the function's epilogue
            # restores it from the prologue's saved `$gc_sp`.
            *gc_shadow_push(seq_ptr),
        ]

    def _tuple_component_guard_sites(
        self, te: ast.TypeExpr, _depth: int = 0,
    ) -> Iterator[_ComponentGuardSite]:
        """Decompose ONE level of a boundary tuple into its guarded components.

        THE tuple decomposition (#1210 round 7).  Every consumer that needs to
        know what the boundary-guard layer does to a tuple reads it from here:
        the emitter (`_emit_component_refinement_guards`) and the host-import
        pre-scan (`_signature_refinement_predicates`); the return epilogue's
        gate reads the obligation table's return rows (#1695).  They used to
        carry three hand-kept copies of the same classification, and the
        pre-scan's copy did not exist at all — a `handle[State<Nat>]` written
        in the refinement of a tuple COMPONENT was lowered as a guard here and
        registered by nobody, so a check-green program died at whole-module
        WAT with `unknown func $vera.state_push_Nat`.  A component that is not
        described by a yielded `_ComponentGuardSite` is one no guard is
        emitted for; that equivalence is the invariant, and it now holds by
        construction rather than by three functions agreeing.

        Laziness matters: the emitter allocates a local per yielded site, so
        the sites must be produced one at a time, interleaved with the
        caller's `ctx.alloc_local` calls, to keep the local numbering (and the
        E618 report order) exactly as it was.

        The depth limit is enforced HERE, once, for all three consumers.  It
        fails CLOSED: a tuple nested deeper than the limit is almost always an
        infinite type via mutually-recursive aliases (`type A = Tuple<B, Int>;
        type B = Tuple<A, Int>`, which the checker currently accepts), so
        whichever consumer reaches the bound first records the loud E617 and
        the compile fails — never a silent `return []` that drops the guards
        for every component past the limit (CR PR-review).  `_error_once`
        keeps the three consumers from tripling the one diagnostic.
        """
        if _depth > _MAX_COMPONENT_GUARD_DEPTH:
            self._error_once(
                te,
                "Tuple nesting in this boundary type exceeds the runtime-guard "
                f"depth limit ({_MAX_COMPONENT_GUARD_DEPTH}); the type is most "
                "likely infinitely recursive (mutually-recursive type aliases), "
                "so its refined components cannot be fully guarded.",
                rationale="A refined tuple component is guarded by decomposing "
                "the type at the boundary.  A type nested past the depth limit "
                "cannot be fully decomposed, so codegen fails closed rather than "
                "emitting partial guards that would let a deep component cross "
                "the boundary unchecked.",
                error_code="E617",
            )
            return
        node = self._resolve_tuple_type(te)
        if node is None:
            return

        offset = 4  # after the tag (i32, 4 bytes) — as construction lays it out
        for index, comp_te in enumerate(node.type_args or ()):  # non-empty
            wt = self._type_expr_to_wasm_type(comp_te)
            if wt is None or wt == "unsupported":
                # @Unit component: zero-size, occupies no slot and is erased —
                # no value to guard and no offset advance (matching how
                # construction / extraction skip a Unit field).
                continue
            # Through the ONE layout (`vera.wasm.helpers.field_layout`), which
            # is the rule `_translate_constructor_call` lays the object out by:
            # a decomposition with its own copy of the sizes could read a
            # component at an offset construction never wrote it to (#1466).
            field_offset, offset = field_layout(offset, wt)

            parts = self._refinement_guard_parts(comp_te)
            resolved = self._resolve_type_alias(comp_te)
            is_nat = (parts is None
                      and isinstance(resolved, ast.NamedType)
                      and resolved.name == "Nat")
            # A nested component may be a tuple OR a refinement over a tuple
            # (`Tuple<Pair, Int>` where `Pair = { @Tuple<PosInt, Int> | P }`) —
            # `_resolve_tuple_type` unwraps both, so its inner components are
            # guarded recursively (CR PR-review).  When the component IS a
            # refinement, `parts` is non-None (its top-level predicate is
            # guarded by the caller) yet it is still yielded as nested so the
            # caller reaches the inner tuple.
            is_nested = (not is_nat
                         and self._resolve_tuple_type(comp_te) is not None)
            if parts is None and not is_nat and not is_nested:
                continue

            guard: tuple[ast.Expr, str] | None = parts
            if guard is None and is_nat:
                guard = (
                    self._built(ast.BinaryExpr(
                        op=ast.BinOp.GE,
                        left=self._built(ast.SlotRef(
                            type_name="Nat", type_args=None, index=0), NAT),
                        right=self._built(ast.IntLit(value=0), INT)), BOOL),
                    "Nat",
                )
            yield _ComponentGuardSite(
                index=index,
                field_offset=field_offset,
                # The component's representation, WHOLE.  This used to yield
                # the ptr half of a pair on the belief that "a Vera string /
                # array is self-describing from its pointer"; it is not —
                # `_translate_slot_ref` reads a pair's length from the local
                # AFTER its pointer, so binding one local handed the
                # predicate the pointer and whatever local came next, and
                # `Tuple("x", 1)` into a `@Tuple<NonEmpty, Int>` trapped on a
                # value its refinement admits (#1466).
                wt=wt,
                guard=guard,
                nested=comp_te if is_nested else None,
            )

    def _emit_component_refinement_guards(
        self,
        ctx: WasmContext,
        sig_text: str,
        te: ast.TypeExpr,
        value_local: int,
        env: WasmSlotEnv,
        role: str,
        _depth: int = 0,
        _at: ast.TypeExpr | None = None,
        _path: tuple[str, ...] = (),
    ) -> list[str]:
        """Per-component refinement / ``@Nat`` runtime guards for a boundary
        **tuple** value (#746, PR-review-found FFI gap).

        *sig_text* is the rendered signature the violation message names —
        ``ast.format_fn_signature(decl)`` for a named function, the
        ``fn(… -> …)`` rendering for a closure (#1235).  A pre-rendered
        string rather than the declaration itself, because an ``AnonFn``
        has no ``FnDecl`` to format and the two callers already build the
        same text for their top-level guards.

        The top-level param / return guard (``_refinement_guard_parts``) fires
        only when the boundary *type itself* is a refinement; a
        ``Tuple<PosInt, Int>`` parameter carries no top-level refinement, so its
        refined *components* would cross a ``public`` / FFI boundary unchecked
        even though the verifier *assumes* each component satisfies its
        refinement (the ``_term_source_fact`` projection fact backing the R1
        param-assume).  An external caller passing ``Tuple(-5, 3)`` into a
        ``Tuple<PosInt, Int>`` boundary would otherwise launder a violating
        component into a Tier-1-clean callee.

        This descends the tuple layout — via ``_tuple_component_guard_sites``,
        the ONE decomposition the has-guardable predicate and the host-import
        pre-scan read too — loads each refined / ``@Nat`` component from the
        heap value, and guards it with the same ``$vera.contract_fail``
        predicate check the top-level guard uses, so the violating component
        traps at the boundary.  Recurses into nested tuples.

        Only ``Tuple`` is handled: its component types are recoverable directly
        from the declared ``type_args``.  A user ADT's refined field types need
        the generic substitution the guard layer does not carry (a refined ADT
        *field* is obligated statically at its construction site and tracked for
        a runtime guard separately) — so this never fabricates a guard it
        cannot ground in a declared component type.

        ``value_local`` is the tuple's heap pointer; it is transitively rooted
        (a parameter is shadow-pushed in the prologue, a return value is live on
        the operand stack) and the emitted predicate checks do not allocate, so
        the loaded components need no separate GC rooting.  Mirrors the offset
        algorithm in ``_translate_constructor_call`` exactly — the layout this
        decomposes is the one construction built.

        Every guard is recorded at the SIGNATURE's type (*_at*, the
        outermost *te*) with the component's path below it — ``Tuple.<k>``
        per level, a nested tuple's components one level further down — so
        the record tells each component's check from the top-level one and
        from its siblings' (PR #1630 review)."""
        at = te if _at is None else _at
        instrs: list[str] = []
        for site in self._tuple_component_guard_sites(te, _depth):
            path = (*_path, f"Tuple.{site.index}")
            # Materialise the component's WHOLE representation into the
            # local(s) its slot binds — one for a scalar or a handle, two
            # consecutive i32s for a `(ptr, len)` pair (#1466).  The binding
            # is derived from the type rather than from this emitter's own
            # convention, which is what a guard reading a pair's pointer as
            # if it were the value cost.
            binding = bind_slot_value_from_field(
                ctx.alloc_local, site.wt, value_local, site.field_offset)
            instrs.extend(binding.load)

            # Guard the component's OWN predicate (a refined component) or the
            # bare-@Nat `>= 0`, THEN — if it also wraps a tuple — recurse into
            # its inner components.  A refinement OVER a tuple does both: its
            # top-level predicate here, its inner components via the recursion.
            if site.guard is not None:
                predicate, base_name = site.guard
                msg = (
                    f"Refinement violation in {sig_text}\n"
                    f"  {role} (tuple component): "
                    f"{ast.format_expr(predicate)} failed"
                )
                guard = self._emit_refinement_check(
                    ctx, predicate, base_name, binding.slot_local, msg, env,
                    row=ctx.obligations.row(at, "refine_bind", path,
                                            self._boundary_evaluation(role)),
                    at=at, path=path)
                if guard is not None:
                    instrs.extend(guard)
            if site.nested is not None:
                instrs.extend(self._emit_component_refinement_guards(
                    ctx, sig_text, site.nested, binding.slot_local, env, role,
                    _depth + 1, _at=at, _path=path))
        return instrs

    def _signature_refinement_predicates(
        self, sig: ast.FnDecl | ast.AnonFn,
    ) -> Iterator[ast.Expr]:
        """Every refinement predicate LOWERED as a boundary guard for *sig*.

        THE derivation the host-import pre-scans consume (#1210 rounds 5 and
        7), stated once against the emitters it must equal and living beside
        them.  A parameter or return type that resolves to a `{ @Base | P }`
        refinement has `P` emitted as a runtime guard in the prologue /
        epilogue, so a `handle[State<T>]` or a host-imported builtin written
        in `P` is LOWERED here — `type Big = { @Int | nat_to_int(
        handle[State<Nat>] … ) > 0 && @Int.0 > 5 }` used as a parameter type
        died at whole-module WAT with `unknown func $vera.state_push_Nat`,
        from a check-green program.  The predicate is reached through the
        ALIAS table rather than structurally from the signature's `TypeExpr`,
        which is why no amount of walking the AST from the body finds it.

        Round 5 enumerated only a named `FnDecl`'s own params and return.  The
        guard emitters are reached from three further routes, all of which
        lowered predicates this never registered:

        * a TUPLE PARAMETER's components (`functions.py` ->
          `_emit_component_refinement_guards`) — `fn f(@Tuple<Big, Int> …)`;
        * a TUPLE RETURN's components (`_compile_postconditions`) —
          `fn f(… -> @Tuple<Big, Int>)`;
        * an `AnonFn`'s refined params and return (`closures.py`) —
          `fn(@Big -> @Int)` and `fn(@Int -> @Big)` behind an `apply_fn`.

        All four routes are enumerated here now, through the same helpers the
        emitters call: `_refinement_guard_parts` for a top-level refinement
        (so the two bails below are ITS bails, not a copy of them — a
        nested-refinement base is an E618 with no guard, an erased base emits
        no guard) and `_tuple_component_guard_sites` for the decomposition (so
        the depth cap, the `@Unit`-component skip and the nested recursion are
        the emitter's own).  Registration must equal what is emitted, not
        exceed it: an import declared for a guard that is never emitted is a
        host obligation nothing calls.

        COMPONENT decomposition applies to a closure signature as well as a
        named one (#1235).  It was a `FnDecl`-only leg for exactly as long as
        the closure path emitted top-level formal / return guards only —
        enumerating a closure's tuple components then would have registered
        families no lowering asked for.  `_compile_lifted_closure` now
        consumes the same `_tuple_component_guard_sites` decomposition the
        named path consumes, so emitter and registration flip together and
        this walks every signature the same way.
        """
        for te in (*sig.params, sig.return_type):
            parts = self._refinement_guard_parts(te)
            if parts is not None:
                yield parts[0]
            # #1430: and each ELEMENT predicate, through the emitter's own
            # classification, for the same reason the components are here —
            # a predicate reached only by the element walk is invisible to
            # the structural scan of the body, so an import or a handler it
            # needs would be lowered against nothing the module declares
            # (CodeRabbit, PR #1447).  All-or-nothing in the emitter means
            # all-or-nothing here: `_element_guard_parts` returns the empty
            # list for a carrier no guard is emitted for, so registration
            # equals what is emitted rather than exceeding it.
            for site in self._element_guard_parts(te):
                yield site.predicate
            yield from self._component_guard_predicates(te)

    def _component_guard_predicates(
        self, te: ast.TypeExpr, _depth: int = 0,
    ) -> Iterator[ast.Expr]:
        """The predicates `_emit_component_refinement_guards` would lower for
        *te*, in its own order — the enumeration half of that emitter, walking
        the same `_tuple_component_guard_sites` decomposition to the same depth
        cap.  A bare-`@Nat` component's synthesized `>= 0` is included: it
        registers nothing, but it IS lowered, and enumerating exactly the
        emitted set is what makes the two provably co-extensive."""
        for site in self._tuple_component_guard_sites(te, _depth):
            if site.guard is not None:
                yield site.guard[0]
            if site.nested is not None:
                yield from self._component_guard_predicates(
                    site.nested, _depth + 1)

    def _displayed_decl(self, decl: ast.FnDecl) -> ast.FnDecl:
        """*decl* under the name a runtime message shows for it (#1694)."""
        shown = self._display_fn_name(decl.name)
        if shown == decl.name:
            return decl
        import dataclasses
        return dataclasses.replace(decl, name=shown)

    def _format_contract_message(
        self,
        decl: ast.FnDecl,
        contract: ast.Requires | ast.Ensures,
    ) -> str:
        """Build a human-readable contract failure message string.

        For a Requires:
          Precondition violation in clamp(@Int, @Int, @Int -> @Int)
            requires(@Int.1 <= @Int.2) failed

        For an Ensures:
          Postcondition violation in double(@Int -> @Int)
            ensures(@Int.result >= 0) failed
        """
        if isinstance(contract, ast.Requires):
            kind = "Precondition"
            clause = "requires"
        else:
            kind = "Postcondition"
            clause = "ensures"
        sig = ast.format_fn_signature(self._displayed_decl(decl))
        expr_text = ast.format_expr(contract.expr)
        return f"{kind} violation in {sig}\n  {clause}({expr_text}) failed"

    def _format_refinement_message(
        self,
        decl: ast.FnDecl,
        te: ast.TypeExpr,
        role: str,
    ) -> str:
        """Build a refinement-violation message for a runtime guard (#746).

        e.g. ``Refinement violation in clamp(@Int -> @Percentage)
        / return value: @Int.0 >= 0 && @Int.0 <= 100 failed``.  *role* is
        ``"parameter"`` or ``"return value"``.
        """
        sig = ast.format_fn_signature(self._displayed_decl(decl))
        parts = self._refinement_guard_parts(te)
        pred_text = ast.format_expr(parts[0]) if parts is not None else "?"
        return (
            f"Refinement violation in {sig}\n"
            f"  {role}: {pred_text} failed"
        )

    def _compile_preconditions(
        self,
        ctx: WasmContext,
        decl: ast.FnDecl,
        env: WasmSlotEnv,
    ) -> list[str]:
        """Compile runtime precondition checks.

        Non-trivial requires() clauses are compiled as:
            [condition]
            i32.eqz
            if
              i32.const <msg_ptr>
              i32.const <msg_len>
              call $vera.contract_fail
              unreachable  ;; trap on precondition violation
            end
        """
        instrs: list[str] = []
        for contract in decl.contracts:
            if not isinstance(contract, ast.Requires):
                continue
            if self._is_trivial_contract(contract):
                continue

            # Translate the precondition expression
            cond_instrs = ctx.translate_expr(contract.expr, env)
            if cond_instrs is None:
                # Can't compile this contract — skip silently
                # (verifier already classified it as Tier 3)
                continue

            instrs.extend(cond_instrs)
            instrs.append("i32.eqz")
            instrs.append("if")

            # Report which contract failed before trapping
            msg = self._format_contract_message(decl, contract)
            instrs.extend(
                f"  {i}" for i in ctx._emit_trap(
                    "codegen/contracts.py:_compile_preconditions",
                    row=ctx._row(contract, "requires"), message=msg))
            instrs.append("end")
        return instrs

    @staticmethod
    def _boundary_evaluation(role: str) -> Evaluation:
        """The evaluation a boundary guard's rows are of (#1695): a
        parameter's at the callee's entry, a return value's at the return."""
        return RETURN if role == "return value" else ENTRY

    @staticmethod
    def _return_boundary_rows(
        ctx: WasmContext, return_te: ast.TypeExpr,
    ) -> tuple[bool, bool]:
        """Whether the obligation table lists a guardable tuple-component
        row, and a guardable element row, at the return type (#1695): what
        the return epilogue has to guard beside the top-level predicate."""
        rows = [row for row in ctx.obligations.rows_of(
                    return_te, "refine_bind", None, RETURN)
                if row.path and row.guard.check]
        components = any(row.path[-1].startswith("Tuple.") for row in rows)
        elements = any(not row.path[-1].startswith("Tuple.") for row in rows)
        return components, elements

    def _compile_postconditions(
        self,
        ctx: WasmContext,
        decl: ast.FnDecl,
        env: WasmSlotEnv,
        ret_wt: str | None,
    ) -> list[str]:
        """Compile runtime postcondition checks.

        For functions returning a value:
            local.set $result_tmp    ;; save body result
            [condition with @T.result → local.get $result_tmp]
            i32.eqz
            if
              unreachable            ;; trap on postcondition violation
            end
            local.get $result_tmp    ;; push result back

        For Unit-returning functions, no result to save/restore.
        """
        # Collect non-trivial ensures clauses
        ensures_clauses: list[ast.Ensures] = []
        for contract in decl.contracts:
            if isinstance(contract, ast.Ensures):
                if not self._is_trivial_contract(contract):
                    ensures_clauses.append(contract)

        # #746: a refined return type is an implicit postcondition on the
        # result — guarded here alongside the explicit ensures, so a function
        # returning a refinement-violating value traps even with trivial
        # ensures.
        refined_ret = self._refinement_guard_parts(decl.return_type)
        # #746 PR-review: a tuple return with refined / @Nat *components* but no
        # top-level refinement still needs per-component exit guards, so don't
        # short-circuit on `refined_ret is None` alone.
        # #1695: the table's return rows decide whether the epilogue has a
        # component or an element to guard.
        ret_components, ret_elements = self._return_boundary_rows(
            ctx, decl.return_type)

        if (not ensures_clauses and refined_ret is None
                and not ret_components and not ret_elements):
            return []

        # Pair returns (String/Array) don't support general ensures checks
        # — can't bind `@T.result` to a two-value result.  A refinement guard
        # does work over one, because the value is spilled into the two
        # CONSECUTIVE locals its slot binds — the pointer and, at `ptr + 1`,
        # the length `_translate_slot_ref` reads — so a refined String *or*
        # Array return IS guarded.  `_refinement_guard_parts` resolves the
        # canonical base name for a collection base too, so a `@NonEmptyArray`
        # return is guarded here despite being Tier-3 *statically* (#746) —
        # see test_array_return_guard_traps_on_empty.
        if ret_wt == "i32_pair":
            if refined_ret is None and not ret_elements:
                return []
            spill = bind_slot_value_from_stack(ctx.alloc_local, "i32_pair")
            ptr_l, len_l = spill.locals
            pair_guard: list[str] = []
            # #1430: elements FIRST.  A refinement over an array may read its
            # elements (`{ @Array<PosInt> | array_length(...) > 0 }` does not,
            # but one that indexes would), so establish them before the
            # top-level predicate — the same ordering the tuple path uses for
            # the same reason.
            pair_guard.extend(self._emit_element_guards(
                ctx, ast.format_fn_signature(decl), decl.return_type,
                ptr_l, len_l, env, "return value"))
            if refined_ret is not None:
                predicate, base_name = refined_ret
                msg = self._format_refinement_message(
                    decl, decl.return_type, "return value")
                top = self._emit_refinement_check(
                    ctx, predicate, base_name, ptr_l, msg, env,
                    row=ctx._row(decl.body, "refine_bind", evaluation=RETURN),
                    at=decl.return_type)
                if top is None and not pair_guard:
                    return []
                if top is not None:
                    pair_guard.extend(top)
            if not pair_guard:
                return []
            # Result is (ptr, len) with len on top of the stack.
            return [*spill.load, *pair_guard, *spill.push]

        instrs: list[str] = []

        if ret_wt is not None:
            # Function returns a value — save it to a temp local
            result_local = ctx.alloc_local(ret_wt)
            ctx.set_result_local(result_local)
            instrs.append(f"local.set {result_local}")

            # #746: emit the refined-return guard BEFORE the explicit ensures
            # — an `ensures(...)` may depend on the return's refinement
            # invariant (e.g. divide by `@NonZero.result`), so the guard must
            # establish it first and report the boundary violation via
            # $vera.contract_fail rather than letting the postcondition trap on
            # the bad value (symmetric with the param-guard ordering in
            # functions.py).
            # #746 PR-review: per-component boundary guards for a tuple return —
            # symmetric with the tuple param guards in functions.py.  A
            # `fn -> Tuple<PosInt, Int>` whose body yields a refinement-
            # violating component traps here rather than handing a Tier-1-
            # violating tuple back across the boundary.  Returns no instructions
            # for a non-tuple return, so this is a no-op for ordinary returns.
            # Emitted BEFORE the top-level refined-return guard: a refinement
            # OVER a tuple has its predicate potentially read the components, so
            # establish those first (mirrors the param-guard order, CR).
            instrs.extend(self._emit_component_refinement_guards(
                ctx, ast.format_fn_signature(decl), decl.return_type,
                result_local, env, "return value"))

            # #1430: a `Map` or `Set` return is ONE i32 handle, so it never
            # reaches the `i32_pair` branch above — and `ret_elements` keeps
            # this path alive for it, so without this the verifier could
            # record a guarded return obligation that no emitted check backs
            # (CodeRabbit, PR #1447).  `None` for the length is what tells
            # the emitter to project the handle first.
            instrs.extend(self._emit_element_guards(
                ctx, ast.format_fn_signature(decl), decl.return_type,
                result_local, None, env, "return value"))

            if refined_ret is not None:
                predicate, base_name = refined_ret
                msg = self._format_refinement_message(
                    decl, decl.return_type, "return value")
                guard = self._emit_refinement_check(
                    ctx, predicate, base_name, result_local, msg, env,
                    row=ctx._row(decl.body, "refine_bind", evaluation=RETURN),
                    at=decl.return_type)
                if guard is not None:
                    instrs.extend(guard)

            for ensures in ensures_clauses:
                cond_instrs = ctx.translate_expr(ensures.expr, env)
                if cond_instrs is None:
                    # Can't compile — skip
                    continue
                instrs.extend(cond_instrs)
                instrs.append("i32.eqz")
                instrs.append("if")

                msg = self._format_contract_message(decl, ensures)
                instrs.extend(
                    f"  {i}" for i in ctx._emit_trap(
                        "codegen/contracts.py:_compile_postconditions",
                        row=ctx._row(ensures, "ensures"), message=msg))
                instrs.append("end")

            # Push result back
            instrs.append(f"local.get {result_local}")
        else:
            # Unit return — no result to save, just check
            for ensures in ensures_clauses:
                cond_instrs = ctx.translate_expr(ensures.expr, env)
                if cond_instrs is None:
                    continue
                instrs.extend(cond_instrs)
                instrs.append("i32.eqz")
                instrs.append("if")

                msg = self._format_contract_message(decl, ensures)
                instrs.extend(
                    f"  {i}" for i in ctx._emit_trap(
                        "codegen/contracts.py:_compile_postconditions",
                        row=ctx._row(ensures, "ensures"), message=msg))
                instrs.append("end")

        return instrs

    @staticmethod
    def _is_trivial_contract(contract: ast.Contract) -> bool:
        """Check if a contract is trivially true (literal true).

        Trivial contracts are skipped — no runtime check needed.
        """
        if isinstance(contract, ast.Requires):
            return isinstance(contract.expr, ast.BoolLit) and contract.expr.value
        if isinstance(contract, ast.Ensures):
            return isinstance(contract.expr, ast.BoolLit) and contract.expr.value
        return False

    def _snapshot_old_state(
        self,
        ctx: WasmContext,
        decl: ast.FnDecl,
    ) -> list[str]:
        """Emit instructions to snapshot state at function entry for old().

        Walks ensures clauses to find old(State<T>) references.
        For each unique State<T>, calls the host state_get import and
        saves the result to a temp local. Registers the mapping on ctx
        so translate_expr can resolve OldExpr later.

        Returns WASM instructions (call + local.set) to insert after
        preconditions and before the function body.  The snapshot calls the
        cell's `state_get`, so it records the cell on *ctx*, whose record
        declares it (#1744); its local's width is the cell's own, derived
        from the type the `old()` names.
        """
        old_types = self._find_old_state_types(decl)
        if not old_types:
            return []

        instrs: list[str] = []
        old_locals: dict[str, int] = {}

        for type_name in sorted(old_types):
            type_arg = old_types[type_name]
            # The WASM type for this State<T>: the cell's width, the one
            # `_declare_state_cell` declares its imports at.
            wasm_t = self._type_expr_to_wasm_type(type_arg)
            if wasm_t is None or wasm_t == "unsupported":
                continue
            # Allocate a temp local for the snapshot
            local_idx = ctx.alloc_local(wasm_t)
            # Emit: call $vera.state_get_<Type> ; local.set <idx>.
            # #914: mangle so a composite State<T> old()-read matches the
            # mangled import identifier emitted by `assembly.py`.
            instrs.append(f"call $vera.state_get_{mangle_type_name(type_name)}")
            instrs.append(f"local.set {local_idx}")
            ctx._use_cell(CellNames(
                family=type_name, base=self._family_base_te(type_arg),
                type_expr=type_arg))
            old_locals[type_name] = local_idx

        if old_locals:
            ctx.set_old_state_locals(old_locals)

        return instrs

    def _find_old_state_types(
        self, decl: ast.FnDecl,
    ) -> dict[str, ast.TypeExpr]:
        """Find every State<T> cell old() reads in the ensures clauses.

        Walks each non-trivial ensures expression looking for OldExpr nodes.
        Returns each cell's family, e.g. ``"Int"``, with the type the first
        `old()` of it names.
        """
        types: dict[str, ast.TypeExpr] = {}
        for contract in decl.contracts:
            if not isinstance(contract, ast.Ensures):
                continue
            if self._is_trivial_contract(contract):
                continue
            self._collect_old_types(contract.expr, types)
        return types

    def _collect_old_types(
        self, expr: ast.Expr, types: dict[str, ast.TypeExpr],
    ) -> None:
        """Recursively collect State<T> cells from OldExpr nodes."""
        if isinstance(expr, ast.OldExpr):
            # Key the snapshot set by the resolved cell FAMILY — matches
            # the `_translate_old_expr` read and the cell's declaration, so
            # `old(State<Count>)` snapshots (and finds) the `Nat` family
            # (#1205) and `old(State<MaybeInt>)` the `Option<Int>` one
            # (#1209).  The fallback for a resolution that names no family is
            # derived inside `_family_name_te`, so the two sides cannot pass
            # different ones.
            type_arg = state_type_arg(expr.effect_ref)
            types.setdefault(self._family_name_te(type_arg), type_arg)
            return
        # Walk child expressions
        for child in self._expr_children(expr):
            self._collect_old_types(child, types)

    @staticmethod
    def _expr_children(expr: ast.Expr) -> list[ast.Expr]:
        """Return direct child expressions for AST walking."""
        children: list[ast.Expr] = []
        if isinstance(expr, ast.BinaryExpr):
            children.extend([expr.left, expr.right])
        elif isinstance(expr, ast.UnaryExpr):
            children.append(expr.operand)
        elif isinstance(expr, ast.FnCall):
            children.extend(expr.args)
        elif isinstance(expr, ast.IfExpr):
            children.append(expr.condition)
        elif isinstance(expr, ast.NewExpr):
            pass  # No child expressions to walk
        elif isinstance(expr, ast.OldExpr):
            pass  # Already handled by caller
        return children

    # -----------------------------------------------------------------
    # Runtime decreases guard (#1172)
    # -----------------------------------------------------------------

    def _dec_translate_measure(
        self,
        ctx: WasmContext,
        contract: ast.Decreases,
        env: WasmSlotEnv,
    ) -> list[tuple[list[str], str | None]] | None:
        """Translate every measure component to value-producing WAT.

        Each component is ``(instrs, compare)``: *instrs* leave an i64 on
        the stack, and *compare* is None for a scalar component, which is
        compared by value.  An ADT component's i64 is its pointer (zero-
        extended, so it rides the chain's i64 slot), and *compare* names
        the helper that ranks a new pointer against an old one
        (:meth:`_dec_rank_helper`, #1883): the value is never ranked on its
        own, so evaluating the measure walks nothing.  Snapshots the
        rank-helper accumulator up front and restores it on EVERY failure,
        so a partial translation never leaves committed helpers with no
        guard using them.  Shared by the entry check and the self-tail
        site check — the single home for the translate/rank/rollback
        discipline (PR #1179 review).
        """
        comps: list[tuple[list[str], str | None]] = []
        helpers_snapshot = dict(self._dec_rank_helpers)
        for expr in contract.exprs:
            instrs = ctx.translate_expr(expr, env)
            if instrs is None:
                self._dec_rank_helpers = helpers_snapshot
                return None
            wt = ctx._expr_width(expr)
            if wt == "i64":
                comps.append((instrs, None))
                continue
            # An i32 component is an ADT pointer (E127 rejects Bool/Byte
            # measures at check time): rank it by structural size.
            adt_name = self._dec_measure_adt_name(expr)
            if adt_name is None:
                self._dec_rank_helpers = helpers_snapshot
                return None
            compare_fn = self._dec_rank_helper(adt_name)
            if compare_fn is None:
                self._dec_rank_helpers = helpers_snapshot
                return None
            comps.append(([*instrs, "i64.extend_i32_u"], compare_fn))
        return comps

    @staticmethod
    def _dec_lex_ok(
        measured: list[int],
        previous: list[str],
        verdicts: list[int | None],
    ) -> list[str]:
        """The lexicographic decrease test over the components (#1172).

        ``ok_k = (lt_k) || (eq_k && ok_{k+1})``, the last component strict
        only, built innermost-first so the chain is straight-line stack
        code.  A scalar component reads ``lt`` as ``new < old && new >= 0``
        and ``eq`` as ``new == old``, *previous[k]* being the instruction
        that pushes the old value.  An ADT component reads both off the
        verdict its compare helper left in local *verdicts[k]* (-1, 0 or
        1, the sign of ``size(new) - size(old)``): a size is at least 1,
        so ``size(new) < size(old)`` is the whole of its ``lt``.
        """
        n = len(measured)

        def _lt(k: int) -> list[str]:
            verdict = verdicts[k]
            if verdict is not None:
                return [f"  local.get {verdict}", "  i32.const -1", "  i32.eq"]
            return [
                f"  local.get {measured[k]}",
                f"  {previous[k]}",
                "  i64.lt_s",
                f"  local.get {measured[k]}",
                "  i64.const 0",
                "  i64.ge_s",
                "  i32.and",
            ]

        def _eq(k: int) -> list[str]:
            verdict = verdicts[k]
            if verdict is not None:
                return [f"  local.get {verdict}", "  i32.eqz"]
            return [
                f"  local.get {measured[k]}",
                f"  {previous[k]}",
                "  i64.eq",
            ]

        def _ok(k: int) -> list[str]:
            if k == n - 1:
                return _lt(k)
            return [*_lt(k), *_eq(k), *_ok(k + 1), "  i32.and", "  i32.or"]

        return _ok(0)

    def _compile_decreases_entry(
        self,
        ctx: WasmContext,
        decl: ast.FnDecl,
        env: WasmSlotEnv,
    ) -> tuple[list[str], list[str], list[str], list[str] | None]:
        """Compile the entry check-and-set of the termination guard (#1172).

        For a function carrying a ``decreases`` clause, emits at entry:

        1. save this function's guard globals into fresh locals,
        2. evaluate every measure component (an ADT component as its
           pointer, ranked only against another, :meth:`_dec_rank_helper`),
        3. if a previous activation is live, trap through
           ``$vera.contract_fail`` unless the components decrease
           lexicographically while staying non-negative — the runtime
           mirror of ``_verify_decreases``'s Z3 rule
           (``new < old && new >= 0``, ADTs by structural size), extended
           componentwise per spec §5.6.1's lexicographic tuples,
        4. record this activation's components as the new baseline.

        Returns ``(head_instrs, entry_instrs, restore_instrs,
        self_tail_prefix)``.  The head (empty unless the measure has an
        ADT component) runs first in the function, before the
        preconditions: it reads and clears the flag a self-tail hop sets.
        The restores run at every non-trap exit (`_compile_fn` places
        them after the postconditions).  ``self_tail_prefix`` keeps TCO
        alive for SELF-recursive tail calls — the #517 property the
        documented pure-iteration idiom depends on: prepended before a
        ``return_call`` back into this function, it captures the
        argument values into locals, evaluates the measure over them,
        traps unless the hop lexicographically decreases against this
        activation's live globals, restores this activation's saved
        state (its frame is about to be elided — the `$gc_sp` pattern),
        and re-pushes the arguments for the transfer; the callee's entry
        then re-baselines from the outer state, so the chain rides the
        site checks with no frame growth.  ``None`` when a piece is
        untranslatable — `_compile_fn` then demotes that function's
        self-tail ``return_call``s to plain calls, where the entry check
        covers every hop (correct, at native-stack depth).  A tail call
        to a DIFFERENT guarded function is always demoted (the mutual-
        tail corner: with the frame elided there is no placement of the
        restore that neither erases the chain nor leaks it), and a tail
        call to an unguarded target just prepends the restores.

        A measure component the backend cannot translate produces no
        guard (``([], [], [], None)``): the static tier has already disclosed the
        obligation, and a partial guard would claim a check it does not
        perform.  Per-function state lives in module globals
        (``$dec_prev_<fn>_<k>`` / ``$dec_active_<fn>``, emitted by
        assembly from ``_dec_guard_fns``); chains are per function, so
        distinct guarded functions never compare measures across
        namespaces.
        """
        contract = next(
            (c for c in decl.contracts
             if isinstance(c, ast.Decreases) and c.exprs),
            None,
        )
        if contract is None:
            return [], [], [], None
        # An Exn-declaring function gets no guard: a WASM `throw`
        # unwinds past the trailing exit restores, leaving
        # `$dec_active_<fn>` set and `$dec_prev_<fn>_<k>` holding the
        # aborted activation's measure, so a later unrelated call would
        # compare against that stale baseline and trap a terminating
        # program.  The per-activation baseline lives in the callee's
        # locals, so no handler-side restore can reconstruct it.  No
        # guard rather than a leaky one — the static tier keeps the
        # obligation disclosed (PR #1179 review).
        # #1695: the table's row decides: a `decreases` on an `Exn` row, or
        # with a component code generation cannot rank, is unguardable.
        if not ctx._checked(ctx._row(contract, "decreases")):
            return [], [], [], None

        name = decl.name
        # #1695: the measure's operations at the entry evaluation read the
        # rows of that evaluation.
        with ctx._evaluating(MEASURE):
            maybe_components = self._dec_translate_measure(ctx, contract, env)
        if maybe_components is None:
            return [], [], [], None
        comp_values = [instrs for instrs, _ in maybe_components]
        compares = [compare for _, compare in maybe_components]
        adt = [k for k, compare in enumerate(compares) if compare is not None]

        n = len(comp_values)
        saved_prev = [ctx.alloc_local("i64") for _ in range(n)]
        saved_active = ctx.alloc_local("i32")
        measured = [ctx.alloc_local("i64") for _ in range(n)]
        # #1883: an ADT component's baseline is the previous activation's
        # pointer, not its size.  The size is worked out only when a hop's
        # new value is not found a few levels below that pointer, and is
        # then kept beside it in `$dec_rank_<fn>_<k>` (-1 until known), so
        # each baseline is sized at most once however many calls are ranked
        # against it.  The pointer must stay a live object while it is a
        # baseline: it is this activation's own parameter (a measure's ADT
        # component is a parameter slot, `_dec_measure_adt_name`), which
        # the GC prologue roots for the activation's lifetime once the
        # function counts as allocating.  Without that root an activation
        # that no longer uses its parameter could let a collection free it
        # and reuse the block, and the search below it would read another
        # value's fields.
        saved_rank = {k: ctx.alloc_local("i64") for k in adt}
        verdicts: list[int | None] = [
            ctx.alloc_local("i32") if k in saved_rank else None
            for k in range(n)
        ]
        head: list[str] = []
        entered_by_hop: int | None = None
        if adt:
            ctx.needs_alloc = True
            # #1883: a self-tail hop's call-site check has already ranked
            # this activation's measure below the one it replaces, which
            # was itself ranked below the baseline the restored globals
            # now hold (at its own entry, or by the hop before it), and the
            # lexicographic order is transitive: the entry comparison
            # after a hop cannot trap, so it is skipped rather than ranked
            # against a baseline arbitrarily far above.  The flag is read
            # and cleared first thing, before a precondition could call
            # this function and see it.
            entered_by_hop = ctx.alloc_local("i32")
            head = [
                f"global.get $dec_hop_{name}",
                f"local.set {entered_by_hop}",
                "i32.const 0",
                f"global.set $dec_hop_{name}",
            ]

        entry: list[str] = []
        for k in range(n):
            entry.append(f"global.get $dec_prev_{name}_{k}")
            entry.append(f"local.set {saved_prev[k]}")
        for k in adt:
            entry.append(f"global.get $dec_rank_{name}_{k}")
            entry.append(f"local.set {saved_rank[k]}")
        entry.append(f"global.get $dec_active_{name}")
        entry.append(f"local.set {saved_active}")
        for k in range(n):
            entry.extend(comp_values[k])
            entry.append(f"local.set {measured[k]}")

        entry.append(f"local.get {saved_active}")
        if entered_by_hop is not None:
            entry.append(f"local.get {entered_by_hop}")
            entry.append("i32.eqz")
            entry.append("i32.and")
        entry.append("if")
        # An ADT component's verdict, and the size of the baseline if the
        # compare had to work it out, which the restore below hands back
        # to the activation that owns that baseline.
        for k in adt:
            entry.extend([
                f"  local.get {measured[k]}",
                "  i32.wrap_i64",
                f"  local.get {saved_prev[k]}",
                "  i32.wrap_i64",
                f"  local.get {saved_rank[k]}",
                f"  call {compares[k]}",
                f"  local.set {saved_rank[k]}",
                f"  local.set {verdicts[k]}",
            ])
        # Lexicographic decrease against the saved previous components.
        entry.extend(self._dec_lex_ok(
            measured, [f"local.get {saved_prev[k]}" for k in range(n)],
            verdicts))
        entry.append("  i32.eqz")
        entry.append("  if")
        msg = (
            f"decreases() measure in '{name}' failed to decrease: the "
            f"termination metric must strictly decrease and stay "
            f"non-negative on every recursive call"
        )
        entry.extend(
            f"    {i}" for i in ctx._emit_trap(
                "codegen/contracts.py:_compile_decreases_entry",
                row=ctx._row(contract, "decreases"), message=msg))
        entry.append("  end")
        entry.append("end")

        for k in range(n):
            entry.append(f"local.get {measured[k]}")
            entry.append(f"global.set $dec_prev_{name}_{k}")
        for k in adt:
            entry.append("i64.const -1")
            entry.append(f"global.set $dec_rank_{name}_{k}")
        entry.append("i32.const 1")
        entry.append(f"global.set $dec_active_{name}")

        restore: list[str] = []
        for k in range(n):
            restore.append(f"local.get {saved_prev[k]}")
            restore.append(f"global.set $dec_prev_{name}_{k}")
        for k in adt:
            restore.append(f"local.get {saved_rank[k]}")
            restore.append(f"global.set $dec_rank_{name}_{k}")
        restore.append(f"local.get {saved_active}")
        restore.append(f"global.set $dec_active_{name}")

        self._dec_guard_fns[name] = n
        if adt:
            self._dec_adt_components[name] = tuple(adt)
            # The rank helpers this guard calls, so assembly emits a helper
            # only while a function that calls it survives: one dropped
            # after this point (a body skip, E602; a dangling caller, E620)
            # takes them with it, and a helper that names `$heap_ptr` and
            # the trap signal never reaches a module whose survivors
            # declare neither.
            called: set[str] = set()
            for compare in compares:
                if compare is not None:
                    called.add(compare)
                    called.add(
                        compare.replace("$dec_cmp_", "$dec_size_", 1))
            self._dec_fn_rank_helpers[name] = tuple(sorted(called))
        tail_prefix = self._dec_self_tail_prefix(ctx, decl, contract, restore)
        return head, entry, restore, tail_prefix

    def _dec_self_tail_prefix(
        self,
        ctx: WasmContext,
        decl: ast.FnDecl,
        contract: ast.Decreases,
        restore: list[str],
    ) -> list[str] | None:
        """The instruction prefix for a SELF-recursive ``return_call``.

        At the site, the callee's arguments are already on the operand
        stack in parameter order (a String/Array parameter as its
        ``ptr, len`` i32 pair; a Unit parameter contributes nothing).
        Capture them into fresh locals (popping in reverse), bind this
        function's parameter slot names to those locals, evaluate every
        measure component over that environment, and trap through
        ``$vera.contract_fail`` unless the components decrease
        lexicographically (and stay non-negative) against this
        function's LIVE chain globals — the previous activation's
        baseline, which for a self-tail site is this activation's own
        entry measure.  Then restore the saved guard state (the frame is
        about to be elided) and re-push the arguments.  Returns None
        when any parameter or measure shape is untranslatable; the
        caller demotes that site instead — never a partial check.
        """
        name = decl.name
        param_layout: list[tuple[str, list[int]]] = []
        capture_env = WasmSlotEnv()
        for param_te in decl.params:
            wt = self._type_expr_to_wasm_type(param_te)
            if wt == "unsupported":
                return None
            if wt is None:
                continue  # Unit — no operand-stack slot, no binder
            if wt == "i32_pair":
                ptr_l = ctx.alloc_local("i32")
                len_l = ctx.alloc_local("i32")
                locs = [ptr_l, len_l]
                bind = ptr_l
                kinds = "i32_pair"
            else:
                loc = ctx.alloc_local(wt)
                locs = [loc]
                bind = loc
                kinds = wt
            param_layout.append((kinds, locs))
            slot = self._type_expr_to_slot_name(param_te)
            if slot:
                capture_env = capture_env.push(slot, bind)

        # #1695: the prefix is rendered once and spliced at every
        # self-recursive tail call; its checks are rendered under the first
        # such call's evaluation, and `_compile_fn` re-keys each spliced
        # copy to its own call's rows (`WasmContext._rekey_checks`).
        first_call = ctx._first_self_tail_call(decl)
        if first_call is None:
            return None
        with ctx._evaluating(("measure_call", first_call.node_id)):
            prefix_row = ctx._row(contract, "decreases")
            if prefix_row is None:
                # The table lists no re-evaluation: the function runs a
                # check after its body, so no self tail call transfers and
                # the prefix would never be spliced.
                return None
            maybe_components = self._dec_translate_measure(
                ctx, contract, capture_env,
            )
            if maybe_components is None:
                return None
            comp_values = [instrs for instrs, _ in maybe_components]
            compares = [compare for _, compare in maybe_components]

        n = len(comp_values)
        measured = [ctx.alloc_local("i64") for _ in range(n)]
        verdicts: list[int | None] = [
            ctx.alloc_local("i32") if compare is not None else None
            for compare in compares
        ]

        prefix: list[str] = []
        # Capture: pop in reverse parameter order (a pair pops len, ptr).
        for _kinds, locs in reversed(param_layout):
            for loc in reversed(locs):
                prefix.append(f"local.set {loc}")
        for k in range(n):
            prefix.extend(comp_values[k])
            prefix.append(f"local.set {measured[k]}")
        prefix.append(f"global.get $dec_active_{name}")
        prefix.append("if")
        # #1883: an ADT component's previous value is this activation's
        # own parameter, so the usual hop (to a field of it) is found at
        # the first level of the compare's search.  A size it works out
        # is dropped: the restore below hands the globals back to the
        # activation this one replaces.
        for k, compare in enumerate(compares):
            if compare is None:
                continue
            prefix.extend([
                f"  local.get {measured[k]}",
                "  i32.wrap_i64",
                f"  global.get $dec_prev_{name}_{k}",
                "  i32.wrap_i64",
                f"  global.get $dec_rank_{name}_{k}",
                f"  call {compare}",
                "  drop",
                f"  local.set {verdicts[k]}",
            ])
        prefix.extend(self._dec_lex_ok(
            measured, [f"global.get $dec_prev_{name}_{k}" for k in range(n)],
            verdicts))
        prefix.append("  i32.eqz")
        prefix.append("  if")
        msg = (
            f"decreases() measure in '{name}' failed to decrease: the "
            f"termination metric must strictly decrease and stay "
            f"non-negative on every recursive call"
        )
        # `_compile_fn` splices this prefix before every self-recursive
        # `return_call` — possibly never, possibly several times — and the
        # record counts every copy of its checks' markers, so each check in
        # it, this one and those its measure lowered, is recorded here once
        # and listed once per splice (#1479).
        prefix.extend(
            f"    {i}" for i in ctx._emit_trap(
                "codegen/contracts.py:_dec_self_tail_prefix",
                row=prefix_row, message=msg))
        prefix.append("  end")
        prefix.append("end")
        prefix.extend(restore)
        if any(compare is not None for compare in compares):
            # The callee's entry need not rank this hop again (see the
            # head `_compile_decreases_entry` builds).  Nothing runs
            # between this and the transfer but the `$gc_sp` restore.
            prefix.append("i32.const 1")
            prefix.append(f"global.set $dec_hop_{name}")
        # Re-push the arguments in parameter order for the transfer.
        for _kinds, locs in param_layout:
            for loc in locs:
                prefix.append(f"local.get {loc}")
        return prefix

    #: Field types that contribute nothing to a structural rank — safe to
    #: step over.  Everything else either recurses (a concrete layout
    #: ADT) or fails helper generation (see `_dec_rank_helper`).
    _DEC_SCALAR_FIELD_TYPES = frozenset(
        {"Int", "Nat", "Bool", "Float64", "Byte", "String", "Unit"},
    )

    @staticmethod
    def _dec_measure_adt_name(expr: ast.Expr) -> str | None:
        """The ADT layout key for an i32-valued measure component.

        A slot-reference measure — the dominant shape, ``decreases(
        @List.1)`` — carries its type name syntactically.  A
        PARAMETERIZED slot type (``@List<Int>.0``) is declined: the
        registered layout describes the generic shape, but concrete
        construction recomputes field offsets from the actual type
        arguments (an ``Int`` payload is an 8-byte i64, pushing the tail
        past the generic layout's offset), so a rank walk over the
        generic offsets reads a payload as a pointer.  Ranking those
        needs per-instantiation helpers (the ``$eq_<type>`` pattern);
        until then a generic-typed measure gets no guard rather than a
        wrong one.  Other ADT-valued expressions (a call returning an
        ADT) are likewise not yet rankable.
        """
        if isinstance(expr, ast.SlotRef) and "<" not in expr.type_name:
            return expr.type_name
        return None

    #: How many levels below the previous measure the compare helper looks
    #: for the new one before it ranks the two by size (#1883).  A self-
    #: recursive hop to a field is found at the first level, a hop through
    #: a constructor of another type (a tree's forest of children) at the
    #: second; each level costs the nodes above it again, so the depth is
    #: kept small and anything deeper is ranked by size.
    _DEC_SEARCH_DEPTH = 4

    def _dec_rank_helper(self, adt_name: str) -> str | None:
        """Emit (once) and name the rank-compare helper for *adt_name*.

        The order is the structural size spec §5.6.1(3) states: 1 for each
        constructor, summed over every field whose declared type is itself
        a layout-backed ADT; scalar fields contribute nothing.  Two
        helpers carry it (#1883), both loops, so a walk takes no stack
        however deep the structure:

        - ``$dec_size_<T>(root, target, limit) -> i64`` walks *root* with
          an explicit stack of ``(pointer, type, depth)`` entries kept
          above ``$heap_ptr`` (scratch nothing else uses while no
          allocation runs, the mark bitmap's region, grown with
          ``memory.grow``).  It expands the nodes above depth *limit*
          (unsigned, so -1 is none), and returns -1 as soon as a field of
          type ``T`` holds *target*, else the number of nodes it visited;
          with no limit that number is the size.
        - ``$dec_cmp_<T>(new, old, rank) -> (i32, i64)`` is the sign of
          ``size(new) - size(old)``, and the size of *old* when it is
          known (*rank* is the caller's cached one, -1 for none).  The same
          pointer is equal.  A *new* found strictly below *old* through
          fields, by an iterative deepening of up to
          :data:`_DEC_SEARCH_DEPTH` levels, is smaller: the field's
          subtree is one summand of *old*'s size, and *old* adds itself.
          Otherwise *old* is counted whole unless *rank* holds its size,
          and that walk looks for *new* at every depth (a find is smaller,
          as above); a *new* not found is sized and the two compared.  So
          every verdict is the one the sizes give, and only the cost
          depends on the search: a hop to a subterm at any depth costs the
          nodes the walk meets before it, and a hop to any other value the
          size of the new value, plus the old one's where it is not cached.

        A subterm found is the same object as part of *old*, read through
        a field of type ``T``, so its size is the size of that summand:
        the shortcut cannot disagree with the sizes.  Every type reachable
        through the fields must have a concrete layout; a parameterized
        field (the registered generic offsets are not authoritative for
        concrete construction, see :meth:`_dec_measure_adt_name`), a
        type-var or unknown field type, or a missing ``field_types`` fails
        the whole helper, and the measure gets no guard rather than a
        frozen or wrong-offset rank (both false-trapped genuinely
        shrinking programs: ch02_adt_recursive, ch02_adt_tuple_recursive).
        Returns None in that case.
        """
        mangled = mangle_type_name(adt_name)
        size_fn = f"$dec_size_{mangled}"
        cmp_fn = f"$dec_cmp_{mangled}"
        if cmp_fn in self._dec_rank_helpers:
            return cmp_fn
        # Every type reachable through the fields, `adt_name` first (index
        # 0), and per type and constructor the ADT fields to expand.
        order = [adt_name]
        index = {adt_name: 0}
        expand: list[tuple[int, int, list[tuple[int, int]]]] = []
        at = 0
        while at < len(order):
            layouts = self._adt_layouts.get(order[at])
            if not layouts:
                return None
            for _ctor_name, layout in sorted(
                layouts.items(), key=lambda kv: kv[1].tag,
            ):
                if not layout.field_offsets:
                    continue
                if (layout.field_types
                        and len(layout.field_types)
                        != len(layout.field_offsets)):
                    return None
                children: list[tuple[int, int]] = []
                for i, (offset, _wt) in enumerate(layout.field_offsets):
                    ftype = (
                        layout.field_types[i] if layout.field_types else None
                    )
                    if ftype in self._DEC_SCALAR_FIELD_TYPES:
                        continue  # contributes nothing to the rank
                    if (
                        ftype is None
                        or "<" in ftype
                        or ftype not in self._adt_layouts
                    ):
                        return None
                    if ftype not in index:
                        index[ftype] = len(order)
                        order.append(ftype)
                    children.append((offset, index[ftype]))
                if children:
                    expand.append((at, layout.tag, children))
            at += 1

        def _push(type_index: int) -> list[str]:
            """Push ``($c, type_index, $d + 1)``, growing memory first."""
            return [
                "local.get $sp",
                "i32.const 12",
                "i32.add",
                "memory.size",
                "i32.const 16",
                "i32.shl",
                "i32.gt_u",
                "if",
                "  i32.const 1",
                "  memory.grow",
                "  i32.const -1",
                "  i32.eq",
                "  if",
                *heap_trap("    ").splitlines(),
                "  end",
                "end",
                "local.get $sp",
                "local.get $c",
                "i32.store",
                "local.get $sp",
                f"i32.const {type_index}",
                "i32.store offset=4",
                "local.get $sp",
                "local.get $d",
                "i32.const 1",
                "i32.add",
                "i32.store offset=8",
                "local.get $sp",
                "i32.const 12",
                "i32.add",
                "local.set $sp",
            ]

        walk = [
            "global.get $heap_ptr",
            "local.tee $base",
            "local.set $sp",
            "local.get $root",
            "local.set $c",
            "i32.const -1",
            "local.set $d",
            *_push(0),
            "block $done",
            "  loop $next",
            "    local.get $sp",
            "    local.get $base",
            "    i32.eq",
            "    br_if $done",
            "    local.get $sp",
            "    i32.const 12",
            "    i32.sub",
            "    local.tee $sp",
            "    i32.load",
            "    local.set $p",
            "    local.get $sp",
            "    i32.load offset=4",
            "    local.set $ty",
            "    local.get $sp",
            "    i32.load offset=8",
            "    local.set $d",
            "    ;; dec-visit: one node counted",
            "    local.get $n",
            "    i64.const 1",
            "    i64.add",
            "    local.set $n",
            "    local.get $d",
            "    local.get $limit",
            "    i32.lt_u",
            "    if",
            "      local.get $p",
            "      i32.load",
            "      local.set $tag",
        ]
        for type_index, tag, children in expand:
            walk.extend([
                "      local.get $ty",
                f"      i32.const {type_index}",
                "      i32.eq",
                "      local.get $tag",
                f"      i32.const {tag}",
                "      i32.eq",
                "      i32.and",
                "      if",
            ])
            for offset, child_index in children:
                walk.extend([
                    "        local.get $p",
                    f"        i32.load offset={offset}",
                    "        local.set $c",
                ])
                if child_index == 0:
                    walk.extend([
                        "        local.get $c",
                        "        local.get $target",
                        "        i32.eq",
                        "        if",
                        "          i64.const -1",
                        "          return",
                        "        end",
                    ])
                walk.extend(f"        {i}" for i in _push(child_index))
            walk.append("      end")
        walk.extend([
            "    end",
            "    br $next",
            "  end",
            "end",
            "local.get $n",
        ])
        size_lines = [
            f"  (func {size_fn} (param $root i32) (param $target i32) "
            "(param $limit i32) (result i64)",
            *(f"    (local ${name} i32)"
              for name in ("base", "sp", "p", "ty", "d", "tag", "c")),
            "    (local $n i64)",
            *(f"    {i}" for i in walk),
            "  )",
        ]
        cmp_lines = [
            f"  (func {cmp_fn} (param $new i32) (param $old i32) "
            "(param $rank i64) (result i32 i64)",
            "    (local $d i32)",
            "    (local $prev i64)",
            "    (local $r i64)",
            "    local.get $new",
            "    local.get $old",
            "    i32.eq",
            "    if",
            "      i32.const 0",
            "      local.get $rank",
            "      return",
            "    end",
            "    i64.const 1",
            "    local.set $prev",
            "    i32.const 1",
            "    local.set $d",
            "    block $ranked",
            "      loop $deepen",
            "        local.get $old",
            "        local.get $new",
            "        local.get $d",
            f"        call {size_fn}",
            "        local.tee $r",
            "        i64.const -1",
            "        i64.eq",
            "        if",
            "          i32.const -1",
            "          local.get $rank",
            "          return",
            "        end",
            # Nothing at depth $d: the walk counted the whole of $old.
            "        local.get $r",
            "        local.get $prev",
            "        i64.eq",
            "        if",
            "          local.get $r",
            "          local.set $rank",
            "          br $ranked",
            "        end",
            "        local.get $r",
            "        local.set $prev",
            "        local.get $d",
            f"        i32.const {self._DEC_SEARCH_DEPTH}",
            "        i32.lt_u",
            "        if",
            "          local.get $d",
            "          i32.const 1",
            "          i32.add",
            "          local.set $d",
            "          br $deepen",
            "        end",
            "      end",
            "      local.get $rank",
            "      i64.const 0",
            "      i64.lt_s",
            "      if",
            # $old's size is not known, so it is counted whole: the walk
            # looks for $new at every depth on the way, and a find is a
            # subterm deeper than the search reached, smaller as before.
            "        local.get $old",
            "        local.get $new",
            "        i32.const -1",
            f"        call {size_fn}",
            "        local.tee $r",
            "        i64.const -1",
            "        i64.eq",
            "        if",
            "          i32.const -1",
            "          local.get $rank",
            "          return",
            "        end",
            "        local.get $r",
            "        local.set $rank",
            "      end",
            "    end",
            "    local.get $new",
            "    i32.const 0",
            "    i32.const -1",
            f"    call {size_fn}",
            "    local.tee $r",
            "    local.get $rank",
            "    i64.lt_s",
            "    if (result i32)",
            "      i32.const -1",
            "    else",
            "      local.get $r",
            "      local.get $rank",
            "      i64.gt_s",
            "    end",
            "    local.get $rank",
            "  )",
        ]
        self._dec_rank_helpers[size_fn] = "\n".join(size_lines)
        self._dec_rank_helpers[cmp_fn] = "\n".join(cmp_lines)
        return cmp_fn
