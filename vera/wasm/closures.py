"""Closure and anonymous function translation mixin for WasmContext."""

from __future__ import annotations

import re

from vera import ast, fold, naming, narrowing
from vera.skip import CodegenInvariantError, CodegenSkip
from vera.types import (
    AdtType,
    FunctionType,
    RefinedType,
    Type,
    base_type,
    contains_typevar,
)
from vera.wasm.helpers import (
    SlotValueBinding,
    WasmSlotEnv,
    _align_up,
    bind_slot_value_from_field,
    bind_slot_value_from_stack,
    field_layout,
    gc_shadow_push,
)

#: #1795: a closure struct's table index as its constructing function's
#: text holds it, until the module is assembled.  A closure's id is its
#: table position when every function that lifted one survives; a function
#: dropped afterwards (E620) takes its closures out of the table, and
#: `CodeGenerator._resolve_closure_indices` writes each token as the
#: position its closure ends at, in the module's code before the data
#: segments, which hold the program's strings, join it.
CLOSURE_INDEX_RE = re.compile(r"<closure:(\d+)>")


def closure_index_token(closure_id: int) -> str:
    """The token `CLOSURE_INDEX_RE` reads back, for *closure_id*."""
    return f"<closure:{closure_id}>"


class ClosuresMixin:
    """Mixin providing closure and anonymous function translation methods."""

    def _translate_anon_fn(
        self, expr: ast.AnonFn, env: WasmSlotEnv,
    ) -> list[str] | None:
        """Translate an anonymous function to a closure value (i32 pointer).

        Creates a heap-allocated closure struct:
          [func_table_idx: i32] [capture_0] [capture_1] ...

        Records the AnonFn for later lifting by codegen.py.
        """
        # Collect free variables (captures from enclosing scope)
        captures = self._collect_free_vars(expr)

        # Assign closure ID and register for later lifting, once per node:
        # a node this context already lifted reuses that copy (#1695).
        key = (expr.node_id if expr.node_id is not None
               else ("object", id(expr)))
        reused = self._lifted_closure_ids.get(key)
        if reused is not None:
            closure_id = reused
        else:
            closure_id = self._next_closure_id
            self._next_closure_id += 1
            self._pending_closures.append((expr, captures, closure_id))

        # Compute closure struct layout
        # offset 0: func_table_idx (i32, 4 bytes)
        # The env block is laid out by the SAME rule a constructed object is
        # (`helpers.field_layout`), rather than by a copy of its widths: a
        # pair capture (#535) is ptr + len, two consecutive 4-byte-aligned
        # i32 fields, and `_compile_lifted_closure` reads them back through
        # the same rule.
        field_offsets: list[tuple[int, str]] = []
        offset = 4  # skip func_table_idx
        for _tname, _idx, cap_wt in captures:
            field_off, offset = field_layout(offset, cap_wt)
            field_offsets.append((field_off, cap_wt))
        total_size = max(_align_up(offset, 8), 8)  # at least 8 bytes

        # Emit allocation + stores
        self.needs_alloc = True
        instructions: list[str] = []
        tmp = self.alloc_local("i32")

        # Allocate closure struct
        instructions.append(f"i32.const {total_size}")
        instructions.append("call $alloc")
        instructions.append(f"local.set {tmp}")
        instructions.extend(gc_shadow_push(tmp))

        # Store func_table_idx at offset 0.  #1795: written as a token the
        # assembled module resolves to the closure's table position, which
        # moves when a function dropped after this one compiled takes its
        # own closures out of the table.
        instructions.append(f"local.get {tmp}")
        instructions.append(f"i32.const {closure_index_token(closure_id)}")
        instructions.append("i32.store offset=0")

        # Store each captured value.  Pair captures (#535) live at
        # consecutive locals (env pushed `ptr_idx`; the matching `len`
        # is at `ptr_idx + 1`); the let-binding emit and the parameter
        # emit both use this convention.  We mirror it by writing two
        # i32 fields at `cap_offset` and `cap_offset + 4`.
        for i, (tname, cap_idx, cap_wt) in enumerate(captures):
            cap_offset, _wt = field_offsets[i]
            local_idx = env.resolve(tname, cap_idx)
            if local_idx is None:
                # Capture reference unresolvable: the translation rolls
                # back, and a copy this call registered goes with it, so
                # the node's next translation lifts it once.
                if reused is None:
                    self._pending_closures.pop()
                    self._next_closure_id -= 1
                return None
            if cap_wt == "i32_pair":
                # Store ptr at cap_offset
                instructions.append(f"local.get {tmp}")
                instructions.append(f"local.get {local_idx}")
                instructions.append(f"i32.store offset={cap_offset}")
                # Store len at cap_offset + 4
                instructions.append(f"local.get {tmp}")
                instructions.append(f"local.get {local_idx + 1}")
                instructions.append(f"i32.store offset={cap_offset + 4}")
            else:
                instructions.append(f"local.get {tmp}")
                instructions.append(f"local.get {local_idx}")
                store_op = (
                    "i64.store" if cap_wt == "i64"
                    else "f64.store" if cap_wt == "f64"
                    else "i32.store"
                )
                instructions.append(f"{store_op} offset={cap_offset}")

        # Leave closure pointer on stack
        instructions.append(f"local.get {tmp}")
        self._lifted_closure_ids[key] = closure_id
        return instructions

    def _refuse_widened_never_result(self, expr: ast.Expr) -> None:
        """Refuse *expr* where it gives a function whose result is `Never` to
        a position that expects one with a value (#1909).

        `fn(Int -> Never)` is a subtype of `fn(Int -> Int)` (spec §2.8), and
        its closure declares no result (`NEVER_REPRESENTATION`), while a call
        through the wider type names one.  An indirect call whose type is not
        the callee's traps, so the function that holds the position is
        refused by name instead of compiled to a module that traps.  Read of
        the position's target type, and of each arm against its join's."""
        own = self._type_of(expr)
        if not isinstance(
                base_type(own) if own is not None else None,
                (AdtType, FunctionType)):
            return
        wanted = [self._target_codegen_type_refined(expr)]
        sources = [expr]
        arms = narrowing.value_leaves(expr)
        if arms != (expr,):
            wanted.append(own)
            sources.extend(arms)
        for source in sources:
            ty = self._type_of(source)
            if any(self._widens_never_result(ty, w) for w in wanted):
                raise CodegenSkip(
                    source,
                    "a function whose result is Never, where a function "
                    "whose result has a value is expected")

    def _widens_never_result(
        self, given: object | None, wanted: object | None,
    ) -> bool:
        """Whether a value of type *given* read as a *wanted* holds, at a
        position the two share, a function whose result is `Never` that the
        reader calls for a value.  A parameter's two types change sides."""
        given = base_type(given) if isinstance(given, Type) else given
        wanted = base_type(wanted) if isinstance(wanted, Type) else wanted
        if isinstance(given, AdtType) and isinstance(wanted, AdtType):
            return any(
                self._widens_never_result(g, w)
                for g, w in zip(given.type_args, wanted.type_args))
        if not (isinstance(given, FunctionType)
                and isinstance(wanted, FunctionType)):
            return False
        if (self._is_never(given.return_type)
                and not contains_typevar(wanted.return_type)
                and self._width_of(wanted.return_type) is not None):
            return True
        return (self._widens_never_result(
                    given.return_type, wanted.return_type)
                or any(self._widens_never_result(w, g)
                       for g, w in zip(given.params, wanted.params)))

    def _translate_apply_fn(
        self, call: ast.FnCall, env: WasmSlotEnv,
    ) -> list[str] | None:
        """Translate apply_fn(closure, arg0, arg1, ...) to call_indirect.

        The closure is an i32 pointer to:
          [func_table_idx: i32] [captures...]

        The lifted function signature is:
          (param $env i32) (param $p0 <type>) ... (result <type>)
        """
        instructions: list[str] = []
        closure_arg = call.args[0]
        value_args = call.args[1:]

        # The closure's type is the function type the checker gave the
        # argument, whatever its shape: a closure literal, a slot, a call
        # returning one, a cell read (#1516).  An argument it did not type
        # as a function is recorded for the [E616] diagnostic (#632) and
        # the function is skipped.
        fn_ty = self._type_of(closure_arg)
        if isinstance(fn_ty, RefinedType):
            fn_ty = base_type(fn_ty)
        if not isinstance(fn_ty, FunctionType):
            self._apply_fn_inference_failures.append(closure_arg)
            return None

        # Translate the closure argument — get i32 pointer
        closure_instrs = self.translate_expr(closure_arg, env)
        if closure_instrs is None:
            return None

        # Save closure pointer to temp local
        tmp = self.alloc_local("i32")
        instructions.extend(closure_instrs)
        instructions.append(f"local.set {tmp}")

        # Push closure pointer as first arg (env for lifted function)
        instructions.append(f"local.get {tmp}")

        # #820: the closure's formal types, so an argument narrowing into a
        # @Nat formal is runtime-guarded at the call boundary (the
        # call_indirect has no per-formal coercion otherwise).
        formal_types = fn_ty.params

        # Translate and push remaining arguments
        arg_wasm_types: list[str] = []
        for i, arg in enumerate(value_args):
            formal = formal_types[i] if i < len(formal_types) else None
            arg_instrs = self.translate_expr(arg, env)
            if arg_instrs is None:
                return None
            # The argument's refinement, checked at the call against the
            # function type's parameter (spec §6.7; #1861, #1885): the
            # closure that runs can be wider than its type (§2.8 rule 5),
            # so its own entry check, which still runs, need not be this one.
            arg_instrs = self._guard_closure_argument(
                arg_instrs, arg, formal, env)
            # #1017: the @Int -> @Nat NARROWING.
            # A negative @Int argument narrowing into a @Nat closure formal would
            # otherwise enter the formal reinterpreted (silently) — guard it at
            # the call_indirect boundary, exactly as the verifier's apply_fn
            # branch now obligates it.
            arg_instrs = self._guard_nat_narrowing(arg_instrs, arg)
            instructions.extend(arg_instrs)
            # The parameter's width in the `call_indirect` signature is the
            # formal's, not the argument's (#1256): both sides of an
            # indirect call must name one type, and the lifted closure's own
            # signature is built from the same function type
            # (`_compile_lifted_closure`).  Deriving the call site's from the
            # argument registered a second, incompatible `$closure_sig` for a
            # `@Byte` formal fed an int literal, and `wasm trap: indirect
            # call type mismatch` at every call.  The RESULT comes from the
            # same type (`_closure_return_width` below).
            # Pair types (String, Array) push two i32 values onto the stack.
            wt = (
                self._width_of(formal) if formal is not None
                else self._expr_width(arg)
            )
            if wt == "i32_pair":
                arg_wasm_types.extend(["i32", "i32"])
            elif wt is None:
                # Unit formal: `translate_expr` pushed nothing onto the
                # stack above, so this entry must NOT contribute a phantom
                # param to the call_indirect sig.  The closure-lift side
                # (`vera/codegen/closures.py`) likewise skips Unit params,
                # so the two sides agree on omitting them (#586).
                #
                # `None` still means Unit and nothing else on BOTH branches
                # of the width above (#1256 moved the common one).  Through
                # `_canonical_wasm_type` it is the `Unit` arm of
                # `_named_type_to_wasm`, the one name mapped to `None` —
                # every other resolution returns a width string, and a
                # walker that reaches no `NamedType` defaults to `"i64"`.
                # Through the `_expr_width` fallback it is the
                # type-checker invariant that the only well-typed
                # expression it answers `None` for is a Unit-typed one.
                # Either way an explicit branch documents the intent
                # without a runtime assert (which would have to re-run
                # type inference to verify Unit-ness, defeating the point).
                pass
            else:
                arg_wasm_types.append(wt)

        # Load func_table_idx from closure struct
        instructions.append(f"local.get {tmp}")
        instructions.append("i32.load offset=0")

        # Build call_indirect type signature
        # Return type: infer from the enclosing function's expected return
        # or from the closure's type if available
        ret_wt = self._closure_return_width(closure_arg)
        param_parts = " ".join(
            f"(param {wt})" for wt in ["i32"] + arg_wasm_types
        )
        if ret_wt == "i32_pair":
            result_part = " (result i32 i32)"
        elif ret_wt:
            result_part = f" (result {ret_wt})"
        else:
            result_part = ""
        sig_key = f"{param_parts}{result_part}"

        # Register this signature for the codegen to emit as a type decl
        if sig_key not in self._closure_sigs:
            sig_name = f"$closure_sig_{len(self._closure_sigs)}"
            self._closure_sigs[sig_key] = sig_name

        sig_name = self._closure_sigs[sig_key]
        instructions.append(f"call_indirect (type {sig_name})")
        return instructions

    def _guard_closure_argument(
        self, value: list[str], arg: ast.Expr, formal: object | None,
        env: WasmSlotEnv,
    ) -> list[str]:
        """*value*, the translation of an ``apply_fn`` argument, behind the
        refinement check of each ``refine_bind`` row the table lists at the
        argument and at a join's value leaves with a check of its own: the
        head, against the function type's parameter, and each tuple
        component, against its own refinement.  The value is spilled to
        the locals a slot of its representation binds (a heap value is
        rooted already, where it was made: a parameter by the prologue, an
        allocation by the allocator, a call's result by the callee's
        epilogue), each component is read from it as construction laid it
        out, each predicate is evaluated over the type
        :meth:`ObligationTable.guard_type_expr` writes, the one the table
        decided the row's guard by, and the value is pushed back."""
        rows = {row.id: row
                for node in (arg, *narrowing.value_leaves(arg))
                for row in self._rows(node, "refine_bind")
                if self._checked(row)}
        if not rows:
            return value
        width = self._width_of(formal)
        if width is None:
            raise CodegenInvariantError(
                "the obligation table holds a closure argument's refinement guardable, and this lowering resolves no width for it (#1861)", arg,  # pragma: no mutate — unreachable: the table holds a row guardable only where guard_type_expr writes its type, over a tuple path its type has, so no accepted program raises this
            )
        spill = bind_slot_value_from_stack(self.alloc_local, width)
        out = [*value, *spill.load]
        for row in rows.values():
            binding = self._closure_argument_component(
                out, spill, formal, row.path)
            te = self.obligations.guard_type_expr(row.target)
            if (binding is None or te is None  # pragma: no mutate — unreachable: the table holds a row guardable only where guard_type_expr writes its type, over a tuple path its type has, so neither is None
                    ):
                raise CodegenInvariantError(
                    "the obligation table holds a closure argument's refinement guardable, and this lowering resolves no type for it (#1861)", arg,  # pragma: no mutate — unreachable: the table holds a row guardable only where guard_type_expr writes its type, over a tuple path its type has, so no accepted program raises this
                )
            where = ("closure argument" if not row.path
                     else "closure argument (tuple component)")
            out.extend(self._emit_bind_refine_guard(
                te, binding.slot_local, where,
                arg,  # pragma: no mutate — equivalent: the node locates only the internal error a guardable row with no guard raises and the check's record, which the join matches by its row
                env, row=row))
        return [*out, *spill.push]

    def _closure_argument_component(
        self, out: list[str], value: SlotValueBinding, ty: object,
        path: tuple[str, ...],
    ) -> SlotValueBinding | None:
        """The locals holding the component at *path* (``Tuple.<k>`` per
        level) of the value of type *ty* bound in *value* (*value* itself
        for the empty path), their loads appended to *out*: the
        component's offset by the one layout rule construction builds
        with (:func:`field_layout`), a `Unit` component taking no
        slot.  ``None`` for a path no tuple of *ty* has."""
        for step in path:
            tup = ty
            while isinstance(tup, RefinedType):
                tup = tup.base
            # The table lists a closure argument's row only at a tuple path its
            # type has (`_refined_paths`), so each step is a `Tuple` component
            # of a tuple.  Three tests, not one condition of `or`s: with every
            # operand false, `or` to `and` cannot be told apart.
            if not isinstance(tup, AdtType):
                return None
            if tup.name != "Tuple":
                return None
            if not step.startswith("Tuple."):
                return None
            index = int(step.split(".")[1])
            offset = 4  # after the tag, as construction lays it out
            field_offset: int | None = None  # pragma: no mutate — equivalent: the loop sets it at the path's index, which the tuple has, so no initial value is read
            for k, component in enumerate(tup.type_args):
                wt = self._width_of(component)
                if wt is None:
                    continue
                at, offset = field_layout(offset, wt)
                if k == index:
                    field_offset = at
                    break
            # The index is one the tuple has, and the table lists no row at a
            # component with no width (a `Unit`, REASON_ERASED_BASE), so the
            # loop sets both; two tests, for the reason above.
            if field_offset is None:
                return None
            if wt is None:
                return None
            value = bind_slot_value_from_field(
                self.alloc_local, wt, value.slot_local, field_offset)
            out.extend(value.load)
            ty = tup.type_args[index]
        return value

    def _collect_free_vars(
        self,
        anon: ast.AnonFn,
    ) -> list[tuple[str, int, str]]:
        """Collect free variables in an anonymous function body.

        Walks *anon* with the fold's scope walk (:func:`vera.fold.scoped`),
        which has the closure's parameters and every binder its body declares
        in scope where each reference is read, and finds the SlotRef nodes
        that resolve to none of them: those reference bindings from the
        enclosing scope.  Returns list of (type_name, adjusted_index,
        wasm_type).  The adjusted_index is the De Bruijn index in the OUTER
        scope: the reference's index less the binders of its name the closure
        holds where it is read.

        After walking, the captures are normalised per type so that the
        lift-side env push (in `_compile_lifted_closure`) yields a
        per-type stack where De Bruijn resolution works correctly.  Two
        normalisations are applied (#615):

        1. **Prefix fill.**  If the body references `@T.k` (outer_idx K)
           while leaving some `@T.j` (j<K) unreferenced, the lift-side
           stack is short by (K-j) entries and `env.resolve("T", k)`
           returns None.  Synthetic entries for the unreferenced outer
           indices in [0, max] are added so the prefix is contiguous.
           Their `wasm_type` matches the type's other captures (same
           `type_name` always maps to the same WAT type).
        2. **Descending sort within type.**  `WasmSlotEnv.resolve` uses
           `pos = len(stack) - 1 - index`, so the captured outer_idx K
           must be at the bottom of the per-type stack and outer_idx 0
           at the top (just below the closure's own param pushes).
           Walker-order is determined by source position of the SlotRef
           (DFS); body shapes like `@Int.1 - @Int.2` add (Int, 0) before
           (Int, 1), producing an ascending list that pushes them in
           the wrong order — body's `@Int.k` then resolves to the WRONG
           captured local.  Pre-fix this manifested as a silent
           miscompute (no trap, wrong result) for any closure capturing
           multiple slots of the same type when walk order happened to
           be ascending.  Sorting each per-type group in *descending*
           outer_idx order before push gives the correct stack layout.
        """
        free: list[tuple[str, int, str]] = []
        seen: set[tuple[str, int]] = set()
        for node, scope in fold.scoped(anon, self._type_expr_name):
            if not isinstance(node, ast.SlotRef):
                continue
            # #1208: the ONE renderer, against this context's alias
            # environment — a captured slot must key its capture under the
            # SAME name `_translate_slot_ref` resolves and the closure's
            # binders were named by (`_type_expr_name`), or the capture
            # desyncs and the enclosing function drops (`unknown func`).
            # Nested composites stay fully qualified (#914 finding 2).
            type_name = naming.slot_ref_key(node, self._alias_env)
            outer_idx = scope.outer_index(type_name, node.index)
            if outer_idx is None:
                continue
            # This refers to an outer scope binding
            key = (type_name, outer_idx)
            if key in seen:
                continue
            seen.add(key)
            # The capture's serialisation width is the captured value's,
            # the width of the type the checker gave the reference (#1525):
            # String / Array<T> values live as two consecutive i32 slots
            # (ptr, len) and a capture must serialise both (#535), a
            # `Future<T>` is held as `T` is (#841, #1044), and a
            # parameterised alias is its target under its arguments, which
            # the slot name's spelling had no width for.  Both
            # `_translate_anon_fn` (layout + store) and
            # `_compile_lifted_closure` (layout + load) read this `wt` back
            # from the capture tuple, so the two sides agree by
            # construction.  A zero-size value is captured as the i32 its
            # absent local reads as, as the capture path always did.
            captured = self._type_of(node)
            if captured is None:
                raise CodegenInvariantError(
                    "a captured slot reference the check did not type", node)
            if self._holds_nothing(node) == "never":
                # #1909: a binding of type `Never` has no local to capture,
                # and the reference in the body reads none.
                continue
            wt = self._width_of(captured) or "i32"
            free.append((type_name, outer_idx, wt))

        # Group by type so we can fill prefix and sort within each type
        # independently.  `dict` preserves insertion order, so the
        # cross-type ordering follows first-encounter order in the walk
        # (irrelevant for resolution since each type has its own stack).
        by_type: dict[str, list[tuple[int, str]]] = {}
        for tname, idx, wt in free:
            by_type.setdefault(tname, []).append((idx, wt))

        result: list[tuple[str, int, str]] = []
        for tname, entries in by_type.items():
            # Same `type_name` → same `wasm_type` (the wt computation in
            # the loop above is deterministic per type_name); use the
            # first entry's wt for any synthetic prefix fills.
            wt = entries[0][1]
            seen_idxs = {idx for idx, _ in entries}
            max_idx = max(seen_idxs)
            for j in range(max_idx + 1):
                if j not in seen_idxs:
                    entries.append((j, wt))
            # Descending outer_idx so the lift-side push lands the
            # highest outer_idx at the deepest position in the stack.
            entries.sort(key=lambda e: e[0], reverse=True)
            for idx, ewt in entries:
                result.append((tname, idx, ewt))

        return result
