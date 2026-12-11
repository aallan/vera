"""Container type translation mixin for WasmContext.

Handles Map<K,V> and Set<E>, persistent hash tries in the module's own
code (#1676), and the opaque-handle Decimal type, a host import.

A Map or Set operation lowers to a call of the function ``vera.wasm.hamt``
generates for it at its key, value or element representation, named as its
instance (``map_insert$ks_vi`` for a String key and an Int value) and
emitted once per module on demand.  An update returns a new header, rooted
where it LANDS by the call-result rule in ``WasmContext._root_landed_value``
(#1379), as every call result is.  Decimal keeps the value-typed host store
and the #573 wrap/unwrap scheme: its call-sites wrap a raw handle in an ADT
(tag at offset 0, handle at offset 4), register it with
``$register_wrapper``, and unwrap via ``i32.load offset=4`` before the host
call.
"""

from __future__ import annotations

from vera import ast, naming
from vera.skip import CodegenInvariantError, CodegenSkip
from vera.wasm import hamt
from vera.wasm.helpers import WasmSlotEnv, gc_shadow_push

# #573: kind discriminators passed to ``host_decref_handle`` and
# stored in the wrap-table side index.  Must stay in sync with the
# Python dispatcher in ``vera/codegen/api.py`` and the JS dispatcher
# in ``vera/browser/runtime.mjs``.  Kinds 1 and 2 were Map's and Set's,
# which are plain heap blocks (#706, #1676); the numbers stay retired.
_WRAP_KIND_DECIMAL = 3
_WRAP_KIND_FUTURE = 4  # #841: fused-async pending future

# #573: wrapper-ADT tag values stored at wrapper body offset 0.  Not
# strictly required for correctness — the side table is the source
# of truth for "is this object a wrapper" — but stored anyway as a
# debugging aid (a heap dump will show e.g. MAP_HANDLE_TAG at the
# body's first word).  Chosen well outside the user-ADT tag range
# (which starts at 0 and increments per constructor).
_DECIMAL_HANDLE_TAG = 0xFEEDC003
# #841: unlike the other tags, the Future tag is also load-bearing for
# discrimination — the await lowering in ``calls_markup.py`` probes a
# Future<Result<String, String>> value's first word against this tag to
# distinguish a fused handle wrapper from an eagerly-evaluated Result
# pointer (whose first word is a small constructor tag).
_FUTURE_HANDLE_TAG = 0xFEEDC004

_KIND_TO_TAG: dict[int, int] = {
    _WRAP_KIND_DECIMAL: _DECIMAL_HANDLE_TAG,
    _WRAP_KIND_FUTURE: _FUTURE_HANDLE_TAG,
}

# Wrapper ADT body size:
#   +0  tag (i32)                                     [#573]
#   +4  handle | 0x80000000 (bit-31 tagged)           [#578]
#   +8  0, the field Map's and Set's buckets once held [#695/#706]
#
# Must agree with ``_WRAPPER_BODY_SIZE`` in ``vera/runtime/heap.py``.
_WRAPPER_BODY_SIZE = 12


class CallsContainersMixin:
    """Methods for translating Map, Set, and Decimal built-in functions."""

    # -----------------------------------------------------------------
    # Decimal handle wrap / unwrap helpers (#573).
    # -----------------------------------------------------------------

    def _emit_wrap_handle(
        self, kind: int, handle_temp: int, wrapper_temp: int,
    ) -> list[str]:
        """Emit WAT to wrap a host-handle i32 into a heap ADT wrapper.

        Pre-condition: ``handle_temp`` holds the raw i32 handle
        returned by a host helper.

        Post-condition: ``wrapper_temp`` holds the wrapper-ADT
        pointer (a GC-managed i32 heap pointer).  The wrapper has
        been registered with the wrap table so Phase 2c of
        ``$gc_collect`` will fire ``host_decref_handle(kind,
        handle)`` when the wrapper becomes unreachable.

        ``kind`` is one of the ``_WRAP_KIND_*`` constants; any other is
        refused here, before an instruction is emitted.  Both kinds hold a
        handle into a host-side store and no heap pointer, so the
        collector needs nothing from a wrapper but the destructor call;
        ``tests/test_wrap_kinds_1989.py`` reads every route that builds a
        wrapper and fails on a new kind (#1989).  Wrapper body layout:

        ::

            offset 0: tag (i32) — magic value (debugging aid)
            offset 4: handle (i32) — host-handle index

        Caller is responsible for leaving ``wrapper_temp`` (or a
        ``local.get`` of it) on the operand stack as the call's
        result, so the slot env / let-binding sees the wrapper
        pointer rather than the raw handle.
        """
        tag_value = _KIND_TO_TAG.get(kind)
        if tag_value is None:
            raise NotImplementedError(
                f"#573: unknown wrap kind {kind}",
            )
        # Allocate 8-byte body.  $alloc returns the body pointer
        # (header lives at body_ptr - 4).
        seq = [
            f"i32.const {_WRAPPER_BODY_SIZE}",
            "call $alloc",
            f"local.tee {wrapper_temp}",
            # Store tag at body[0].
            f"i32.const {tag_value}",
            "i32.store offset=0",
            # Store TAGGED handle at body[4].  #578: OR with
            # 0x80000000 so the in-heap field cannot be mistaken
            # for a heap pointer by the conservative GC scan.
            # The heap-ceiling guard in $alloc enforces
            # heap_ptr < 0x80000000, so a value with bit 31 set
            # is guaranteed outside the heap-range check.  The
            # raw handle is recovered by ANDing with 0x7FFFFFFF
            # at the unwrap site.  Note: ``$register_wrapper``
            # below still receives the RAW handle — the wrap
            # table needs it for ``host_decref_handle`` calls
            # during Phase 2c.
            f"local.get {wrapper_temp}",
            f"local.get {handle_temp}",
            "i32.const 0x80000000",
            "i32.or",
            "i32.store offset=4",
            # Write 0 at +8 (bucket_ptr).  No wrap kind uses a bucket
            # here: Decimal is value-typed and the #841 Future handle
            # indexes a host-side store — nothing for the GC scan to
            # anchor.
            f"local.get {wrapper_temp}",
            "i32.const 0",
            "i32.store offset=8",
            # Register with wrap table: $register_wrapper(ptr, kind, handle).
            f"local.get {wrapper_temp}",
            f"i32.const {kind}",
            f"local.get {handle_temp}",
            "call $register_wrapper",
        ]
        # #573: shadow-push the wrapper so any subsequent
        # allocation within the same function frame can't sweep
        # it.  Without this, code like
        # ``decimal_add(decimal_from_int(a), decimal_from_int(b))``
        # is unsafe — the inner ``decimal_from_int`` returns a
        # wrapper which sits on the operand stack while the
        # second ``decimal_from_int`` invokes ``$alloc``; if GC
        # fires there, the first wrapper is unmarked (it's on
        # the operand stack and in a WASM local but neither is
        # GC-visible) and Phase 2c evicts its host-store entry.
        # The function epilogue's ``gc_sp`` restore clears
        # these per-call pushes, so the shadow stack doesn't
        # grow unbounded across iterations of an enclosing
        # ``array_fold``.
        # `needs_alloc` beside the push (#1376/#1379): the flag is what
        # declares `$gc_sp`, so a push without it emits a reference to
        # an undeclared global whenever nothing else in the module
        # allocates — and `_scope_shadow_roots` refuses it outright.
        self.needs_alloc = True
        seq.extend(gc_shadow_push(wrapper_temp))
        # Leave the wrapper pointer on the stack as the call result.
        seq.append(f"local.get {wrapper_temp}")
        return seq

    def _emit_unwrap_handle(self) -> list[str]:
        """Emit WAT to unwrap a wrapper-ADT pointer to its raw handle.

        Consumes one i32 from the operand stack (the wrapper
        pointer) and produces one i32 (the raw handle stored at
        body offset 4).

        #578: the in-heap field stores the handle ORed with
        0x80000000 so the conservative GC scan can never mistake
        it for a heap pointer.  AND with 0x7FFFFFFF here to
        recover the raw handle.
        """
        return [
            "i32.load offset=4",
            "i32.const 0x7FFFFFFF",
            "i32.and",
        ]

    def _register_decimal_import(self, op: str) -> str:
        """Register a Decimal host import and return the WASM call name.

        The declaration is the registry's row for *op* (`vera.builtins`).
        """
        self._host_imports_used.add(op)
        return f"$vera.{op}"

    def _emit_wrap_decimal_result(self) -> list[str]:
        """Wrap a Decimal raw handle on the operand stack into a
        wrapper-ADT pointer (#573 phase 3).

        Convenience for Decimal-returning ops; allocates the
        ``handle_tmp`` and ``wrapper_tmp`` locals and emits the
        wrap sequence.  Caller must have just left the raw handle
        on the operand stack (e.g. from a host-import call).
        """
        self.needs_alloc = True
        handle_tmp = self.alloc_local("i32")
        wrapper_tmp = self.alloc_local("i32")
        ins: list[str] = [f"local.set {handle_tmp}"]
        ins.extend(
            self._emit_wrap_handle(
                _WRAP_KIND_DECIMAL, handle_tmp, wrapper_tmp,
            )
        )
        return ins

    def _translate_decimal_unary(
        self, call: "ast.FnCall", env: WasmSlotEnv,
        op: str, param_type: str, result_type: str,
    ) -> list[str] | None:
        """Translate a unary Decimal operation (#573 phase 3).

        Three flavours by ``param_type`` / ``result_type``:

        * ``decimal_from_int`` — input is a primitive (i64), output is
          Decimal.  WRAP result.  (``decimal_from_float`` checks its
          domain first: ``_translate_decimal_from_float``.)
        * ``decimal_neg`` — input and output are both Decimal.
          UNWRAP input, WRAP result.
        * ``decimal_to_float`` — input Decimal, output f64.
          UNWRAP input only.
        """
        arg_instrs = self.translate_expr(call.args[0], env)
        if arg_instrs is None:
            return None
        wasm_name = self._register_decimal_import(op)
        ins: list[str] = list(arg_instrs)
        # Input: unwrap if Decimal (i32 with handle semantics).
        if param_type == "i32":
            ins.extend(self._emit_unwrap_handle())
        ins.append(f"call {wasm_name}")
        # Result: wrap if Decimal.  ``decimal_to_float`` produces
        # f64 (not Decimal) and is the only i32-input / non-i32-
        # output op; ``decimal_from_int`` has non-i32 input and i32
        # (Decimal) output.
        if result_type == "i32":
            ins.extend(self._emit_wrap_decimal_result())
        return ins

    def _translate_decimal_from_float(
        self, call: "ast.FnCall", env: WasmSlotEnv,
    ) -> list[str] | None:
        """decimal_from_float(f) → Decimal, under its declared domain: a
        finite ``f`` (spec §9.7.2, #1978).

        The argument is held in a local and tested before the host call,
        so no host is handed a NaN or an infinity: ``|f| < inf`` is false
        exactly for those, and the call then reports the precondition and
        traps.  The conversion is the unary host call, its result wrapped.
        """
        arg_instrs = self.translate_expr(call.args[0], env)
        if arg_instrs is None:
            return None
        f = self.alloc_local("f64")
        wasm_name = self._register_decimal_import("decimal_from_float")
        return [
            *arg_instrs, f"local.set {f}",
            # The domain: |f| < inf is false for a NaN and an infinity.
            f"local.get {f}",
            "f64.abs",
            "f64.const inf",
            "f64.lt",
            "i32.eqz",
            "if",
            *(f"  {i}" for i in self._emit_trap(
                "wasm/calls_containers.py:_translate_decimal_from_float",
                row=self._row(call, "call_pre"),
                message=self._domain_message(call))),
            "end",
            f"local.get {f}",
            f"call {wasm_name}",
            *self._emit_wrap_decimal_result(),
        ]

    def _translate_decimal_binary(
        self, call: "ast.FnCall", env: WasmSlotEnv,
        op: str,
    ) -> list[str] | None:
        """Translate a binary Decimal op (Decimal, Decimal → Decimal).

        Both inputs and the output are Decimal: UNWRAP both,
        WRAP result.  Used for ``decimal_add`` / ``decimal_sub``
        / ``decimal_mul``.
        """
        a_instrs = self.translate_expr(call.args[0], env)
        b_instrs = self.translate_expr(call.args[1], env)
        if a_instrs is None or b_instrs is None:
            return None
        wasm_name = self._register_decimal_import(op)
        ins: list[str] = list(a_instrs)
        ins.extend(self._emit_unwrap_handle())
        ins.extend(b_instrs)
        ins.extend(self._emit_unwrap_handle())
        ins.append(f"call {wasm_name}")
        ins.extend(self._emit_wrap_decimal_result())
        return ins

    def _translate_decimal_from_string(
        self, call: "ast.FnCall", env: WasmSlotEnv,
    ) -> list[str] | None:
        """decimal_from_string(s) → Option<Decimal> (i32 heap ptr).

        Input is a String (i32_pair) — no unwrap needed.  Result
        is an Option ADT whose Some payload is wrapped *host-
        side* (see ``host_decimal_from_string`` in
        ``vera/codegen/api.py``), so no further wrapping here.
        """
        arg_instrs = self.translate_expr(call.args[0], env)
        if arg_instrs is None:
            return None
        wasm_name = self._register_decimal_import("decimal_from_string")
        self.needs_alloc = True
        return arg_instrs + [f"call {wasm_name}"]

    def _translate_decimal_to_string(
        self, call: "ast.FnCall", env: WasmSlotEnv,
    ) -> list[str] | None:
        """decimal_to_string(d) → String (#573: unwrap input only)."""
        arg_instrs = self.translate_expr(call.args[0], env)
        if arg_instrs is None:
            return None
        wasm_name = self._register_decimal_import("decimal_to_string")
        self.needs_alloc = True
        # Decimal keeps the wrapper/handle scheme: unwrap the wrapper to
        # the raw decimal-store handle before the host call.
        ins: list[str] = list(arg_instrs)
        ins.extend(self._emit_unwrap_handle())
        ins.append(f"call {wasm_name}")
        return ins

    def _translate_decimal_div(
        self, call: "ast.FnCall", env: WasmSlotEnv,
    ) -> list[str] | None:
        """decimal_div(a, b) → Option<Decimal> (#573: unwrap inputs).

        Result wrapping happens host-side (see ``host_decimal_div``
        in ``vera/codegen/api.py``); the Some payload is a
        wrapper pointer when present.
        """
        a_instrs = self.translate_expr(call.args[0], env)
        b_instrs = self.translate_expr(call.args[1], env)
        if a_instrs is None or b_instrs is None:
            return None
        wasm_name = self._register_decimal_import("decimal_div")
        self.needs_alloc = True
        ins: list[str] = list(a_instrs)
        ins.extend(self._emit_unwrap_handle())
        ins.extend(b_instrs)
        ins.extend(self._emit_unwrap_handle())
        ins.append(f"call {wasm_name}")
        return ins

    def _translate_decimal_compare(
        self, call: "ast.FnCall", env: WasmSlotEnv,
    ) -> list[str] | None:
        """decimal_compare(a, b) → Ordering (#573: unwrap inputs)."""
        a_instrs = self.translate_expr(call.args[0], env)
        b_instrs = self.translate_expr(call.args[1], env)
        if a_instrs is None or b_instrs is None:
            return None
        wasm_name = self._register_decimal_import("decimal_compare")
        self.needs_alloc = True
        ins: list[str] = list(a_instrs)
        ins.extend(self._emit_unwrap_handle())
        ins.extend(b_instrs)
        ins.extend(self._emit_unwrap_handle())
        ins.append(f"call {wasm_name}")
        return ins

    def _translate_decimal_eq(
        self, call: "ast.FnCall", env: WasmSlotEnv,
    ) -> list[str] | None:
        """decimal_eq(a, b) → Bool (#573: unwrap inputs)."""
        a_instrs = self.translate_expr(call.args[0], env)
        b_instrs = self.translate_expr(call.args[1], env)
        if a_instrs is None or b_instrs is None:
            return None
        wasm_name = self._register_decimal_import("decimal_eq")
        ins: list[str] = list(a_instrs)
        ins.extend(self._emit_unwrap_handle())
        ins.extend(b_instrs)
        ins.extend(self._emit_unwrap_handle())
        ins.append(f"call {wasm_name}")
        return ins

    def _translate_decimal_round(
        self, call: "ast.FnCall", env: WasmSlotEnv,
    ) -> list[str] | None:
        """decimal_round(d, places) → Decimal (#573: unwrap d, wrap result)."""
        d_instrs = self.translate_expr(call.args[0], env)
        p_instrs = self.translate_expr(call.args[1], env)
        if d_instrs is None or p_instrs is None:
            return None
        wasm_name = self._register_decimal_import("decimal_round")
        ins: list[str] = list(d_instrs)
        ins.extend(self._emit_unwrap_handle())
        ins.extend(p_instrs)
        ins.append(f"call {wasm_name}")
        ins.extend(self._emit_wrap_decimal_result())
        return ins

    # ── Map<K, V> and Set<T>: generated functions (#1676) ─────────

    def _collection_fn(self, op: str, **tags: str | None) -> str:
        """The function *op* lowers to at the representations *tags* names
        (``$map_insert$ks_vi``), requested with every helper it calls and
        every host import they call (a `String` hash's key, #1736).

        The functions are ``vera.wasm.hamt``'s, emitted once per module
        (``_collection_helpers``, merged like the structural-Eq helpers);
        ``$eq_String`` is the one a String key's equality shares with ``==``.
        """
        name = hamt.helper_name(op, **tags)
        hamt.register(name, self._collection_helpers, self._request_string_eq_helper,
                      self._host_imports_used)
        self.needs_alloc = True
        return f"${name}"

    def _export_host_maps(self, value_tag: str) -> None:
        """Export the functions a host builds and reads a ``Map<String, V>``
        of *value_tag* through (``hamt.HOST_MAPS``): the JSON host's object
        members, the HTML host's attributes."""
        for name in hamt.HOST_MAPS[value_tag]:
            op, _, _ = name.partition("$")
            self._collection_fn(op, **hamt.tags_of(name))
            self._collection_exports.add(name)


    def _map_wasm_tag(self, vera_type: str | None) -> str | None:
        """Map a Vera type name to its representation tag (``vera.wasm.hamt``).

        Names the generated function of an operation at that representation,
        like ``map_insert$ki_vi`` (key=i64, value=i64): ``i`` Int and Nat,
        ``f`` Float64, ``s`` String, ``y`` Bool and Byte (an i32 that takes
        one byte in an array), and ``b`` every other value, a heap pointer.

        A representation-transparent ``Future<…>`` wrapper is stripped to
        its payload first (#1097, #841): a ``Future<Int>`` IS an i64, a
        ``Future<String>`` IS an i32_pair, so the tag must classify the
        payload, not the opaque head.  An alias name is canonicalized to
        its target's full compound spelling before stripping (``type FI =
        Future<Int>``), re-canonicalized per wrapper hop so alias-of-Future
        chains resolve.  Pre-strip, a ``Future<Int>`` value fell through to
        the ``"b"`` (single-i32) tag while the value expression pushed an
        i64 — the registered operation disagreed with the stack and a
        check+verify-green program compiled exit-0 to an INVALID module
        ("type mismatch: expected i32, found i64", or "values remaining on
        stack" for the i32_pair payload).  Stripping happens BEFORE the
        chain, so the zero-size erasure arm still fires on the payload
        (``Future<Unit>`` -> ``Unit`` -> the ``None`` rejection) and an
        ``Array<T>`` payload (``Future<Array<Int>>`` -> ``Array<Int>``)
        reaches the existing Array-reject ``None`` path — a loud skip, not
        an invalid module.

        Returns ``None`` for ``Array<T>`` values: arrays lower to
        ``i32_pair`` (ptr + len), but pre-#475 the fallback routed
        every non-primitive / non-String type to ``"b"`` (single
        i32), which produced a signature with one i32 slot where two
        were needed — silently mis-tagging ``Map<K, Array<T>>``
        insertions and breaking ``map_values`` round-trips.  Also returns ``None`` for any name that ERASES
        to zero size (#1075 — an instance method for this reason: the
        recursive `_slot_name_erases_to_unit` oracle needs the alias
        tables): it pushes no operand at all, so a ``"b"`` tag emits
        invalid WASM.  Callers must check for ``None`` and return
        ``None`` themselves, propagating the "skip this function"
        signal through the translator (the standard compile-failure
        convention).  When direct ``Map<K, Array<T>>`` support is
        added later it would belong here as a new tag (e.g. ``"a"``)
        with its WAT types in ``vera.wasm.hamt.PARAMS``.
        """
        # #1097: canonicalize an alias name, then peel transparent
        # ``Future<…>`` wrappers to the payload BEFORE the tag chain below
        # classifies it.  ONE canonicalize suffices: it resolves alias
        # payloads at every depth (``type FI = Future<Int>`` and nested
        # ``Future<FI2>`` chains both come back fully spelled), so the
        # strip is a plain textual peel — matching ``_strip_future`` — and
        # a cyclic alias (already E132 at check) cannot spin it: the
        # canonicalizer's ``_seen`` guard runs once, never per hop.
        if vera_type is not None:
            vera_type, _ = self._canonicalize_alias_slot_name(vera_type)
            while vera_type.startswith("Future<") and vera_type.endswith(">"):
                vera_type = vera_type[len("Future<"):-1]
        if vera_type in ("Int", "Nat"):
            return "i"   # i64
        if vera_type == "Float64":
            return "f"   # f64
        if vera_type == "String":
            return "s"   # i32_pair
        if vera_type in ("Bool", "Byte"):
            return "y"   # i32, one byte in an array (#1729)
        # Array<T> values lower to i32_pair too, but no generated
        # operation handles that shape.  Reject so the caller
        # bails to "function skipped" rather than emitting a
        # signature-mismatched import.  The None-guard is required
        # because `vera_type` is `Optional` per the type hint above —
        # we explicitly reject Array shapes, but a `None` (uninferred
        # element type from an empty collection like `set_new()` or
        # `map_keys(map_new())`) is allowed to fall through to ``"b"``
        # so empty-collection round-trips still compile.
        if vera_type is not None and vera_type.startswith("Array"):
            return None
        # #1075: a ZERO-SIZE key/value/element pushes nothing onto the
        # stack, so tagging it "b" emits an operation expecting an i32
        # operand that was never produced — invalid WASM behind an exit-0
        # compile.  The annotated spellings (`@Map<String, Unit>`, aliases)
        # are rejected at check (E135, the Map/Set siblings of the Array
        # gate); this backstop covers the annotation-free spellings, whose
        # types exist only through inference and never pass type
        # resolution — the caller's None-branch turns them into a loud
        # skip.  The test is the same RECURSIVE erasure oracle the checker
        # gate and the zero-size declaration guards key on
        # (`_slot_name_erases_to_unit`: alias chains canonicalized,
        # `Future<...>` payloads recursed) — a literal name comparison
        # here was defeated by any indirection (`async(async(()))` infers
        # `Future<Future<Unit>>`; a user fn returning `@FU` with
        # `type FU = Future<Unit>` infers the alias name; both previously
        # fell through to "b" and emitted invalid modules — PR #1083
        # adversarial review).
        if vera_type is not None and self._slot_name_erases_to_unit(vera_type):
            return None
        # ADTs, Map and Set headers → i32, and so is an entry type with no
        # name: an element the checker left unresolved, where no element
        # value flows through the operation (`test_set_empty_to_array`).
        # Every key, value and member type is the checked container's own
        # argument (#1525), so a real element is never mis-tagged here.
        return "b"

    def _translate_map_new(
        self, call: "ast.FnCall", env: WasmSlotEnv,
    ) -> list[str] | None:
        """map_new() → the header of an empty Map, rooted where it lands
        (#1379) and reclaimed by ordinary mark-sweep."""
        return [f"call {self._collection_fn('map_new')}"]

    def _translate_map_insert(
        self, call: "ast.FnCall", env: WasmSlotEnv,
    ) -> list[str] | None:
        """map_insert(m, k, v) → a new Map header (#1676).

        Calls the operation generated for the key and value
        representations; ``m`` is left as it was, and the header returned
        is rooted where it lands by ``_root_landed_value`` (#1379).
        """
        key_type = self._type_name_of(call.args[1])
        val_type = self._type_name_of(call.args[2])
        kt = self._map_wasm_tag(key_type)
        vt = self._map_wasm_tag(val_type)

        if kt is None or vt is None:
            # #475 finding 5 — Map<K, V> / Set<T> with Array-typed
            # K, V, or element doesn't have a generated operation yet;
            # #1075 — a zero-size (Unit-erasing) K, V, or element has
            # no value to pass through one (annotated spellings are
            # E135 at check; this is the inference-only backstop).
            raise CodegenSkip(
                call,
                "Map/Set with an Array-typed or zero-size key, value, or element is not supported",
            )

        wasm_name = self._collection_fn("map_insert", k=kt, v=vt)
        ins: list[str] = []
        # #1426: the §2.6.5 predicate on the VALUE going into the map.  The
        # value argument's own recorded target is the ERASED base — generic
        # unification resolves `V` against the `map_new()` receiver — so the
        # refinement is read from the CALL's target instead, which carries
        # `Map<K, {refined}>` whole.  Same asymmetry the verifier hit
        # obligating this site, answered from the same place.  R-1412 F3: a
        # `map_insert` NESTED in a container position has no recorded target
        # of its own, so the one its position handed down stands in for it.
        map_target = self._container_target_refined(call)
        value_component = self._adt_arg_type(map_target, 1)
        # A chained insert builds the same map, so the receiver is handed
        # the map's own type, as the verifier's descent obligates it
        # (R-1412 F3).
        with self._handing_down(call.args[0], map_target):
            arg0 = self.translate_expr(call.args[0], env)
        if arg0 is None:
            return None
        ins.extend(arg0)
        # Eval remaining args.
        for pos, arg in enumerate(call.args[1:], start=1):
            with self._handing_down(
                    arg, value_component if pos == 2 else None):
                arg_instrs = self.translate_expr(arg, env)
            if arg_instrs is None:
                return None
            if pos == 2:
                arg_instrs = self._emit_construction_refine_guard(
                    arg_instrs, arg,
                    "map value",  # pragma: no mutate — equivalent: the site names only the internal error a guardable store with no scalar type raises, which the table's scalar-base rule leaves no accepted program to reach
                    "map value insert", env,
                    component_ty=value_component,  # pragma: no mutate — equivalent: without it the lowering reads the value's recorded target and then the row's own, each the value component's refinement
                )
                # #1440: the SIGN obligation at the same insert, decided
                # by the value's `nat_bind` row.
                arg_instrs = self._guard_nat_narrowing(arg_instrs, arg)
            else:
                # The key is `K`'s argument: its refinement checked as the
                # value's is (#1861), against its row's target, its sign
                # where `K` is `Nat`, and (#1542) where a composite coercion
                # makes it a `Nat`.
                arg_instrs = self._emit_written_store_guard(
                    arg_instrs, arg, "map key insert", env)
                arg_instrs = self._guard_nat_narrowing(arg_instrs, arg)
            ins.extend(arg_instrs)
        ins.append(f"call {wasm_name}")
        return ins

    def _translate_map_get(
        self, call: "ast.FnCall", env: WasmSlotEnv,
    ) -> list[str] | None:
        """map_get(m, k) → i32, the `Option<V>` the generated operation
        builds: `Some` of the key's value, or `None`."""
        key_type = self._type_name_of(call.args[1])
        kt = self._map_wasm_tag(key_type)

        if kt is None:
            # #475 finding 5 — Map<K, V> / Set<T> with Array-typed
            # K, V, or element doesn't have a generated operation yet;
            # #1075 — a zero-size (Unit-erasing) K, V, or element has
            # no value to pass through one (annotated spellings are
            # E135 at check; this is the inference-only backstop).
            raise CodegenSkip(
                call,
                "Map/Set with an Array-typed or zero-size key, value, or element is not supported",
            )
        # The value tag too: it lays out the Option<V> the operation builds.
        # Infer from the map's type — look at the slot ref for arg[0].
        val_type = self._type_arg_name_of(call.args[0], 1)
        vt = self._map_wasm_tag(val_type)

        if vt is None:
            # #475 finding 5 — Map<K, V> / Set<T> with Array-typed
            # K, V, or element doesn't have a generated operation yet;
            # #1075 — a zero-size (Unit-erasing) K, V, or element has
            # no value to pass through one (annotated spellings are
            # E135 at check; this is the inference-only backstop).
            raise CodegenSkip(
                call,
                "Map/Set with an Array-typed or zero-size key, value, or element is not supported",
            )

        wasm_name = self._collection_fn("map_get", k=kt, v=vt)
        self.needs_alloc = True
        ins: list[str] = []
        arg0 = self.translate_expr(call.args[0], env)
        if arg0 is None:
            return None
        ins.extend(arg0)
        for arg in call.args[1:]:
            arg_instrs = self.translate_expr(arg, env)
            if arg_instrs is None:
                return None
            # The key is `K`'s argument: checked where `K` is `Nat`.
            ins.extend(self._guard_nat_instantiated_arg(arg, arg_instrs))
        ins.append(f"call {wasm_name}")
        return ins


    def _translate_map_contains(
        self, call: "ast.FnCall", env: WasmSlotEnv,
    ) -> list[str] | None:
        """map_contains(m, k) → i32 (Bool)."""
        key_type = self._type_name_of(call.args[1])
        kt = self._map_wasm_tag(key_type)

        if kt is None:
            # #475 finding 5 — Map<K, V> / Set<T> with Array-typed
            # K, V, or element doesn't have a generated operation yet;
            # #1075 — a zero-size (Unit-erasing) K, V, or element has
            # no value to pass through one (annotated spellings are
            # E135 at check; this is the inference-only backstop).
            raise CodegenSkip(
                call,
                "Map/Set with an Array-typed or zero-size key, value, or element is not supported",
            )

        wasm_name = self._collection_fn("map_contains", k=kt)
        ins: list[str] = []
        arg0 = self.translate_expr(call.args[0], env)
        if arg0 is None:
            return None
        ins.extend(arg0)
        for arg in call.args[1:]:
            arg_instrs = self.translate_expr(arg, env)
            if arg_instrs is None:
                return None
            # The key is `K`'s argument: checked where `K` is `Nat`.
            ins.extend(self._guard_nat_instantiated_arg(arg, arg_instrs))
        ins.append(f"call {wasm_name}")
        return ins

    def _translate_map_remove(
        self, call: "ast.FnCall", env: WasmSlotEnv,
    ) -> list[str] | None:
        """map_remove(m, k) → i32, a Map header without the key (``m``
        itself when the key is absent)."""
        key_type = self._type_name_of(call.args[1])
        kt = self._map_wasm_tag(key_type)

        if kt is None:
            # #475 finding 5 — Map<K, V> / Set<T> with Array-typed
            # K, V, or element doesn't have a generated operation yet;
            # #1075 — a zero-size (Unit-erasing) K, V, or element has
            # no value to pass through one (annotated spellings are
            # E135 at check; this is the inference-only backstop).
            raise CodegenSkip(
                call,
                "Map/Set with an Array-typed or zero-size key, value, or element is not supported",
            )

        wasm_name = self._collection_fn("map_remove", k=kt)
        ins: list[str] = []
        arg0 = self.translate_expr(call.args[0], env)
        if arg0 is None:
            return None
        ins.extend(arg0)
        for arg in call.args[1:]:
            arg_instrs = self.translate_expr(arg, env)
            if arg_instrs is None:
                return None
            # The key is `K`'s argument: checked where `K` is `Nat`.
            ins.extend(self._guard_nat_instantiated_arg(arg, arg_instrs))
        ins.append(f"call {wasm_name}")
        return ins

    def _translate_map_size(
        self, arg: "ast.Expr", env: WasmSlotEnv,
    ) -> list[str] | None:
        """map_size(m) → i64 (Int): the count the header holds."""
        wasm_name = self._collection_fn("map_size")
        arg_instrs = self.translate_expr(arg, env)
        if arg_instrs is None:
            return None
        ins: list[str] = list(arg_instrs)
        ins.append(f"call {wasm_name}")
        return ins

    def _translate_map_keys(
        self, call: "ast.FnCall", env: WasmSlotEnv,
    ) -> list[str] | None:
        """map_keys(m) → (i32, i32) Array<K>, in insertion order."""
        # Infer key type from the map argument
        key_type = self._type_arg_name_of(call.args[0], 0)
        kt = self._map_wasm_tag(key_type)

        if kt is None:
            # #475 finding 5 — Map<K, V> / Set<T> with Array-typed
            # K, V, or element doesn't have a generated operation yet;
            # #1075 — a zero-size (Unit-erasing) K, V, or element has
            # no value to pass through one (annotated spellings are
            # E135 at check; this is the inference-only backstop).
            raise CodegenSkip(
                call,
                "Map/Set with an Array-typed or zero-size key, value, or element is not supported",
            )

        wasm_name = self._collection_fn("map_keys", k=kt)
        arg_instrs = self.translate_expr(call.args[0], env)
        if arg_instrs is None:
            return None
        ins: list[str] = list(arg_instrs)
        ins.append(f"call {wasm_name}")
        return ins

    def _translate_map_values(
        self, call: "ast.FnCall", env: WasmSlotEnv,
    ) -> list[str] | None:
        """map_values(m) → (i32, i32) Array<V>, in insertion order."""
        val_type = self._type_arg_name_of(call.args[0], 1)
        vt = self._map_wasm_tag(val_type)

        if vt is None:
            # #475 finding 5 — Map<K, V> / Set<T> with Array-typed
            # K, V, or element doesn't have a generated operation yet;
            # #1075 — a zero-size (Unit-erasing) K, V, or element has
            # no value to pass through one (annotated spellings are
            # E135 at check; this is the inference-only backstop).
            raise CodegenSkip(
                call,
                "Map/Set with an Array-typed or zero-size key, value, or element is not supported",
            )

        wasm_name = self._collection_fn("map_values", v=vt)
        arg_instrs = self.translate_expr(call.args[0], env)
        if arg_instrs is None:
            return None
        ins: list[str] = list(arg_instrs)
        ins.append(f"call {wasm_name}")
        return ins

    @staticmethod
    def _split_map_type_args(name: str) -> tuple[str, str] | None:
        """Split 'Map<K, V>' into (K, V) with nesting-aware comma split.

        Handles nested generics like Map<Result<Int, Bool>, String>
        by tracking angle-bracket depth.
        """
        inner = name[4:-1]  # strip "Map<" and ">"
        depth = 0
        # A refinement's predicate is one atom (#1674).
        for i, ch in enumerate(naming.mask_refinements(name)[4:-1]):
            if ch == "<":
                depth += 1
            elif ch == ">":
                depth -= 1
            elif ch == "," and depth == 0:
                k = inner[:i].strip()
                v = inner[i + 1:].strip()
                if k and v:
                    return (k, v)
        return None


    # ── Set<T> ─────────────────────────────────────────────────────


    def _translate_set_new(
        self, call: "ast.FnCall", env: WasmSlotEnv,
    ) -> list[str] | None:
        """set_new() → the header of an empty Set; see ``_translate_map_new``."""
        return [f"call {self._collection_fn('set_new')}"]

    def _translate_set_add(
        self, call: "ast.FnCall", env: WasmSlotEnv,
    ) -> list[str] | None:
        """set_add(s, elem) → i32, a Set header with the element (``s``
        itself when the element is present)."""
        elem_type = self._type_name_of(call.args[1])
        et = self._map_wasm_tag(elem_type)

        if et is None:
            # #475 finding 5 — Map<K, V> / Set<T> with Array-typed
            # K, V, or element doesn't have a generated operation yet;
            # #1075 — a zero-size (Unit-erasing) K, V, or element has
            # no value to pass through one (annotated spellings are
            # E135 at check; this is the inference-only backstop).
            raise CodegenSkip(
                call,
                "Map/Set with an Array-typed or zero-size key, value, or element is not supported",
            )

        wasm_name = self._collection_fn("set_add", e=et)
        ins: list[str] = []
        arg0 = self.translate_expr(call.args[0], env)
        if arg0 is None:
            return None
        ins.extend(arg0)
        for arg in call.args[1:]:
            arg_instrs = self.translate_expr(arg, env)
            if arg_instrs is None:
                return None
            # The element is `T`'s argument: its refinement checked as a
            # map value's is (#1861), against its row's target, its sign
            # where `T` is `Nat`, and (#1542) where a composite coercion
            # makes it a `Nat`.
            arg_instrs = self._emit_written_store_guard(
                arg_instrs, arg, "set element insert", env)
            ins.extend(self._guard_nat_narrowing(arg_instrs, arg))
        ins.append(f"call {wasm_name}")
        return ins

    def _emit_written_store_guard(
        self, value: list[str], arg: ast.Expr, where: str, env: WasmSlotEnv,
    ) -> list[str]:
        """*value*, a `set_add` element or a `map_insert` key, behind the
        check of its `refine_bind` row where the table gives the row a check
        of its own, against the refinement as the program writes it
        (:meth:`ObligationTable.guard_type_expr`, the one decision the table
        holds the row guardable by): its predicate reads its binder by the
        base it was written over (`@Count.0` for `type Count = Int`), which a
        type minted from the resolved base does not name (#1861).  The
        local's width is the resolved row target's, as at a closure
        argument: the written base names the binder, not the representation
        (`{ @Scalar<Int> | ... }` for `type Scalar<T> = T` is an `Int`, which
        the written expression's alias chase, followed by name with no
        argument bound, reads as `T`)."""
        row = self._row(arg, "refine_bind")
        if not self._checked(row):
            return value
        assert row is not None  # noqa: S101 — `_checked`
        te = self.obligations.guard_type_expr(row.target)
        wasm_ty = self._width_of(row.target)
        # The table holds a store row guardable only where guard_type_expr
        # writes its type, over a scalar resolved base, which has a width.  Two
        # tests, not one condition of `or`s: with both operands false, `or` to
        # `and` cannot be told apart.
        if te is None:
            raise CodegenInvariantError(
                "the obligation table holds a store's refinement guardable, and this lowering writes no type for it (#1861)", arg,  # pragma: no mutate — unreachable: as the comment above the test says
            )
        if wasm_ty is None:
            raise CodegenInvariantError(
                "the obligation table holds a store's refinement guardable, and this lowering writes no width for it (#1861)", arg,  # pragma: no mutate — unreachable: as the comment above the test says
            )
        tmp = self.alloc_local(wasm_ty)
        guard = self._emit_bind_refine_guard(
            te, tmp, where,
            arg,  # pragma: no mutate — equivalent: the node locates only the internal error a guardable row with no guard raises and the check's record, which the join matches by its row
            env, row=row)
        return [*value, f"local.tee {tmp}", *guard]

    def _translate_set_contains(
        self, call: "ast.FnCall", env: WasmSlotEnv,
    ) -> list[str] | None:
        """set_contains(s, elem) → Bool."""
        elem_type = self._type_name_of(call.args[1])
        et = self._map_wasm_tag(elem_type)

        if et is None:
            # #475 finding 5 — Map<K, V> / Set<T> with Array-typed
            # K, V, or element doesn't have a generated operation yet;
            # #1075 — a zero-size (Unit-erasing) K, V, or element has
            # no value to pass through one (annotated spellings are
            # E135 at check; this is the inference-only backstop).
            raise CodegenSkip(
                call,
                "Map/Set with an Array-typed or zero-size key, value, or element is not supported",
            )

        wasm_name = self._collection_fn("set_contains", e=et)
        ins: list[str] = []
        arg0 = self.translate_expr(call.args[0], env)
        if arg0 is None:
            return None
        ins.extend(arg0)
        for arg in call.args[1:]:
            arg_instrs = self.translate_expr(arg, env)
            if arg_instrs is None:
                return None
            # The element is `T`'s argument: checked where `T` is `Nat`.
            ins.extend(self._guard_nat_instantiated_arg(arg, arg_instrs))
        ins.append(f"call {wasm_name}")
        return ins

    def _translate_set_remove(
        self, call: "ast.FnCall", env: WasmSlotEnv,
    ) -> list[str] | None:
        """set_remove(s, elem) → i32, a Set header without the element
        (``s`` itself when the element is absent)."""
        elem_type = self._type_name_of(call.args[1])
        et = self._map_wasm_tag(elem_type)

        if et is None:
            # #475 finding 5 — Map<K, V> / Set<T> with Array-typed
            # K, V, or element doesn't have a generated operation yet;
            # #1075 — a zero-size (Unit-erasing) K, V, or element has
            # no value to pass through one (annotated spellings are
            # E135 at check; this is the inference-only backstop).
            raise CodegenSkip(
                call,
                "Map/Set with an Array-typed or zero-size key, value, or element is not supported",
            )

        wasm_name = self._collection_fn("set_remove", e=et)
        ins: list[str] = []
        arg0 = self.translate_expr(call.args[0], env)
        if arg0 is None:
            return None
        ins.extend(arg0)
        for arg in call.args[1:]:
            arg_instrs = self.translate_expr(arg, env)
            if arg_instrs is None:
                return None
            # The element is `T`'s argument: checked where `T` is `Nat`.
            ins.extend(self._guard_nat_instantiated_arg(arg, arg_instrs))
        ins.append(f"call {wasm_name}")
        return ins

    def _translate_set_size(
        self, arg: "ast.Expr", env: WasmSlotEnv,
    ) -> list[str] | None:
        """set_size(s) → i64 (Int): the count the header holds."""
        wasm_name = self._collection_fn("set_size")
        arg_instrs = self.translate_expr(arg, env)
        if arg_instrs is None:
            return None
        ins: list[str] = list(arg_instrs)
        ins.append(f"call {wasm_name}")
        return ins

    def _translate_set_to_array(
        self, call: "ast.FnCall", env: WasmSlotEnv,
    ) -> list[str] | None:
        """set_to_array(s) → Array<T>, in insertion order."""
        elem_type = self._type_arg_name_of(call.args[0], 0)
        et = self._map_wasm_tag(elem_type)

        if et is None:
            # #475 finding 5 — Map<K, V> / Set<T> with Array-typed
            # K, V, or element doesn't have a generated operation yet;
            # #1075 — a zero-size (Unit-erasing) K, V, or element has
            # no value to pass through one (annotated spellings are
            # E135 at check; this is the inference-only backstop).
            raise CodegenSkip(
                call,
                "Map/Set with an Array-typed or zero-size key, value, or element is not supported",
            )

        wasm_name = self._collection_fn("set_to_array", e=et)
        arg_instrs = self.translate_expr(call.args[0], env)
        if arg_instrs is None:
            return None
        ins: list[str] = list(arg_instrs)
        ins.append(f"call {wasm_name}")
        return ins
