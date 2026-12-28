"""Async translation mixin for WasmContext.

Handles ``async`` and ``await`` (#841): the fused concurrent lowering for
``async(Http.get/post(...))``, and the identity otherwise.
"""

from __future__ import annotations

from vera import ast
from vera.heap_layout import HANDLE_MASK
from vera.wasm.async_fusion import fused_async_arg_target, is_fused_future_type
from vera.wasm.calls_containers import _FUTURE_HANDLE_TAG, _WRAP_KIND_FUTURE
from vera.wasm.helpers import WasmSlotEnv


class CallsMarkupMixin:
    """Methods for translating the async built-ins."""

    # ---- Async builtins (#841) ----------------------------------------

    def _translate_async(
        self, arg: ast.Expr, env: WasmSlotEnv,
    ) -> list[str] | None:
        """Translate async(expr) → Future<T>.

        Two lowerings, decided by ``fused_async_arg_target`` (see
        ``vera/wasm/async_fusion.py`` for why the predicate must not
        be re-derived here):

        * Fused — ``async(Http.get/post(...))`` with call-free request
          args becomes one ``vera.async_http_*`` host import that
          submits the request to a host worker thread and returns the
          Future as a #578-tagged handle wrapper (kind 4), registered
          with the wrap table so an unawaited future is reclaimed via
          ``host_decref_handle``.
        * Eager (identity) — every other shape.  Future<T> is
          WASM-transparent, so the value IS the future.  The checker's
          W002 warns on the non-commutative eager cases.
        """
        target = fused_async_arg_target(arg)
        if target is None:
            instrs = self.translate_expr(arg, env)
            if instrs is None:
                return None
            # The value is `T`'s argument: checked where `T` is `Nat`, and
            # against the refinement the `Future`'s position holds it to.
            return self._emit_written_store_guard(
                self._guard_nat_instantiated_arg(arg, instrs), arg,
                "async value", env)
        assert isinstance(arg, ast.QualifiedCall)  # noqa: S101 — mypy narrowing; fused_async_arg_target guarantees the shape
        instructions: list[str] = []
        for http_arg in arg.args:
            arg_instrs = self.translate_expr(http_arg, env)
            if arg_instrs is None:
                return None
            instructions.extend(arg_instrs)
        self._host_imports_used.add(target)
        self.needs_alloc = True
        instructions.append(f"call $vera.{target}")
        # Wrap the returned raw handle (#573/#578): tag word, bit-31-tagged handle,
        # register_wrapper, shadow push.
        handle_tmp = self.alloc_local("i32")
        wrapper_tmp = self.alloc_local("i32")
        instructions.append(f"local.set {handle_tmp}")
        instructions.extend(
            self._emit_wrap_handle(
                _WRAP_KIND_FUTURE, handle_tmp, wrapper_tmp,
            ),
        )
        return instructions

    def _translate_await(
        self, arg: ast.Expr, env: WasmSlotEnv,
    ) -> list[str] | None:
        """Translate await(future) → T.

        For a value the checker typed ``Future<Result<String, String>>``,
        the only type a fused future inhabits, whatever the expression's
        shape (a slot, a call, an ``apply_fn`` of any closure, a join, an
        element), emit a runtime probe of the
        value's first word: the fused wrapper's tag (0xFEEDC004) can
        never collide with an eager Result pointer's constructor tag,
        and both are valid heap pointers, so the load is always safe.
        Fused → unwrap the bit-31-tagged handle and block on
        ``vera.async_await`` (the host resolves the worker's result and
        builds the Result ADT on the guest thread); eager → the value
        already IS the result.

        Everything else keeps the identity lowering — value-typed
        futures (e.g. Future<Int>, an i64) can never hold a fused
        handle.
        """
        if not is_fused_future_type(self._type_of(arg)):
            return self.translate_expr(arg, env)
        arg_instrs = self.translate_expr(arg, env)
        if arg_instrs is None:
            return None
        self._host_imports_used.add("async_await")
        self.needs_alloc = True
        value_tmp = self.alloc_local("i32")
        return [
            *arg_instrs,
            f"local.tee {value_tmp}",
            "i32.load offset=0",
            f"i32.const {_FUTURE_HANDLE_TAG}",
            "i32.eq",
            "if (result i32)",
            f"local.get {value_tmp}",
            "i32.load offset=4",
            f"i32.const 0x{HANDLE_MASK:X}",
            "i32.and",
            "call $vera.async_await",
            "else",
            f"local.get {value_tmp}",
            "end",
        ]
