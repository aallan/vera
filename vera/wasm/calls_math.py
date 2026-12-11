"""Math and numeric conversion translation mixin for WasmContext.

Handles: abs, min, max, floor, ceil, round, sqrt, pow, float_is_nan,
float_is_infinite, nan, infinity; log/log2/log10, sin/cos/tan/asin/
acos/atan/atan2, pi/e constants, sign/clamp/float_clamp (#467);
and numeric conversions (int_to_float, float_to_int, nat_to_int,
int_to_nat, byte_to_int, int_to_byte).
"""

from __future__ import annotations

from vera import ast
from vera.wasm.helpers import WasmSlotEnv, gc_shadow_push


class CallsMathMixin:
    """Methods for translating math and numeric conversion built-ins."""

    # -----------------------------------------------------------------
    # Numeric math builtins
    # -----------------------------------------------------------------

    def _translate_abs(
        self, arg: ast.Expr, env: WasmSlotEnv, *, at: ast.Node | None,
    ) -> list[str] | None:
        """Translate abs(@Int) → @Nat (i64).

        WASM has no i64.abs; uses ``select`` on (value, -value, value>=0).
        The one argument whose absolute value no `@Nat` holds is `-2^63`
        (its negation is `2^63`, past i64.MAX, spec §2.2), so the call
        traps there as an ``overflow``: the runtime half of the
        ``int_overflow`` obligation the verifier records at the call.
        """
        arg_instrs = self.translate_expr(arg, env)
        if arg_instrs is None:
            return None
        tmp = self.alloc_local("i64")
        instructions: list[str] = []
        instructions.extend(arg_instrs)
        instructions.append(f"local.set {tmp}")
        instructions.append(f"local.get {tmp}")
        instructions.append(f"i64.const {-(2 ** 63)}")
        instructions.append("i64.eq")
        instructions.append("if")
        instructions.extend(
            f"  {i}" for i in self._emit_trap(
                "wasm/calls_math.py:_translate_abs",
                row=self._row(at, "int_overflow")))
        instructions.append("end")
        # select(val_if_true, val_if_false, cond)
        instructions.append(f"local.get {tmp}")          # value (cond true)
        instructions.append("i64.const 0")
        instructions.append(f"local.get {tmp}")
        instructions.append("i64.sub")                    # -value (cond false)
        instructions.append(f"local.get {tmp}")
        instructions.append("i64.const 0")
        instructions.append("i64.ge_s")                   # value >= 0
        instructions.append("select")
        return instructions

    def _translate_min(
        self, arg_a: ast.Expr, arg_b: ast.Expr, env: WasmSlotEnv,
    ) -> list[str] | None:
        """Translate min(@Int, @Int) → @Int.

        Uses ``i64.lt_s`` + ``select``.
        """
        a_instrs = self.translate_expr(arg_a, env)
        b_instrs = self.translate_expr(arg_b, env)
        if a_instrs is None or b_instrs is None:
            return None
        tmp_a = self.alloc_local("i64")
        tmp_b = self.alloc_local("i64")
        instructions: list[str] = []
        instructions.extend(a_instrs)
        instructions.append(f"local.set {tmp_a}")
        instructions.extend(b_instrs)
        instructions.append(f"local.set {tmp_b}")
        # select(a, b, a < b) → a if a < b else b
        instructions.append(f"local.get {tmp_a}")
        instructions.append(f"local.get {tmp_b}")
        instructions.append(f"local.get {tmp_a}")
        instructions.append(f"local.get {tmp_b}")
        instructions.append("i64.lt_s")
        instructions.append("select")
        return instructions

    def _translate_max(
        self, arg_a: ast.Expr, arg_b: ast.Expr, env: WasmSlotEnv,
    ) -> list[str] | None:
        """Translate max(@Int, @Int) → @Int.

        Uses ``i64.gt_s`` + ``select``.
        """
        a_instrs = self.translate_expr(arg_a, env)
        b_instrs = self.translate_expr(arg_b, env)
        if a_instrs is None or b_instrs is None:
            return None
        tmp_a = self.alloc_local("i64")
        tmp_b = self.alloc_local("i64")
        instructions: list[str] = []
        instructions.extend(a_instrs)
        instructions.append(f"local.set {tmp_a}")
        instructions.extend(b_instrs)
        instructions.append(f"local.set {tmp_b}")
        # select(a, b, a > b) → a if a > b else b
        instructions.append(f"local.get {tmp_a}")
        instructions.append(f"local.get {tmp_b}")
        instructions.append(f"local.get {tmp_a}")
        instructions.append(f"local.get {tmp_b}")
        instructions.append("i64.gt_s")
        instructions.append("select")
        return instructions

    #: The two ends of the domain `i64.trunc_f64_s` converts without
    #: trapping: every value in ``[-2^63, 2^63)``, both bounds being exact
    #: in f64.  NaN compares false against both, so it falls outside.
    _TRUNC_LOW = "-9223372036854775808"
    _TRUNC_HIGH = "9223372036854775808"

    def _trunc_after_domain_check(self, trap: list[str]) -> list[str]:
        """``i64.trunc_f64_s`` behind the check that makes it total (#1479).

        With the f64 on the stack: trap through *trap* — the caller's own
        ``float_conversion`` signal — unless the value lies in
        ``[-2^63, 2^63)``, then truncate.  The native instruction traps on
        exactly the values outside that range (and NaN), so it can no longer
        trap here; before this check it did, as ``unknown`` for NaN and as
        ``overflow`` — whose Fix is about integer arithmetic — for a value
        too large."""
        tmp = self.alloc_local("f64")
        return [
            f"local.tee {tmp}",
            f"f64.const {self._TRUNC_LOW}",
            "f64.ge",
            f"local.get {tmp}",
            f"f64.const {self._TRUNC_HIGH}",
            "f64.lt",
            "i32.and",
            "i32.eqz",
            "if",
            *(f"  {i}" for i in trap),
            "end",
            f"local.get {tmp}",
            "i64.trunc_f64_s",
        ]

    def _float_conversion_message(self, at: ast.Node | None) -> str:
        """The `float_conversion` message: the conversion, and its domain."""
        call = ast.format_expr(at) if isinstance(at, ast.Expr) else "the call"
        return (
            f"Float64 to Int conversion out of range{self._at_line(at)}: "
            f"`{call}` needs a finite value in [-2^63, 2^63); it was NaN, "
            "infinite, or outside that range."
        )

    def _translate_floor(
        self, arg: ast.Expr, env: WasmSlotEnv, *, at: ast.Node | None,
    ) -> list[str] | None:
        """Translate floor(@Float64) → @Int.

        WASM: ``f64.floor`` then ``i64.trunc_f64_s``.
        Signals ``float_conversion`` and traps on NaN, an infinity or a
        value outside the i64 range (#1479).
        """
        arg_instrs = self.translate_expr(arg, env)
        if arg_instrs is None:
            return None
        instructions: list[str] = []
        instructions.extend(arg_instrs)
        instructions.append("f64.floor")
        instructions.extend(self._trunc_after_domain_check(self._emit_trap(
            "wasm/calls_math.py:_translate_floor",
            row=self._row(at, "float_to_int_domain"),
            message=self._float_conversion_message(at))))
        return instructions

    def _translate_ceil(
        self, arg: ast.Expr, env: WasmSlotEnv, *, at: ast.Node | None,
    ) -> list[str] | None:
        """Translate ceil(@Float64) → @Int.

        WASM: ``f64.ceil`` then ``i64.trunc_f64_s``.
        Signals ``float_conversion`` and traps on NaN, an infinity or a
        value outside the i64 range (#1479).
        """
        arg_instrs = self.translate_expr(arg, env)
        if arg_instrs is None:
            return None
        instructions: list[str] = []
        instructions.extend(arg_instrs)
        instructions.append("f64.ceil")
        instructions.extend(self._trunc_after_domain_check(self._emit_trap(
            "wasm/calls_math.py:_translate_ceil",
            row=self._row(at, "float_to_int_domain"),
            message=self._float_conversion_message(at))))
        return instructions

    def _translate_round(
        self, arg: ast.Expr, env: WasmSlotEnv, *, at: ast.Node | None,
    ) -> list[str] | None:
        """Translate round(@Float64) → @Int: the nearest integer, a tie
        away from zero (spec §9.6.9, #1978).

        WASM has no instruction for that rule (``f64.nearest`` takes a tie
        to the even neighbour), so: ``t = f64.trunc(x)``, then
        ``t + copysign(1, x)`` where ``|x - t| >= 0.5``, else ``t``.  Every
        step is exact: ``x - t`` is the fraction ``f64.trunc`` dropped, and
        a value with a fraction is below ``2^52`` in magnitude, so adding
        one to ``t`` is exact too; at or above ``2^52`` the fraction is
        zero and ``t`` is ``x``.  NaN and an infinity reach the domain
        check unchanged (``x - t`` is NaN, and the comparison is false).
        Then ``i64.trunc_f64_s``, which signals ``float_conversion`` and
        traps on NaN, an infinity or a value outside the i64 range (#1479).
        """
        arg_instrs = self.translate_expr(arg, env)
        if arg_instrs is None:
            return None
        x = self.alloc_local("f64")
        t = self.alloc_local("f64")
        instructions: list[str] = []
        instructions.extend(arg_instrs)
        instructions += [
            f"local.tee {x}",
            "f64.trunc",
            f"local.tee {t}",
            # The step: copysign(1, x) where |x - t| >= 0.5, else 0.
            "f64.const 1.0",
            f"local.get {x}",
            "f64.copysign",
            "f64.const 0.0",
            f"local.get {x}",
            f"local.get {t}",
            "f64.sub",
            "f64.abs",
            "f64.const 0.5",
            "f64.ge",
            "select",
            "f64.add",
        ]
        instructions.extend(self._trunc_after_domain_check(self._emit_trap(
            "wasm/calls_math.py:_translate_round",
            row=self._row(at, "float_to_int_domain"),
            message=self._float_conversion_message(at))))
        return instructions

    def _translate_sqrt(
        self, arg: ast.Expr, env: WasmSlotEnv,
    ) -> list[str] | None:
        """Translate sqrt(@Float64) → @Float64.

        Single WASM instruction: ``f64.sqrt``.
        Returns NaN for negative inputs (IEEE 754).
        """
        arg_instrs = self.translate_expr(arg, env)
        if arg_instrs is None:
            return None
        instructions: list[str] = []
        instructions.extend(arg_instrs)
        instructions.append("f64.sqrt")
        return instructions

    def _translate_pow(
        self, base_arg: ast.Expr, exp_arg: ast.Expr, env: WasmSlotEnv,
    ) -> list[str] | None:
        """Translate pow(@Float64, @Int) → @Float64.

        Exponentiation by squaring.  Handles negative exponents by
        computing the reciprocal: ``pow(x, -n) = 1.0 / pow(x, n)``.
        """
        base_instrs = self.translate_expr(base_arg, env)
        exp_instrs = self.translate_expr(exp_arg, env)
        if base_instrs is None or exp_instrs is None:
            return None
        base_tmp = self.alloc_local("f64")
        exp_tmp = self.alloc_local("i64")
        result_tmp = self.alloc_local("f64")
        b_tmp = self.alloc_local("f64")
        neg_flag = self.alloc_local("i32")
        instructions: list[str] = []
        # Evaluate and store base
        instructions.extend(base_instrs)
        instructions.append(f"local.set {base_tmp}")
        # Evaluate exponent (already i64 from Int)
        instructions.extend(exp_instrs)
        instructions.append(f"local.set {exp_tmp}")
        # Handle negative exponent: save flag, negate if needed
        instructions.append(f"local.get {exp_tmp}")
        instructions.append("i64.const 0")
        instructions.append("i64.lt_s")
        instructions.append(f"local.set {neg_flag}")
        instructions.append(f"local.get {neg_flag}")
        instructions.append("if")
        instructions.append("  i64.const 0")
        instructions.append(f"  local.get {exp_tmp}")
        instructions.append("  i64.sub")
        instructions.append(f"  local.set {exp_tmp}")
        instructions.append("end")
        # result = 1.0, b = base
        instructions.append("f64.const 1.0")
        instructions.append(f"local.set {result_tmp}")
        instructions.append(f"local.get {base_tmp}")
        instructions.append(f"local.set {b_tmp}")
        # Loop: exponentiation by squaring
        instructions.append("block $pow_break")
        instructions.append("  loop $pow_loop")
        instructions.append(f"    local.get {exp_tmp}")
        instructions.append("    i64.eqz")
        instructions.append("    br_if $pow_break")
        # if exp & 1: result *= b
        instructions.append(f"    local.get {exp_tmp}")
        instructions.append("    i64.const 1")
        instructions.append("    i64.and")
        instructions.append("    i64.const 1")
        instructions.append("    i64.eq")
        instructions.append("    if")
        instructions.append(f"      local.get {result_tmp}")
        instructions.append(f"      local.get {b_tmp}")
        instructions.append("      f64.mul")
        instructions.append(f"      local.set {result_tmp}")
        instructions.append("    end")
        # b *= b
        instructions.append(f"    local.get {b_tmp}")
        instructions.append(f"    local.get {b_tmp}")
        instructions.append("    f64.mul")
        instructions.append(f"    local.set {b_tmp}")
        # exp >>= 1
        instructions.append(f"    local.get {exp_tmp}")
        instructions.append("    i64.const 1")
        instructions.append("    i64.shr_u")
        instructions.append(f"    local.set {exp_tmp}")
        instructions.append("    br $pow_loop")
        instructions.append("  end")
        instructions.append("end")
        # If negative exponent: result = 1.0 / result
        instructions.append(f"local.get {neg_flag}")
        instructions.append("if")
        instructions.append("  f64.const 1.0")
        instructions.append(f"  local.get {result_tmp}")
        instructions.append("  f64.div")
        instructions.append(f"  local.set {result_tmp}")
        instructions.append("end")
        instructions.append(f"local.get {result_tmp}")
        return instructions

    # ------------------------------------------------------------------
    # Numeric type conversions
    # ------------------------------------------------------------------

    def _translate_to_float(
        self, arg: ast.Expr, env: WasmSlotEnv,
    ) -> list[str] | None:
        """Translate to_float(@Int) → @Float64.  WASM: f64.convert_i64_s."""
        arg_instrs = self.translate_expr(arg, env)
        if arg_instrs is None:
            return None
        instructions: list[str] = []
        instructions.extend(arg_instrs)
        instructions.append("f64.convert_i64_s")
        return instructions

    def _translate_float_to_int(
        self, arg: ast.Expr, env: WasmSlotEnv, *, at: ast.Node | None,
    ) -> list[str] | None:
        """Translate float_to_int(@Float64) → @Int.

        WASM: i64.trunc_f64_s (truncation toward zero), behind the same
        ``float_conversion`` domain check as floor/ceil/round (#1479).
        """
        arg_instrs = self.translate_expr(arg, env)
        if arg_instrs is None:
            return None
        instructions: list[str] = []
        instructions.extend(arg_instrs)
        instructions.extend(self._trunc_after_domain_check(self._emit_trap(
            "wasm/calls_math.py:_translate_float_to_int",
            row=self._row(at, "float_to_int_domain"),
            message=self._float_conversion_message(at))))
        return instructions

    def _translate_nat_to_int(
        self, arg: ast.Expr, env: WasmSlotEnv,
    ) -> list[str] | None:
        """Translate nat_to_int(@Nat) → @Int.  Identity (both i64).

        The VALUE is an identity; the BOUNDARY is not.  An `@Int` argument
        narrowing into this `@Nat` formal is a narrowing like any other, and
        this was the one `@Nat` builtin emitting no guard — its siblings got
        theirs in #756, and this one was passed over precisely because it has
        no lowering step for a check to fall out of.  Having no work to attach
        a guard to is why it must be added deliberately, not a reason to omit
        it: without it an unverified compile stores a negative through a
        `@Nat` binder and returns it untrapped (#754's residual class,
        measured in #1362).
        """
        instrs = self.translate_expr(arg, env)
        if instrs is not None:
            instrs = self._guard_nat_narrowing(instrs, arg)
        return instrs

    def _translate_int_to_nat(
        self, arg: ast.Expr, env: WasmSlotEnv,
    ) -> list[str] | None:
        """Translate int_to_nat(@Int) → @Option<Nat> (i32 heap pointer).

        Option<Nat> layout (16 bytes, uniform for both variants):
          None:      [tag=0 : i32] [pad 12]
          Some(Nat): [tag=1 : i32] [pad 4] [value : i64]
        """
        arg_instrs = self.translate_expr(arg, env)
        if arg_instrs is None:
            return None

        self.needs_alloc = True
        val = self.alloc_local("i64")
        out = self.alloc_local("i32")

        ins: list[str] = []
        ins.extend(arg_instrs)
        ins.append(f"local.set {val}")

        # Allocate 16 bytes (largest variant: Some(i64))
        ins.append("i32.const 16")
        ins.append("call $alloc")
        ins.append(f"local.set {out}")

        # Check: val >= 0?
        ins.append(f"local.get {val}")
        ins.append("i64.const 0")
        ins.append("i64.ge_s")
        ins.append("if")
        # -- Some path: tag=1, value at offset 8
        ins.append(f"  local.get {out}")
        ins.append("  i32.const 1")
        ins.append("  i32.store")           # tag = 1 (Some)
        ins.extend(f"  {x}" for x in gc_shadow_push(out))
        ins.append(f"  local.get {out}")
        ins.append(f"  local.get {val}")
        ins.append("  i64.store offset=8")  # Nat value
        ins.append("else")
        # -- None path: tag=0
        ins.append(f"  local.get {out}")
        ins.append("  i32.const 0")
        ins.append("  i32.store")           # tag = 0 (None)
        ins.extend(f"  {x}" for x in gc_shadow_push(out))
        ins.append("end")

        ins.append(f"local.get {out}")
        return ins

    def _translate_byte_to_int(
        self, arg: ast.Expr, env: WasmSlotEnv,
    ) -> list[str] | None:
        """Translate byte_to_int(@Byte) → @Int.  WASM: i64.extend_i32_u."""
        arg_instrs = self.translate_expr(arg, env)
        if arg_instrs is None:
            return None
        instructions: list[str] = []
        instructions.extend(arg_instrs)
        instructions.append("i64.extend_i32_u")
        return instructions

    def _translate_int_to_byte(
        self, arg: ast.Expr, env: WasmSlotEnv,
    ) -> list[str] | None:
        """Translate int_to_byte(@Int) → @Option<Byte> (i32 heap pointer).

        Option<Byte> layout (8 bytes, uniform for both variants):
          None:       [tag=0 : i32] [pad 4]
          Some(Byte): [tag=1 : i32] [value : i32]
        """
        arg_instrs = self.translate_expr(arg, env)
        if arg_instrs is None:
            return None

        self.needs_alloc = True
        val = self.alloc_local("i64")
        out = self.alloc_local("i32")

        ins: list[str] = []
        ins.extend(arg_instrs)
        ins.append(f"local.set {val}")

        # Allocate 8 bytes (both variants fit in 8)
        ins.append("i32.const 8")
        ins.append("call $alloc")
        ins.append(f"local.set {out}")

        # Check: 0 <= val <= 255
        ins.append(f"local.get {val}")
        ins.append("i64.const 0")
        ins.append("i64.ge_s")
        ins.append(f"local.get {val}")
        ins.append("i64.const 255")
        ins.append("i64.le_s")
        ins.append("i32.and")
        ins.append("if")
        # -- Some path: tag=1, i32.wrap_i64(val) at offset 4
        ins.append(f"  local.get {out}")
        ins.append("  i32.const 1")
        ins.append("  i32.store")            # tag = 1 (Some)
        ins.extend(f"  {x}" for x in gc_shadow_push(out))
        ins.append(f"  local.get {out}")
        ins.append(f"  local.get {val}")
        ins.append("  i32.wrap_i64")
        ins.append("  i32.store offset=4")   # Byte value
        ins.append("else")
        # -- None path: tag=0
        ins.append(f"  local.get {out}")
        ins.append("  i32.const 0")
        ins.append("  i32.store")            # tag = 0 (None)
        ins.extend(f"  {x}" for x in gc_shadow_push(out))
        ins.append("end")

        ins.append(f"local.get {out}")
        return ins

    # -- Float64 predicates and constants ----------------------------

    def _translate_is_nan(
        self, arg: ast.Expr, env: WasmSlotEnv,
    ) -> list[str] | None:
        """Translate is_nan(@Float64) → @Bool.

        WASM: NaN is the only float value not equal to itself.
        ``f64.ne(x, x)`` returns i32(1) for NaN, i32(0) otherwise.
        """
        arg_instrs = self.translate_expr(arg, env)
        if arg_instrs is None:
            return None
        tmp = self.alloc_local("f64")
        instructions: list[str] = []
        instructions.extend(arg_instrs)
        instructions.append(f"local.tee {tmp}")
        instructions.append(f"local.get {tmp}")
        instructions.append("f64.ne")
        return instructions

    def _translate_is_infinite(
        self, arg: ast.Expr, env: WasmSlotEnv,
    ) -> list[str] | None:
        """Translate is_infinite(@Float64) → @Bool.

        WASM: ``f64.abs(x) == inf`` returns i32(1) for ±∞, i32(0) otherwise.
        This correctly returns false for NaN since NaN comparisons are false.
        """
        arg_instrs = self.translate_expr(arg, env)
        if arg_instrs is None:
            return None
        instructions: list[str] = []
        instructions.extend(arg_instrs)
        instructions.append("f64.abs")
        instructions.append("f64.const inf")
        instructions.append("f64.eq")
        return instructions

    def _translate_nan(self) -> list[str]:
        """Translate nan() → @Float64.

        WASM: ``f64.const nan`` pushes a quiet NaN onto the stack.
        """
        return ["f64.const nan"]

    def _translate_infinity(self) -> list[str]:
        """Translate infinity() → @Float64.

        WASM: ``f64.const inf`` pushes positive infinity onto the stack.
        """
        return ["f64.const inf"]

    # -----------------------------------------------------------------
    # Math built-ins — #467: log, trig, constants, numeric utilities.
    # -----------------------------------------------------------------

    def _translate_math_unary_host(
        self, op_name: str, arg: ast.Expr, env: WasmSlotEnv,
    ) -> list[str] | None:
        """Translate log/log2/log10/sin/cos/tan/asin/acos/atan → host call.

        These aren't expressible as WASM instructions — there's no
        ``f64.log`` or ``f64.sin``.  We emit a host import call
        (``call $vera.{op_name}``) and add the op to
        ``_host_imports_used`` so ``codegen/assembly.py`` emits the
        matching ``(import "vera" "{op_name}" ...)`` declaration.
        IEEE 754 semantics (NaN for out-of-domain, ±inf for
        overflow) are preserved by the underlying Python ``math``
        or JS ``Math`` implementations.
        """
        arg_instrs = self.translate_expr(arg, env)
        if arg_instrs is None:
            return None
        self._host_imports_used.add(op_name)
        return [*arg_instrs, f"call $vera.{op_name}"]

    def _translate_atan2(
        self, y_arg: ast.Expr, x_arg: ast.Expr, env: WasmSlotEnv,
    ) -> list[str] | None:
        """Translate ``atan2(y, x) → Float64`` — quadrant-correct angle.

        Host-imported two-arg version.  Unlike ``atan(x)`` which is
        single-arg and ambiguous about quadrant, ``atan2(y, x)``
        returns the angle from `+x` to the vector `(x, y)` in
        ``[-π, π]``.  The argument order mirrors POSIX / IEEE /
        Python / JS conventions: `atan2(y, x)`, not `atan2(x, y)`.
        """
        y_instrs = self.translate_expr(y_arg, env)
        x_instrs = self.translate_expr(x_arg, env)
        if y_instrs is None or x_instrs is None:
            return None
        self._host_imports_used.add("atan2")
        return [*y_instrs, *x_instrs, "call $vera.atan2"]

    def _translate_pi(self) -> list[str]:
        """Translate ``pi() → Float64`` as ``f64.const 3.14…``.

        Inlined rather than host-imported — a host call round trip
        just to return a constant would waste a dozen nanoseconds
        per call.  Uses the same 17-digit representation as
        ``math.pi`` / ``Math.PI`` so the value round-trips exactly
        across Python / browser runtimes.
        """
        return ["f64.const 3.141592653589793"]

    def _translate_e(self) -> list[str]:
        """Translate ``e() → Float64`` as ``f64.const 2.71…``.

        Same rationale as ``_translate_pi``.
        """
        return ["f64.const 2.718281828459045"]

    def _translate_sign(
        self, arg: ast.Expr, env: WasmSlotEnv,
    ) -> list[str] | None:
        """Translate ``sign(@Int) → @Int`` inline as `(x > 0) - (x < 0)`.

        Returns `-1`, `0`, or `+1`.  Encoded as two comparisons and
        a subtraction: `i64.gt_s` minus `i64.lt_s`, widened back to
        i64 via ``i64.extend_i32_s``.  No branches.
        """
        arg_instrs = self.translate_expr(arg, env)
        if arg_instrs is None:
            return None
        tmp = self.alloc_local("i64")
        return [
            *arg_instrs,
            f"local.set {tmp}",
            # (x > 0)
            f"local.get {tmp}",
            "i64.const 0",
            "i64.gt_s",
            "i64.extend_i32_s",
            # (x < 0)
            f"local.get {tmp}",
            "i64.const 0",
            "i64.lt_s",
            "i64.extend_i32_s",
            # gt - lt  ∈ {-1, 0, +1}
            "i64.sub",
        ]

    def _domain_message(self, at: ast.Node | None) -> str:
        """The message of the check of a built-in's declared domain at the
        call *at* (#1978), reported through the contract channel: the
        runtime half of the call's ``call_pre`` row, the obligation the
        verifier records for the domain at the same call."""
        from vera.builtin_domains import violation_message

        if not isinstance(at, ast.FnCall):  # pragma: no cover — ARGS_AT
            raise TypeError("a domain check needs its call")
        return violation_message(at, self._at_line(at))

    def _translate_clamp(
        self,
        val_arg: ast.Expr,
        min_arg: ast.Expr,
        max_arg: ast.Expr,
        env: WasmSlotEnv,
        *,
        at: ast.Node | None,
    ) -> list[str] | None:
        """Translate ``clamp(@Int, @Int, @Int) → @Int`` inline.

        `clamp(v, lo, hi)` = `min(max(v, lo), hi)`, under the declared
        domain `lo <= hi` (spec §9.6.10, #1978): the call checks it once
        its three arguments are evaluated, and a reversed interval reports
        the precondition and traps.  The clamp itself is two ``select``
        sequences — no branches.

        WASM ``select`` pops `[val1, val2, cond]` and pushes
        ``val1`` if ``cond != 0`` else ``val2``.  For ``max(v, lo)``
        we want ``v`` when ``v > lo``: stack = ``v; lo; (v > lo)``.
        Saving the intermediate into a local keeps the second
        ``select`` readable.
        """
        val_instrs = self.translate_expr(val_arg, env)
        min_instrs = self.translate_expr(min_arg, env)
        max_instrs = self.translate_expr(max_arg, env)
        if val_instrs is None or min_instrs is None or max_instrs is None:
            return None
        v = self.alloc_local("i64")
        lo = self.alloc_local("i64")
        hi = self.alloc_local("i64")
        mx = self.alloc_local("i64")  # max(v, lo) — intermediate
        return [
            *val_instrs, f"local.set {v}",
            *min_instrs, f"local.set {lo}",
            *max_instrs, f"local.set {hi}",
            # The domain: lo > hi is outside it.
            f"local.get {lo}",
            f"local.get {hi}",
            "i64.gt_s",
            "if",
            *(f"  {i}" for i in self._emit_trap(
                "wasm/calls_math.py:_translate_clamp",
                row=self._row(at, "call_pre") if at is not None else None,
                message=self._domain_message(at))),
            "end",
            # max(v, lo): select v if (v > lo) else lo.
            f"local.get {v}",
            f"local.get {lo}",
            f"local.get {v}",
            f"local.get {lo}",
            "i64.gt_s",
            "select",
            f"local.set {mx}",
            # min(mx, hi): select mx if (mx < hi) else hi.
            f"local.get {mx}",
            f"local.get {hi}",
            f"local.get {mx}",
            f"local.get {hi}",
            "i64.lt_s",
            "select",
        ]

    def _translate_float_clamp(
        self,
        val_arg: ast.Expr,
        min_arg: ast.Expr,
        max_arg: ast.Expr,
        env: WasmSlotEnv,
        *,
        at: ast.Node | None,
    ) -> list[str] | None:
        """Translate ``float_clamp(@Float64, @Float64, @Float64) → @Float64``.

        The declared domain is `lo <= hi` with the IEEE ``f64.le`` (spec
        §9.6.10, #1978), false for a NaN bound, checked once the three
        arguments are evaluated.  The clamp is ``f64.max`` then
        ``f64.min``, which propagate a NaN ``v``: within valid bounds,
        ``float_clamp(nan(), lo, hi)`` is NaN.
        """
        val_instrs = self.translate_expr(val_arg, env)
        min_instrs = self.translate_expr(min_arg, env)
        max_instrs = self.translate_expr(max_arg, env)
        if val_instrs is None or min_instrs is None or max_instrs is None:
            return None
        v = self.alloc_local("f64")
        lo = self.alloc_local("f64")
        hi = self.alloc_local("f64")
        return [
            *val_instrs, f"local.set {v}",
            *min_instrs, f"local.set {lo}",
            *max_instrs, f"local.set {hi}",
            # The domain: anything but lo <= hi is outside it, a NaN
            # bound included.
            f"local.get {lo}",
            f"local.get {hi}",
            "f64.le",
            "i32.eqz",
            "if",
            *(f"  {i}" for i in self._emit_trap(
                "wasm/calls_math.py:_translate_float_clamp",
                row=self._row(at, "call_pre") if at is not None else None,
                message=self._domain_message(at))),
            "end",
            # max(v, lo)
            f"local.get {v}",
            f"local.get {lo}",
            "f64.max",
            # min(that, hi)
            f"local.get {hi}",
            "f64.min",
        ]
