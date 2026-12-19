"""Operator and simple expression translation mixin for WasmContext."""

from __future__ import annotations

from collections.abc import Iterator
from contextlib import contextmanager
from typing import ClassVar

from vera import ast, naming
from vera.lowering import quantifier_predicate_shape_lowerable
from vera.monomorphize import resolve_type_alias
from vera.obligations.table import Evaluation, Row, return_leaves
from vera.types import STRING, TO_STRING_BUILTINS
from vera.skip import AdtEqNotDerivableError, CodegenInvariantError
from vera.wasm.helpers import (
    CellNames,
    WasmSlotEnv,
    field_layout,
    state_type_arg,
    type_implicit_range,
)


#: ``$vera_f64_rem``: C's ``fmod`` on two `f64`s, exact (#1978).  The
#: remainder of the significands by integer long division, one bit of the
#: exponent difference at a time, as musl's ``fmod`` computes it: the
#: truncated remainder of two `Float64` values is itself a `Float64`, so
#: nothing is rounded.  A NaN operand, an infinite dividend or a zero
#: divisor gives NaN; a dividend smaller in magnitude than the divisor (an
#: infinite divisor among them) is returned as it is; a zero result takes
#: the dividend's sign.  ``$ex`` and ``$ey`` are the unbiased-plus-1023
#: exponents, below 1 for a subnormal once its significand is normalised.
_F64_REM_FN = "\n".join((
    "  (func $vera_f64_rem (param $x f64) (param $y f64) (result f64)",
    "    (local $ux i64) (local $uy i64) (local $ex i64) (local $ey i64)",
    "    (local $sx i64) (local $i i64)",
    "    local.get $x",
    "    i64.reinterpret_f64",
    "    local.set $ux",
    "    local.get $y",
    "    i64.reinterpret_f64",
    "    local.set $uy",
    "    local.get $ux",
    "    i64.const 52",
    "    i64.shr_u",
    "    i64.const 2047",
    "    i64.and",
    "    local.set $ex",
    "    local.get $uy",
    "    i64.const 52",
    "    i64.shr_u",
    "    i64.const 2047",
    "    i64.and",
    "    local.set $ey",
    "    local.get $ux",
    "    i64.const -9223372036854775808",
    "    i64.and",
    "    local.set $sx",
    # A zero or NaN divisor, or a NaN or infinite dividend: NaN.
    "    local.get $uy",
    "    i64.const 1",
    "    i64.shl",
    "    i64.eqz",
    "    local.get $y",
    "    local.get $y",
    "    f64.ne",
    "    i32.or",
    "    local.get $ex",
    "    i64.const 2047",
    "    i64.eq",
    "    i32.or",
    "    if",
    "      f64.const nan",
    "      return",
    "    end",
    # |x| <= |y|: x itself, or a zero of x's sign where they are equal.
    "    local.get $ux",
    "    i64.const 1",
    "    i64.shl",
    "    local.get $uy",
    "    i64.const 1",
    "    i64.shl",
    "    i64.le_u",
    "    if",
    "      local.get $ux",
    "      i64.const 1",
    "      i64.shl",
    "      local.get $uy",
    "      i64.const 1",
    "      i64.shl",
    "      i64.eq",
    "      if",
    "        local.get $x",
    "        f64.const 0",
    "        f64.mul",
    "        return",
    "      end",
    "      local.get $x",
    "      return",
    "    end",
    # The significands, with the implicit bit, or normalised if subnormal.
    "    local.get $ex",
    "    i64.eqz",
    "    if",
    "      local.get $ux",
    "      i64.const 12",
    "      i64.shl",
    "      i64.clz",
    "      local.set $i",
    "      i64.const 0",
    "      local.get $i",
    "      i64.sub",
    "      local.set $ex",
    "      local.get $ux",
    "      local.get $i",
    "      i64.const 1",
    "      i64.add",
    "      i64.shl",
    "      local.set $ux",
    "    else",
    "      local.get $ux",
    "      i64.const 4503599627370495",
    "      i64.and",
    "      i64.const 4503599627370496",
    "      i64.or",
    "      local.set $ux",
    "    end",
    "    local.get $ey",
    "    i64.eqz",
    "    if",
    "      local.get $uy",
    "      i64.const 12",
    "      i64.shl",
    "      i64.clz",
    "      local.set $i",
    "      i64.const 0",
    "      local.get $i",
    "      i64.sub",
    "      local.set $ey",
    "      local.get $uy",
    "      local.get $i",
    "      i64.const 1",
    "      i64.add",
    "      i64.shl",
    "      local.set $uy",
    "    else",
    "      local.get $uy",
    "      i64.const 4503599627370495",
    "      i64.and",
    "      i64.const 4503599627370496",
    "      i64.or",
    "      local.set $uy",
    "    end",
    # Long division: one bit of the exponent difference per step.
    "    block $done",
    "      loop $step",
    "        local.get $ex",
    "        local.get $ey",
    "        i64.le_s",
    "        br_if $done",
    "        local.get $ux",
    "        local.get $uy",
    "        i64.sub",
    "        local.tee $i",
    "        i64.const 0",
    "        i64.ge_s",
    "        if",
    "          local.get $i",
    "          i64.eqz",
    "          if",
    "            local.get $x",
    "            f64.const 0",
    "            f64.mul",
    "            return",
    "          end",
    "          local.get $i",
    "          local.set $ux",
    "        end",
    "        local.get $ux",
    "        i64.const 1",
    "        i64.shl",
    "        local.set $ux",
    "        local.get $ex",
    "        i64.const 1",
    "        i64.sub",
    "        local.set $ex",
    "        br $step",
    "      end",
    "    end",
    "    local.get $ux",
    "    local.get $uy",
    "    i64.sub",
    "    local.tee $i",
    "    i64.const 0",
    "    i64.ge_s",
    "    if",
    "      local.get $i",
    "      i64.eqz",
    "      if",
    "        local.get $x",
    "        f64.const 0",
    "        f64.mul",
    "        return",
    "      end",
    "      local.get $i",
    "      local.set $ux",
    "    end",
    # Normalise: the leading bit back to bit 52.
    "    local.get $ux",
    "    i64.clz",
    "    i64.const 11",
    "    i64.sub",
    "    local.set $i",
    "    local.get $ux",
    "    local.get $i",
    "    i64.shl",
    "    local.set $ux",
    "    local.get $ex",
    "    local.get $i",
    "    i64.sub",
    "    local.set $ex",
    # Re-encode: a normal exponent, or shift down into a subnormal.
    "    local.get $ex",
    "    i64.const 0",
    "    i64.gt_s",
    "    if",
    "      local.get $ux",
    "      i64.const 4503599627370496",
    "      i64.sub",
    "      local.get $ex",
    "      i64.const 52",
    "      i64.shl",
    "      i64.or",
    "      local.set $ux",
    "    else",
    "      local.get $ux",
    "      i64.const 1",
    "      local.get $ex",
    "      i64.sub",
    "      i64.shr_u",
    "      local.set $ux",
    "    end",
    "    local.get $ux",
    "    local.get $sx",
    "    i64.or",
    "    f64.reinterpret_i64",
    "  )",
))


class OperatorsMixin:
    """Mixin providing operator and simple expression translation methods.

    Methods here translate slot references, binary/unary operators,
    control flow, string literals, assert/assume, quantifiers, and
    old/new state expressions into WAT instructions.  They rely on
    attributes and methods provided by the main WasmContext class
    through mixin composition.
    """

    #: The library function whose body this context compiles, by name, or
    #: None for a program's own (spec section 11.8.5): a runtime check in a
    #: library body names the function, never a line of the library's
    #: source (:meth:`_at_line`).  Set by code generation after it builds
    #: the context, for the function and for each closure lifted from it.
    library_fn: str | None = None

    # -----------------------------------------------------------------
    # Slot references
    # -----------------------------------------------------------------

    def _translate_slot_ref(
        self, ref: ast.SlotRef, env: WasmSlotEnv
    ) -> list[str] | None:
        """Translate @Type.n to local.get."""
        # #1208: the reference resolves by the CHECKER's rendering — the
        # single `vera.naming` renderer, against this context's alias
        # environment — and so does every binding key in `env`.  The two
        # sides of the lookup are one function of one environment, which is
        # what makes a hit the checker's own binding rather than whichever
        # member of its equivalence class happened to be spelled the way
        # this reference was.  Nested composite type arguments stay fully
        # qualified (#914 finding 2).
        type_name = naming.slot_ref_key(ref, self._alias_env)
        local_idx = env.resolve(type_name, ref.index)
        if local_idx is None:
            # Defensive invariant: a check-green slot reference must map to a
            # local.  The two source routes that used to reach here — reading
            # handler state as a slot in a handled body (#973) and a
            # where-helper body reading the OUTER function's parameter slot
            # (#969) — are both now rejected at check with E130, so no known
            # valid-source program trips this.  It stays as a soundness net for
            # any future checker/backend scope desync (never delete the guard).
            raise CodegenInvariantError(  # pragma: no cover
                "slot reference resolved to no local (dangling @T.n)", ref)
        # Pair types (String, Array<T>) push (ptr, len) — two locals.  The
        # reference's checked type decides it, never its slot name: `W<Int>`
        # under `type W<T> = String` names a pair its spelling does not
        # (#1525).
        if self._type_of(ref) is None:
            raise CodegenInvariantError(
                "a slot reference the check did not type", ref)
        if self._expr_width(ref) == "i32_pair":
            return [f"local.get {local_idx}", f"local.get {local_idx + 1}"]
        return [f"local.get {local_idx}"]

    # -----------------------------------------------------------------
    # Binary operators
    # -----------------------------------------------------------------

    def _translate_binary(
        self, expr: ast.BinaryExpr, env: WasmSlotEnv
    ) -> list[str] | None:
        """Translate binary operators to WAT."""
        # #1870: an operand with no WebAssembly value is ruled on first,
        # before any dispatch by the operands' type (the `@Nat` subtraction
        # guard, the `@Byte` lowering, the arithmetic and comparison
        # tables), so no dispatch below can take one.
        #
        # An operand of type `Never` needs no rule: its code ends where
        # control stops (`WasmContext._end_never`), so whatever follows it
        # validates and is never reached.  The checker admits one on the
        # right of `==` and `!=` (and on either side of `&&`, `||` and
        # `==>`, whose lowering reads no width); there it reads as the
        # left operand does, which picks a width for the operator's code,
        # never reached, and repairs nothing.
        lnothing = self._holds_nothing(expr.left)
        right_never = self._holds_nothing(expr.right) == "never"
        rnothing = lnothing if right_never else self._holds_nothing(expr.right)  # pragma: no mutate — equivalent: the value is read only where the left holds a `Unit`, and the checker gives a comparison two operands of one type (measured: of 2,507 binary lowerings, in both instruments at --matrix=full and every corpus program, 28 had operands that differ in what they hold, each a `Never` left of `&&`, `||` or `==>`)
        if (lnothing == "unit"  # pragma: no mutate — equivalent: a zero-size operand beside one that has a value is refused at check (E140, E142, E143, E144, E145)
                and rnothing == "unit"):
            # Two values of a type with no WebAssembly value (`Unit`, a
            # `Future` of one, a refinement of one) are equal, since the
            # type has one value (spec §9.8.1 lists `Unit` as `Eq`).  Both
            # operands are evaluated, in order, for their effects; they push
            # nothing, and the comparison is the constant.  The checker
            # refuses every other operator on them (E140, E143), so only
            # `==` and `!=` reach here.
            if expr.op not in (ast.BinOp.EQ, ast.BinOp.NEQ):
                raise CodegenInvariantError(
                    "an operator other than == and != over two values of a "
                    "type with no WebAssembly value reached code generation",
                    expr)
            left = self.translate_expr(expr.left, env)
            right = self.translate_expr(expr.right, env)
            if left is None or right is None:  # pragma: no mutate — equivalent: an operand gives None only through the [E615] channel, which no program reaches (the return below is not covered)
                return None  # pragma: no cover — the [E615] channel
            const = 1 if expr.op == ast.BinOp.EQ else 0
            return left + right + [f"i32.const {const}"]
        # @Nat subtraction underflow guard (#520) — mirrors the static
        # obligation emitted in vera/verifier.py.  When both operands are
        # @Nat, emit a runtime check that traps on underflow.  Programs that
        # ran `vera verify` first will have caught the violation statically;
        # this guard is the safety net for `vera compile` / `vera run` paths
        # that skipped verification.  (The rule reads no f64 or `@Byte`
        # operand as a `@Nat`, so neither lowering below is passed over.)
        if expr.op == ast.BinOp.SUB:
            # #1695: the obligation table lists the `nat_sub` row of a
            # `@Nat` subtraction; the guard is its runtime half.
            nat_sub = self._row(expr, "nat_sub")
            if self._checked(nat_sub):
                left = self.translate_expr(expr.left, env)
                right = self.translate_expr(expr.right, env)
                if left is None or right is None:
                    return None  # pragma: no cover — the [E615] channel
                return self._emit_nat_sub_guard(left, right, row=nat_sub)

        left = self.translate_expr(expr.left, env)
        right = self.translate_expr(expr.right, env)
        # #657 / #630 [E615]: keep as `return None` — do NOT "clean up" to
        # assert/raise.  translate_expr returns None *reachably* when an operand
        # is a string interpolation whose inference failed (e.g. `x == "\(bad)"`):
        # it records to _interp_inference_failures and the [E615] function-drop
        # propagates through this forward.  Load-bearing PROPAGATE, not dead.
        # See vera/skip.py, "Reachable None via the [E615] channel".
        if left is None or right is None:
            return None  # pragma: no cover

        op = expr.op
        ltype = self._expr_width(expr.left)

        # #766: a binary op over a `@Byte` operand must lower entirely at i32.
        # `@Byte` is represented as i32 (spec §11 — Byte uses i32 unsigned
        # comparison ops), but int literals emit `i64.const` and the default
        # arithmetic/comparison tables emit i64 ops, so a Byte slot compared or
        # combined with an int literal (which only occurs inside a refinement
        # predicate — ordinary code rejects `@Byte < 10` at the checker) yields
        # an i32-value/i64-op mismatch wasmtime rejects at instantiation.
        # Detected before the i64 arithmetic/comparison branches and re-lowered
        # at i32 (unsigned for comparison and division/mod, matching Byte's
        # 0..255 semantics).
        if (op in self._ARITH_OPS or op in self._CMP_OPS) and (
                self._is_byte_expr(expr.left)
                or self._is_byte_expr(expr.right)):
            byte_result = self._translate_byte_binop(expr, env)
            if byte_result is not None:
                return byte_result

        # Arithmetic
        if op in self._ARITH_OPS:
            if ltype == "f64":
                if op == ast.BinOp.MOD:
                    return self._translate_f64_mod(left, right)
                if op not in self._ARITH_OPS_F64:  # pragma: no cover
                    raise CodegenInvariantError(  # pragma: no cover
                        "unsupported f64 arithmetic operator", expr)
                return left + right + [self._ARITH_OPS_F64[op]]
            # A @Nat subtraction took its guarded path above (#520).
            # #798: @Int/@Nat add/sub/mul wrap at the i64 boundary; emit a
            # runtime overflow guard mirroring the verifier's `int_overflow`
            # obligation (vera/verifier.py:_check_overflow_obligation).  The
            # classifier consults the checker's resolved-type table so it
            # guards exactly the sites the verifier obligates.  @Nat
            # subtraction is `nat_sub` underflow (handled above), not
            # high-overflow, so it is excluded here, in lockstep with the
            # verifier's `expr.op == SUB and ovf == "Nat"` exclusion.
            # Programs that ran `vera verify` first caught any provable
            # overflow statically (loud E528); this guard is the safety net
            # for the `vera compile` / `vera run` paths.
            # `_overflow_arith_codegen_type` classifies on the operands'
            # COMMON type, so an @Int add narrowed into a @Nat slot is still
            # an @Int add, in lockstep with the verifier (#798).
            #
            # #1417: an UNCLASSIFIED operand pair fails CLOSED.  The
            # classifier answers `None` when the threaded type table has no
            # entry for an operand, and skipping the guard on that answer
            # meant the arithmetic wrapped in silence while the verifier's
            # `int_overflow` obligation went on claiming a runtime check —
            # a false guarantee reachable, in principle, by any path that
            # loses an entry.  An unknown width is treated as `Int`, which
            # is the safe reading of the pair: `Int` is the wider signed
            # interpretation, its guard fires on exactly the values that
            # would wrap, and a `@Nat` pair mistakenly guarded as `Int`
            # traps only on values that had already left the range its own
            # obligation covers.  The classifier itself keeps saying `None`
            # — "I do not know" is a real answer and collapsing it into a
            # type would put the guess where the verifier's mirror reads.
            # #1695: the obligation table lists the `int_overflow` row of
            # an `Int` or `Nat` add, sub or mul (a `@Nat` subtraction is
            # its `nat_sub` row, guarded above), and the guard is its
            # runtime half.
            if op in (ast.BinOp.ADD, ast.BinOp.SUB, ast.BinOp.MUL):
                row = self._row(expr, "int_overflow")
                if self._checked(row):
                    return self._emit_overflow_guard(left, right, op, row=row)
                return left + right + [self._ARITH_OPS[op]]
            if op in (ast.BinOp.DIV, ast.BinOp.MOD):
                # `i64.div_s` / `i64.rem_s` trap by themselves on a zero
                # divisor, so the instruction IS the check, and carries its
                # record entry's marker (#1479).  A signed division also
                # traps on `INT_MIN / -1`, so it carries that condition's
                # marker too, where the condition can occur
                # (`_note_quotient_overflow`).  Both truncate toward zero,
                # and Vera's `/` and `%` are Euclidean (spec §4.4, #1978):
                # `_emit_euclidean` adjusts the truncated result.
                instruction = self._ARITH_OPS[op]
                markers = self._record_check(
                    self._row(expr, "div_zero"),
                    emitter="wasm/operators.py:_translate_binary")
                if instruction.endswith(".div_s"):
                    markers += self._note_quotient_overflow(expr)
                return self._emit_euclidean(
                    left, right, op, instruction + markers)
            return left + right + [self._ARITH_OPS[op]]

        # Comparison — choose i32/i64/f64 based on operand types
        if op in self._CMP_OPS:
            # A `Never` right operand reads as the left (see the top of
            # this function): a width for code never reached.
            rtype = ltype if right_never else self._expr_width(expr.right)  # pragma: no mutate — equivalent: the checker gives a comparison two operands of one type, so a right operand that is not `Never` reads as the left does (measured: of 1,324 comparisons dispatched by width, in both instruments at --matrix=full and every corpus program, none had operands of two widths)
            if ltype == "f64" or rtype == "f64":  # pragma: no mutate — equivalent: the checker gives a comparison two operands of one type, so a right operand that is not `Never` reads as the left does (measured: of 1,324 comparisons dispatched by width, in both instruments at --matrix=full and every corpus program, none had operands of two widths)
                return left + right + [self._CMP_OPS_F64[op]]
            # String equality — byte-by-byte comparison
            if (ltype == "i32_pair" and rtype == "i32_pair"
                    and op in (ast.BinOp.EQ, ast.BinOp.NEQ)):
                result = self._translate_string_eq(left, right)
                if op == ast.BinOp.NEQ:
                    result.append("i32.eqz")
                return result
            # #927: String ORDERING (`<`/`>`/`<=`/`>=`).  A String is an
            # (i32 ptr, i32 len) pair, not a scalar — falling through to the
            # i64 comparison table below emitted `i64.lt_s` on the pointer
            # word (both a wrong-order result AND an i32/i64 type mismatch that
            # crashed WASM translation).  `String` IS orderable (spec §4.5,
            # lexicographic), so lower to a three-way `$cmp_String` helper
            # (byte-wise, proper-prefix-is-less — matching Z3's `StringSort`
            # ordering the verifier already uses, so verify ↔ run agree) and
            # test its {-1,0,1} result against zero with the scalar i32 op.
            # `compare(a, b)` on strings reaches here too: Pass 1.6 rewrites it
            # to `a < b ? Less : (a == b ? Equal : Greater)` (#874).
            if (ltype == "i32_pair" and rtype == "i32_pair"
                    and op in (ast.BinOp.LT, ast.BinOp.GT,
                               ast.BinOp.LE, ast.BinOp.GE)):
                self._request_string_cmp_helper()
                zero_cmp = self._CMP_OPS[op].replace("i64.", "i32.")
                return left + right + [
                    "call $cmp_String", "i32.const 0", zero_cmp,
                ]
            if ltype == "i32" and rtype == "i32":
                # Byte operands use unsigned i32 comparison
                lv = self._type_name_of(expr.left)
                rv = self._type_name_of(expr.right)
                if lv == "Byte" or rv == "Byte":
                    i32_op = self._CMP_OPS[op].replace("i64.", "i32.")
                    i32_op = i32_op.replace("_s", "_u")
                    return left + right + [i32_op]
                # ADT structural equality (§9.8 auto-derivation).  `lv` is
                # the left operand's checked type in full (`Box<String>`,
                # `Option<Int>`), so the generated helper resolves the field
                # types of *this* instantiation (#773): a constructed operand,
                # a call's result and an element are named by the type the
                # checker gave them, not by a head their syntax spelled
                # (#1525: `wrap(1) == wrap(1)` compared two addresses).
                # `_canonical_field_type` peels a transparent `Future<...>`.
                if lv is not None:
                    lv = self._canonical_field_type(lv)
                lv_base = lv.split("<", 1)[0] if lv is not None else None
                if (op in (ast.BinOp.EQ, ast.BinOp.NEQ)
                        and lv is not None
                        and lv_base not in ("Bool", "Byte")
                        and self._value_adt_key(lv) is not None
                        and not self._is_lost_type_arg_clone(lv, lv_base)
                        and self._eq_type_name_fully_concrete(lv)):
                    adt_eq = self._translate_adt_eq(left, right, lv, expr)
                    if adt_eq is not None:
                        if op == ast.BinOp.NEQ:
                            adt_eq.append("i32.eqz")
                        return adt_eq
                # Bool operands — use i32 comparison (signed)
                i32_op = self._CMP_OPS[op].replace("i64.", "i32.")
                return left + right + [i32_op]
            # #1870: the i64 table takes two i64 operands and nothing else.
            # It was the default for any width the cases above do not name,
            # which gave two `Unit` operands an `i64.eq` over an empty stack
            # and a module that does not load.  Any other pair is a lowering
            # this dispatch has no rule for, and fails here rather than in
            # the engine.
            if ltype != "i64" or rtype != "i64":  # pragma: no mutate — equivalent: the checker gives a comparison two operands of one type, so one side is `i64` only where both are (a `Never` right reads as the left)
                raise CodegenInvariantError(
                    f"a comparison of a {ltype or 'width-less'} operand with "
                    f"a {rtype or 'width-less'} one has no lowering", expr)
            return left + right + [self._CMP_OPS[op]]

        # Boolean: short-circuit (§4.6).  The right operand is evaluated only
        # where the left one does not decide the result, so a trap or an
        # effect in it happens only there: `a && b` is `if a then b else 0`,
        # `a || b` is `if a then 1 else b`, and `a ==> b` is `if a then b
        # else 1`.  The verifier takes the left operand as a premise of the
        # right one for the same reason (`SmtContext.right_operand_premise`).
        if op in (ast.BinOp.AND, ast.BinOp.OR, ast.BinOp.IMPLIES):
            evaluated = ["  " + i for i in right]
            decided = ["  i32.const 0" if op == ast.BinOp.AND
                       else "  i32.const 1"]
            if op == ast.BinOp.OR:
                return (left + ["if (result i32)"] + decided + ["else"]
                        + evaluated + ["end"])
            return (left + ["if (result i32)"] + evaluated + ["else"]
                    + decided + ["end"])

        raise CodegenInvariantError(  # pragma: no cover
            "binary operator dispatch fell through", expr)

    # -----------------------------------------------------------------
    # Byte binary operators (#766)
    # -----------------------------------------------------------------

    # Arithmetic over Byte (i32): division / remainder are UNSIGNED (0..255).
    _ARITH_OPS_I32_BYTE: ClassVar[dict[ast.BinOp, str]] = {
        ast.BinOp.ADD: "i32.add",
        ast.BinOp.SUB: "i32.sub",
        ast.BinOp.MUL: "i32.mul",
        ast.BinOp.DIV: "i32.div_u",
        ast.BinOp.MOD: "i32.rem_u",
    }

    def _is_byte_expr(self, expr: ast.Expr) -> bool:
        """Whether *expr* is a `@Byte` value at runtime (an i32 in 0..255).

        True for a Byte-typed slot ref (directly or through an alias, e.g.
        `type SmallByte = { @Byte | ... }`), for arithmetic over Byte
        operands (`@Byte.0 + 1`), whose i32 result stays a Byte, and for a
        call to a user fn whose DECLARED return type resolves to `@Byte`
        (`ident(@Byte.0)` in a refinement predicate; #766 review follow-up).
        An int *literal* alone is NOT a Byte — it is width-coerced to the
        companion Byte operand by :py:meth:`_translate_byte_operand` — so
        `10 < 20` without a Byte operand is unaffected (#766)."""
        if isinstance(expr, ast.SlotRef):
            return self._resolve_base_type_name(expr.type_name) == "Byte"
        if isinstance(expr, ast.ResultRef):
            return expr.type_name == "Byte"
        if isinstance(expr, ast.BinaryExpr) and expr.op in self._ARITH_OPS:
            return (self._is_byte_expr(expr.left)
                    or self._is_byte_expr(expr.right))
        if isinstance(expr, ast.UnaryExpr) and expr.op == ast.UnaryOp.NEG:
            return self._is_byte_expr(expr.operand)
        if isinstance(expr, ast.FnCall):
            # Byte-ness of a call operand comes from the callee's DECLARED
            # Vera return type, NOT its WASM return width: `Byte` and `Bool`
            # are both i32, and the former `_infer_vera_type` fallback mapped
            # an i32 return to "Bool" unconditionally — collapsing the two and
            # leaving a `@Byte`-returning call's result compared at i64 (the
            # same #766 width mismatch in a different operand shape).  The
            # `_fn_ret_type_exprs` registry holds the un-canonical declared
            # TypeExpr per user fn; `_canonical_named_type` resolves alias
            # chains and refinement wrappers (`-> @MyByte` where `type MyByte
            # = Byte`).  No builtin returns a bare `@Byte` (`byte_to_int` →
            # Int, `int_to_byte` → Option<Byte>), so a registry miss is
            # correctly non-Byte.
            ret_te = self._fn_ret_type_exprs.get(expr.name)
            if ret_te is not None:
                canonical = self._canonical_named_type(ret_te)
                return canonical is not None and canonical.name == "Byte"
            return False
        return self._resolve_base_type_name(
            self._type_name_of(expr) or "") == "Byte"

    def _translate_byte_operand(
        self, expr: ast.Expr, env: WasmSlotEnv,
    ) -> list[str] | None:
        """Translate *expr* as an i32 operand of a Byte binary op (#766).

        An int literal emits `i32.const` (not the default `i64.const`) so it
        matches the i32 Byte value it is compared with / combined into; a nested
        Byte arithmetic sub-expression recurses through
        :py:meth:`_translate_byte_binop`; everything else (a Byte slot ref) is
        translated normally, already yielding an i32."""
        if isinstance(expr, ast.IntLit):
            return [f"i32.const {expr.value}"]
        if isinstance(expr, ast.BinaryExpr) and expr.op in self._ARITH_OPS:
            return self._translate_byte_binop(expr, env)
        return self.translate_expr(expr, env)

    def _translate_byte_binop(
        self, expr: ast.BinaryExpr, env: WasmSlotEnv,
    ) -> list[str] | None:
        """Lower a Byte arithmetic / comparison binary op entirely at i32 (#766).

        Both operands are lowered to i32 via :py:meth:`_translate_byte_operand`
        (int literals coerced to `i32.const`), and the op is emitted as its i32
        form — unsigned for comparison and for division / remainder, matching
        Byte's unsigned 0..255 semantics (spec §11).  Returns None only if an
        operand fails to translate (propagating the reachable [E615] None)."""
        left = self._translate_byte_operand(expr.left, env)
        right = self._translate_byte_operand(expr.right, env)
        if left is None or right is None:
            return None  # pragma: no cover
        op = expr.op
        if op in self._ARITH_OPS:
            return left + right + [self._ARITH_OPS_I32_BYTE[op]]
        # Comparison: i64 signed table → i32 unsigned.
        i32_op = self._CMP_OPS[op].replace("i64.", "i32.").replace("_s", "_u")
        return left + right + [i32_op]

    # -----------------------------------------------------------------
    # ADT structural equality (#773)
    # -----------------------------------------------------------------
    #
    # Structural `Eq` auto-derivation (§9.8).  A comparison site emits a `call`
    # to a generated per-instantiation `$eq_<type>` helper; the helpers compare
    # two heap pointers structurally, dispatching each field by its *Vera* type
    # — scalar `.eq`, String content comparison, or recursion into a nested
    # ADT's own `$eq_` helper.  Generating real functions (rather than inline
    # expansion) is what lets a recursive ADT (e.g. `List<T>`) derive equality:
    # the nested-field call is a plain `call`, not an unbounded expansion.
    #
    # A field type with no `Eq` semantics (Array / Map / host handle / a
    # closure) is not derivable.  BOTH comparison paths consult the same E613
    # gate (`_adt_satisfies_eq`, in `vera/codegen/monomorphize.py`): the
    # GENERIC constraint path checks it before codegen, and the DIRECT `==`
    # path checks it here in `_translate_adt_eq` (via the injected
    # `_adt_eq_derivable` oracle) and raises `AdtEqNotDerivableError` —
    # converted to a clean E613 by the function/closure compile drivers — so a
    # non-derivable ADT never silently mis-compares by pointer and never trips
    # the helper generator's E699 field-dispatch invariant (PR #870 review;
    # closes the #872 hole).


    # Non-ADT type-name bases that are nonetheless CONCRETE (primitives +
    # built-in containers).  A single-segment type-argument base that is none
    # of these AND is not a registered ADT is an unresolved type VARIABLE
    # (`T`), the #912 round-2 signal.
    _CONCRETE_NON_ADT_BASES = frozenset(
        {
            "Int", "Nat", "Bool", "Float64", "String", "Byte", "Unit", "Never",
            "Array", "Map", "Set", "Tuple", "Decimal", "Json",
        }
    )

    def _type_arg_is_free_var(self, arg: str) -> bool:
        """Whether a type-argument name is an unresolved type VARIABLE (#912).

        `arg` is a rendered type-name string (`"Int"`, `"Box<Int>"`, `"T"`).
        Its base is a free type variable when it is neither a known concrete
        base (primitive or built-in container, `_CONCRETE_NON_ADT_BASES`) nor a
        registered ADT (`_adt_type_names`) — i.e. a bare `T` left un-substituted
        in a generic function's `@Box<T>` operand that the monomorphizer did not
        specialize to a concrete clone.

        #1070/#1076: an ALIAS or transparent-`Future` spelling (`U` via
        `type U = Unit;`, `MyInt` via `type MyInt = Int;`, `Future<Int>`,
        `FU`, chains) is NOT a free variable — it names a concrete type.
        Classify on the GROUND spelling: without this, `Box<U>` / `Box<MyInt>`
        were classified as dead base-generic clones and their `==` fell back
        to the scalar POINTER compare — structurally equal values compared
        unequal, silently, on a check-green program.  A genuinely unregistered
        name (`T`) grounds to itself and still classifies free.
        """
        arg = self._canonical_field_type(arg.strip())
        base = arg.split("<", 1)[0]
        return (
            base not in self._CONCRETE_NON_ADT_BASES
            and self._value_adt_key(arg) is None
        )

    def _has_free_type_var_arg(self, lv: str) -> bool:
        """Whether `lv` carries a type argument that is an unresolved type var.

        Parses the top-level type arguments out of a rendered name
        (`"Box<T>"` → `["T"]`, `"Map<K, V>"` → `["K", "V"]`, respecting nesting)
        and returns True if any is a free type variable (`_type_arg_is_free_var`).
        Such a name (`Box<T>`) cannot dispatch to a concrete `$eq_<type>` helper,
        so the composite `==` falls back to the scalar lowering rather than
        crashing the derivability gate.
        """
        # A refinement's predicate is one atom (#1674).
        masked = naming.mask_refinements(lv)
        lt = masked.find("<")
        if lt == -1:
            return False
        inner = lv[lt + 1 : masked.rfind(">")]
        args: list[str] = []
        depth = 0
        start = 0
        for i, ch in enumerate(masked[lt + 1 : masked.rfind(">")]):
            if ch == "<":
                depth += 1
            elif ch == ">":
                depth -= 1
            elif ch == "," and depth == 0:
                args.append(inner[start:i])
                start = i + 1
        args.append(inner[start:])
        return any(self._type_arg_is_free_var(a) for a in args if a.strip())

    def _is_lost_type_arg_clone(self, lv: str, lv_base: str | None) -> bool:
        """Whether `lv` is a generic-ADT name that lost its type argument (#912).

        Two lost-argument shapes route the composite `==` to the scalar
        (pointer) lowering it used before #912 — rather than raising a spurious
        E613 (or crashing the derivability gate) on an otherwise-valid program:

        1. **Bare** generic-ADT name (round 1): the base ADT declares type
           parameters yet `lv` carries no `<…>` argument — the #772
           monomorphization residue where `@T.result` became `@Box.result` for
           a `Box<T>` clone, dropping `<Int>`.

        2. **Free-type-variable** argument (round 2, #912): `lv` carries a `<…>`
           whose argument is an unresolved type variable (`Box<T>`) — the BASE
           generic clone of a function generic over the parameterized ADT
           itself, whose `@Box<T>` operands the monomorphizer left as a free
           `T`.  Routing this to the scalar lowering is SOUND — and the scalar
           compare NEVER runs — because the base generic clone is DEAD CODE:
           `$id2` (the `Box<T>` clone) is emitted but is never a call target and
           never exported (higher-order escape of a bare generic fn is a parse
           error, E005, so it cannot be routed into a `call_indirect`/table).
           Every *reachable* call dispatches to a monomorphized clone
           (`$id2$Int`) whose `@Box<Int>.result == @Box<Int>.0` is lowered
           STRUCTURALLY (`call $eq_Box_LInt_R`) — `Box<Int>` is concrete, so it
           is NOT matched here — correctly discharging the composite `==` at its
           Tier-1 proof.  (The `ensures` obligation IS proved at Tier 1, the
           verifier substituting `T:=Int`; that is exactly why the reachable
           path must be — and is — structural.)  This is verified by
           `rebox`-style tests where the result is a FRESHLY-constructed,
           structurally-equal, DIFFERENT-pointer box: Tier-1-verified AND runs
           correctly (via the structural mono clone), where a reachable scalar
           pointer compare would have trapped.  The scalar fallback here merely
           lets the dead base clone COMPILE (as harmless dead `i32.eq`) instead
           of E613-erroring and being dropped, which failed the whole compile.

        A genuinely non-derivable operand — a `Map`/`Array`-field ADT (a
        concrete non-Eq field, and the ADT itself has NO type parameters),
        `Tuple` (variadic placeholder), an `Md*` builtin, or a generic ADT with
        a present CONCRETE non-Eq argument (`Box<Array<Int>>`, whose argument is
        a known concrete type, NOT a free variable) — is NOT a lost-arg clone,
        so it still routes to `_translate_adt_eq` and raises the correct E613,
        keeping the checker↔codegen lockstep the #732 differential pins.  Relies
        on imported generic ADTs' type-parameter metadata being propagated
        (`modules.py`, #912) so `_adt_tp_param_names` answers for cross-module
        `Box<T>` too, not just local ADTs.
        """
        if "<" in naming.mask_refinements(lv):
            return self._has_free_type_var_arg(lv)
        return bool(self._adt_tp_param_names.get(lv_base or ""))

    @staticmethod
    def _split_type_name(name: str) -> tuple[str, list[str]]:
        """Split a rendered type name into ``(base, top-level args)`` (#994 F2).

        ``"Option<Option<Int>>"`` → ``("Option", ["Option<Int>"])`` (respecting
        nesting depth so a comma inside a nested ``<…>`` does not split).  A bare
        name yields ``(name, [])``.
        """
        # A refinement's predicate is one atom (#1674).
        masked = naming.mask_refinements(name)
        lt = masked.find("<")
        if lt == -1:
            return name.strip(), []
        base = name[:lt].strip()
        inner = name[lt + 1 : masked.rfind(">")]
        args: list[str] = []
        depth = 0
        start = 0
        for i, ch in enumerate(masked[lt + 1 : masked.rfind(">")]):
            if ch == "<":
                depth += 1
            elif ch == ">":
                depth -= 1
            elif ch == "," and depth == 0:
                args.append(inner[start:i].strip())
                start = i + 1
        tail = inner[start:].strip()
        if tail:
            args.append(tail)
        return base, args

    def _eq_type_name_fully_concrete(self, name: str) -> bool:
        """Whether a rendered ADT type name is fully instantiated (#994 F2).

        Fully concrete = no free type variable and no under-parameterized ADT
        at ANY nesting level: every registered-ADT segment carries EXACTLY its
        declared type-parameter count and every argument is itself fully
        concrete.  This rejects the two shapes the structural-Eq derivation
        cannot lower on a check-green ``forall<T>`` program:

        * a payload-less nested constructor operand — ``Some(None)`` recovers as
          the erased ``Option<Option>`` (inner ``Option`` missing its argument,
          since a bare ``None`` carries none to recover ``<Int>`` from); and
        * a dead base generic clone's slot operand — ``Option<Option<T>>``, whose
          nested free ``T`` the top-level-only ``_has_free_type_var_arg`` misses.

        A GENUINELY concrete-but-non-Eq name (``Box<Array<Int>>`` — ``Array`` is
        not Eq, but the argument is a known concrete type; or ``Tuple<Int, Int>``
        — variadic, never Eq) is fully concrete, so it still routes to
        ``_translate_adt_eq`` and raises the CORRECT E613, keeping the
        checker↔codegen lockstep the #732 differential pins.
        """
        base, args = self._split_type_name(name)
        if base in self._CONCRETE_NON_ADT_BASES:
            # Primitive / built-in container (``Int``, ``Array<T>``, ``Tuple<…>``):
            # concrete iff every argument is (``Array<Int>`` yes, ``Array<T>`` no,
            # bare ``Int`` yes).  Checked BEFORE the ADT branch because a variadic
            # container (``Tuple``) is registered as a 0-type-parameter ADT yet
            # renders WITH arguments, which the exact tp-count check below would
            # wrongly flag as under-parameterized — silently dropping the loud
            # E613 that a non-Eq ``Tuple`` comparison must raise.
            return all(self._eq_type_name_fully_concrete(a) for a in args)
        if self._value_adt_key(base) is not None:
            if len(args) != self._adt_tp_counts.get(base, 0):
                return False  # under-parameterized: an argument was erased
            return all(self._eq_type_name_fully_concrete(a) for a in args)
        # #1070/#1076: an ALIAS or transparent-`Future` spelling (`U`,
        # `MyInt`, `FU`, `Future<Int>`, chains) is NOT a free type variable —
        # ground it and re-judge (`U` → `Unit`, `MyInt` → `Int`, `Future<Int>`
        # → `Int`).  Without this, `Box<U>` / `Box<MyInt>` failed the
        # concreteness gate and the `==` dispatch fell back to the scalar i32
        # POINTER compare: two structurally equal values compared unequal,
        # silently, on a check-green program (the checker resolves the alias
        # and accepts the Eq).  A genuine `T` grounds to itself: no recursion.
        canonical = self._canonical_field_type(name)
        if canonical != name:
            return self._eq_type_name_fully_concrete(canonical)
        # A single-segment name that is neither a registered ADT nor a known
        # concrete base is an unresolved type VARIABLE (``T``).
        return False


    def _translate_adt_eq(
        self,
        left: list[str],
        right: list[str],
        adt_name: str,
        node: ast.Expr | None = None,
    ) -> list[str] | None:
        """Emit a structural-equality comparison of two ADT values.

        ``adt_name`` is the comparison site's Vera type name — bare
        (``"Outer"``) for a concrete ADT or parameterized (``"Box<String>"``)
        for a generic instantiation.  Checks structural derivability (the same
        E613 gate the generic constraint path uses; see the section comment),
        then requests the matching ``$eq_<type>`` helper (generating it, and
        any nested-ADT helpers, on demand) and returns
        ``left ++ right ++ [call $eq_<type>]``.

        ``node`` is the comparison's AST node, for the E613 diagnostic span
        when the operand type is not derivable.
        """
        if (self._adt_eq_derivable is not None
                and not self._adt_eq_derivable(adt_name)):
            raise AdtEqNotDerivableError(adt_name, node)
        fn_name = self._request_adt_eq_helper(adt_name)
        if fn_name is None:
            return None
        return left + right + [f"call {fn_name}"]

    def _adt_eq_fn_name(self, type_name: str) -> str:
        """Mangle a Vera type name into its ``$eq_<type>`` helper name.

        Injective over the type-name grammar: ``<`` / ``>`` / ``,`` / space are
        distinct escapes so ``Box<Int>`` and a bare ADT literally named
        ``Box_Int`` cannot collide.  Delegates to the shared
        :func:`vera.monomorphize.mangle_type_name` escape (#775) — the same
        convention mono-clone symbols use, so the two naming families stay
        in lockstep.
        """
        from vera.monomorphize import mangle_type_name

        return f"$eq_{mangle_type_name(type_name)}"

    def _request_adt_eq_helper(self, type_name: str) -> str | None:
        """Ensure a ``$eq_<type>`` helper exists; return its function name.

        Deduped by name and guarded against recursion via ``_adt_eq_pending``
        so a self-referential ADT emits exactly one helper.
        """
        from vera.monomorphize import Monomorphizer

        parsed = Monomorphizer._parse_type_name(type_name)
        base = parsed.name
        if self._value_adt_key(type_name) is None:
            return None
        fn_name = self._adt_eq_fn_name(type_name)
        if fn_name in self._adt_eq_helpers or fn_name in self._adt_eq_pending:
            return fn_name
        self._adt_eq_pending.add(fn_name)
        body = self._generate_adt_eq_fn(fn_name, base, parsed)
        if body is None:
            self._adt_eq_pending.discard(fn_name)
            return None
        self._adt_eq_helpers[fn_name] = body
        return fn_name

    def _generate_adt_eq_fn(
        self, fn_name: str, base: str, parsed: ast.NamedType,
    ) -> str | None:
        """Generate the full WAT text of a ``$eq_<type>`` helper function.

        Signature ``(param $l i32) (param $r i32) (result i32)`` → 1 if the two
        pointers are structurally equal, else 0.  Field dispatch is by Vera
        type (see the section comment above).  Nested-ADT fields recurse by
        requesting (and thereby generating) that ADT's own helper first.

        Bounded against POLYMORPHIC recursion (#933): a non-uniform ADT
        (`Box<T>` field `Box<Box<T>>`) mints a strictly deeper type at each
        nested-helper request, so the `_adt_eq_pending` guard never routes back
        to a self-call and this generation recurs unboundedly.  The
        derivability gate (`_adt_satisfies_eq`) normally rejects such a type as
        a clean E613 *before* generation begins; this cap is the belt-and-
        suspenders backstop on the SAME shared depth so a program that reaches
        the generator still degrades to a skip rather than a traceback.
        """
        if self._derived_helper_depth >= self._derived_helper_depth_cap:
            return None
        self._derived_helper_depth += 1
        try:
            return self._generate_adt_eq_fn_body(fn_name, base, parsed)
        finally:
            self._derived_helper_depth -= 1

    def _generate_adt_eq_fn_body(
        self, fn_name: str, base: str, parsed: ast.NamedType,
    ) -> str | None:
        """Body of :meth:`_generate_adt_eq_fn` (depth-bound wrapper above)."""
        from vera.monomorphize import Monomorphizer

        # Concrete type args for this instantiation, mapped onto the ADT's
        # type parameters, so a field typed by a type parameter resolves to the
        # concrete type argument (`Box<String>` → field "T" ↦ "String").
        type_args = [
            Monomorphizer._format_type_name(a)
            for a in (parsed.type_args or ())
            if isinstance(a, ast.NamedType)
        ]
        # Param-NAME → concrete-arg mapping, for params nested inside a
        # parameterized field type (the recursive tail `Cons(T, List<T>)`
        # under `List<Int>` needs `List<T>` → `List<Int>`).
        tp_names = self._adt_tp_param_names.get(base, ())
        tp_mapping = dict(zip(tp_names, type_args))

        # #1414: enumerate the constructors of the ADT being compared out
        # of ITS OWN table.  Both maps here are keyed by bare constructor
        # name across every ADT, so a user declaration sharing one of this
        # type's constructor names displaces the layout AND the ownership
        # entry.  LATENT under current coverage, and measured to be:
        # forcing this branch back to the flat map leaves the whole
        # tag-index battery green, because the writer fix in
        # `data.py` already gives the value the right tag and this
        # enumeration is only reached for types the collision does not
        # reorder.  Converted anyway, on the same rule as the other
        # owner-qualified reads — a site holding the owner must not ask a
        # table that cannot represent one (PR #1419 review).
        own = self._adt_ctor_layouts.get(base)
        # Same measured-dead fallback as `_composite_ctor_plans`, removed on
        # the same evidence.
        adt_ctors = sorted((own or {}).items(), key=lambda x: x[1].tag)
        if not adt_ctors:
            raise CodegenInvariantError(  # pragma: no cover
                "ADT equality on a type with no constructors")

        # A "field plan" per constructor: the concrete (offset, field_type)
        # per field, with type parameters substituted.  Offsets are recomputed
        # from the concrete field WASM types — the bare layout stores each
        # generic field as an i32 pointer, but a String instantiation lays the
        # field out as an i32_pair, exactly as the construction site does.
        body: list[str] = []
        # tag mismatch → 0
        body.append("    local.get 0")
        body.append("    i32.load")
        body.append("    local.set $tag")
        body.append("    local.get $tag")
        body.append("    local.get 1")
        body.append("    i32.load")
        body.append("    i32.eq")
        body.append("    if (result i32)")

        ctors_with_fields = [
            (name, lay) for name, lay in adt_ctors if lay.field_offsets
        ]
        if not ctors_with_fields:
            body.append("      i32.const 1")
        else:
            for depth, (cname, layout) in enumerate(ctors_with_fields):
                pad = "  " * (depth + 3)
                body.append(f"{pad}local.get $tag")
                body.append(f"{pad}i32.const {layout.tag}")
                body.append(f"{pad}i32.eq")
                body.append(f"{pad}if (result i32)")
                fpad = pad + "  "
                # Resolve concrete field types (substitute type params).  A
                # field that is a type PARAMETER (per `_ctor_adt_tp_indices`)
                # resolves positionally to the matching concrete type argument;
                # any other field deep-substitutes param NAMES nested inside a
                # parameterized declared type (`List<T>` → `List<Int>`).
                # ctor-owner-exempt: owner-qualified above; parsed-name path
                tp_idx = self._ctor_adt_tp_indices.get(cname)
                raw_types = (
                    layout.field_types
                    if layout.field_types
                    else ("<opaque>",) * len(layout.field_offsets)
                )
                field_type_names = [
                    self._resolve_field_type_for_eq(
                        raw, i, tp_idx, type_args, tp_mapping,
                    )
                    for i, raw in enumerate(raw_types)
                ]
                # Concrete offsets from concrete WASM types.
                concrete = self._concrete_field_layout(field_type_names)
                # #1043: a zero-size Unit field ("unit" wt) is equal by
                # definition — emit NO comparison for it (and don't advance the
                # `i32.and` chain, which would underflow the stack).  If a
                # constructor's fields are ALL zero-size, its two values are
                # equal once the tags match: the then-branch of this
                # `if (result i32)` must still leave an i32, so emit a constant
                # `1` (mirrors the no-field-constructors `i32.const 1` above).
                comparable = [
                    (offset, ftype)
                    for (offset, wt), ftype in zip(concrete, field_type_names)
                    if wt != "unit"
                ]
                if not comparable:
                    body.append(f"{fpad}i32.const 1")
                else:
                    first = True
                    for offset, ftype in comparable:
                        cmp_instrs = self._emit_field_eq(offset, ftype)
                        if cmp_instrs is None:
                            raise CodegenInvariantError(  # pragma: no cover
                                f"ADT field type {ftype!r} of {cname!r} has no Eq "
                                f"comparison; the E613 gate should have rejected it")
                        body.extend(fpad + ln for ln in cmp_instrs)
                        if not first:
                            body.append(f"{fpad}i32.and")
                        first = False
                body.append(f"{pad}else")
            inner_pad = "  " * (len(ctors_with_fields) + 3)
            body.append(f"{inner_pad}i32.const 1")
            for depth in range(len(ctors_with_fields) - 1, -1, -1):
                pad = "  " * (depth + 3)
                body.append(f"{pad}end")

        body.append("    else")
        body.append("      i32.const 0")
        body.append("    end")

        header = (
            f"  (func {fn_name} (param $l i32) (param $r i32) (result i32)\n"
            f"    (local $tag i32)\n"
        )
        return header + "\n".join(body) + "\n  )"

    def _resolve_field_type_for_eq(
        self,
        raw: str,
        field_index: int,
        tp_idx: tuple[int | None, ...] | None,
        type_args: list[str],
        tp_mapping: dict[str, str],
    ) -> str:
        """Resolve a declared field type against the instantiation's type args.

        ``raw`` is the DECLARED field type (``"T"``, ``"String"``,
        ``"Inner"``, ``"List<T>"``).  If field ``field_index`` is a bare type
        PARAMETER — per the per-constructor ``_ctor_adt_tp_indices`` table —
        its position maps into ``type_args`` (``Box<String>`` field-0 ↦
        ``"String"``).  Otherwise param NAMES nested inside a parameterized
        declared type are deep-substituted (``List<T>`` ↦ ``List<Int>`` under
        a ``List<Int>`` comparison); a fully concrete type passes through
        unchanged.

        #1070/#1076: the resolution is GROUNDED — alias chains resolved,
        transparent ``Future<...>`` peeled (``"U"`` → ``"Unit"``, ``"MyStr"``
        → ``"String"``, ``"FI"`` → ``"Int"``).  Registration already grounds
        a DECLARED field type (#773/#1043), but a type argument keeps its
        use-site spelling, and the show/hash/`$eq` field dispatches key on
        this NAME: ungrounded they treated the alias as an unknown type and
        loud-skipped (show/hash) or mis-sized and mis-compared it (`$eq`).
        """
        if tp_idx is not None and field_index < len(tp_idx):
            pos = tp_idx[field_index]
            if pos is not None and pos < len(type_args):
                return self._canonical_field_type(type_args[pos])
        from vera.monomorphize import substitute_type_param_names

        return self._canonical_field_type(
            substitute_type_param_names(raw, tp_mapping)
        )

    def _canonical_field_type(self, name: str) -> str:
        """Ground spelling of a field / type-argument name (#1070, #1076).

        Resolves alias chains to their target's compound spelling (the shared
        `_canonicalize_alias_slot_name` walk) and peels transparent
        ``Future<...>`` wrappers to their payload (representation-identical,
        #841), repeating until stable: ``U`` → ``"Unit"``, ``FU`` /
        ``Future<Unit>`` → ``"Unit"``, ``MyInt`` → ``"Int"``, ``FI`` /
        ``Future<Int>`` → ``"Int"``.  A non-alias, non-Future name — a
        concrete type or a genuine free type variable ``T`` — returns
        unchanged; alias arguments NESTED inside a compound (``Box<U>``) are
        not touched here (each consumer canonicalises per nesting level).

        The resolved-field-type consumers (`_eq_field_wasm_type`,
        `_show_value`, `_hash_value`, `_emit_field_eq`) dispatch on the Vera
        type NAME, and the `==` dispatch gates classify it — the ground
        spelling is the one they all understand.  Mirrors
        ``RegistrationMixin._field_vera_type_name``, which grounds DECLARED
        field types the same way at registration (#773/#1043); a type
        ARGUMENT arrives spelled as at the use site and is grounded here.
        """
        seen: frozenset[str] = frozenset()
        while True:
            name, seen = self._canonicalize_alias_slot_name(name, seen)
            if name.startswith("Future<") and name.endswith(">"):
                name = name[7:-1]
                continue
            return name

    def _concrete_field_layout(
        self, field_type_names: list[str],
    ) -> list[tuple[int, str]]:
        """Recompute (offset, wasm_type) per field from concrete Vera types.

        Mirrors the construction site (``_translate_constructor_call``): tag at
        offset 0 (4 bytes), then each field aligned to its natural alignment.
        """
        # Through `helpers.field_layout`, the ONE rule construction lays an
        # object out by, rather than a copy of its widths: `"unit"` (a
        # zero-size Unit field) is size 0 / align 1 there, so it neither
        # aligns nor advances the offset, which is the convention
        # `_translate_constructor_call` uses (#1043).
        offset = 4
        out: list[tuple[int, str]] = []
        for ftype in field_type_names:
            wt = self._eq_field_wasm_type(ftype)
            field_off, offset = field_layout(offset, wt)
            out.append((field_off, wt))
        return out

    def _eq_field_wasm_type(self, ftype: str) -> str:
        """WASM rep of a concrete field type for structural-eq layout."""
        # #1070/#1076: ground the spelling first — a type ARGUMENT arrives as
        # spelled at the use site (`Box<U>`, `Box<MyInt>`, `Box<Future<Int>>`,
        # alias chains), and the raw-name dispatch mis-sized every such
        # spelling (an alias fell to the 4-byte ADT-pointer default; a
        # transparent Future missed its payload's width): the wildcard width
        # recomputation (#1060) then shifted every later field's read on a
        # check-green program.  Grounding makes each spelling behave exactly
        # like its target written literally.
        ftype = self._canonical_field_type(ftype)
        # #1043: a zero-size field is the `"unit"` sentinel, which makes
        # `_concrete_field_layout` advance the offset by nothing (matching
        # construction) and lets the `$eq` emitter skip the (equal-by-
        # definition) comparison.  Post-grounding, every erases-to-Unit
        # spelling IS the literal name.
        if ftype == "Unit":
            return "unit"
        base = ftype.split("<", 1)[0]
        if base in ("Int", "Nat"):
            return "i64"
        if base == "Float64":
            return "f64"
        if base in ("Bool", "Byte"):
            return "i32"
        # #1331/#1539: a data type's value is a pointer, a `data Array`'s
        # among them, which the container arm below would measure as a pair.
        if self._value_adt_key(ftype) is not None:
            return "i32"
        if base in ("String", "Array"):
            return "i32_pair"
        # ADT pointer (or opaque) → i32
        return "i32"

    def _emit_field_eq(
        self, offset: int, ftype: str,
    ) -> list[str] | None:
        """Emit the per-field comparison for a helper, leaving i32 on the stack.

        ``$l`` / ``$r`` (locals 0 / 1) are the two struct pointers.  Returns
        None if the field type has no Eq comparison (should be unreachable —
        the E613 gate rejects such ADTs).
        """
        base = ftype.split("<", 1)[0]
        # Scalar Eq primitive.
        if base in ("Int", "Nat"):
            return [
                "local.get 0", f"i64.load offset={offset}",
                "local.get 1", f"i64.load offset={offset}",
                "i64.eq",
            ]
        if base == "Float64":
            return [
                "local.get 0", f"f64.load offset={offset}",
                "local.get 1", f"f64.load offset={offset}",
                "f64.eq",
            ]
        if base in ("Bool", "Byte", "Unit"):
            return [
                "local.get 0", f"i32.load offset={offset}",
                "local.get 1", f"i32.load offset={offset}",
                "i32.eq",
            ]
        # String: content comparison via the $eq_String helper.
        if base == "String":
            self._request_string_eq_helper()
            return [
                "local.get 0", f"i32.load offset={offset}",
                "local.get 0", f"i32.load offset={offset + 4}",
                "local.get 1", f"i32.load offset={offset}",
                "local.get 1", f"i32.load offset={offset + 4}",
                "call $eq_String",
            ]
        # Nested ADT: recurse into its own helper.
        if self._value_adt_key(ftype) is not None:
            nested_fn = self._request_adt_eq_helper(ftype)
            if nested_fn is None:
                return None
            return [
                "local.get 0", f"i32.load offset={offset}",
                "local.get 1", f"i32.load offset={offset}",
                f"call {nested_fn}",
            ]
        return None

    def _request_string_eq_helper(self) -> None:
        """Ensure the standalone ``$eq_String`` content-comparison helper."""
        fn_name = "$eq_String"
        if fn_name in self._adt_eq_helpers:
            return
        self._adt_eq_helpers[fn_name] = self._emit_string_eq_fn()

    def _request_string_cmp_helper(self) -> None:
        """Ensure the standalone ``$cmp_String`` three-way ordering helper (#927)."""
        fn_name = "$cmp_String"
        if fn_name in self._adt_eq_helpers:
            return
        self._adt_eq_helpers[fn_name] = self._emit_string_cmp_fn()

    @staticmethod
    def _emit_string_cmp_fn() -> str:
        """Standalone String three-way lexicographic-ordering helper (#927).

        ``(param $p1 i32)(param $l1 i32)(param $p2 i32)(param $l2 i32)`` →
        i32 in {-1, 0, 1}: ``-1`` if s1 < s2, ``0`` if equal, ``1`` if s1 > s2.

        Byte-wise comparison over ``min(l1, l2)`` bytes (UTF-8 preserves
        code-point order under unsigned byte comparison); on the first
        differing byte the smaller byte's string is less.  If one string is a
        proper prefix of the other, the shorter is less.  This matches Z3's
        ``StringSort`` ordering (proper-prefix-is-less, byte order), which the
        verifier already uses for String ``<`` — so ``vera verify`` and
        ``vera run`` agree on String ordering.
        """
        return (
            "  (func $cmp_String "
            "(param $p1 i32) (param $l1 i32) (param $p2 i32) (param $l2 i32) "
            "(result i32)\n"
            "    (local $idx i32)\n"
            "    (local $min i32)\n"
            "    (local $b1 i32)\n"
            "    (local $b2 i32)\n"
            # min = l1 < l2 ? l1 : l2
            "    local.get $l1\n"
            "    local.get $l2\n"
            "    i32.lt_u\n"
            "    if (result i32)\n"
            "      local.get $l1\n"
            "    else\n"
            "      local.get $l2\n"
            "    end\n"
            "    local.set $min\n"
            "    i32.const 0\n"
            "    local.set $idx\n"
            "    block $done (result i32)\n"
            "      loop $lp\n"
            # if idx >= min, exit the byte loop → compare lengths
            "        local.get $idx\n"
            "        local.get $min\n"
            "        i32.ge_u\n"
            "        if\n"
            # lengths: l1 < l2 → -1 ; l1 > l2 → 1 ; equal → 0
            "          local.get $l1\n"
            "          local.get $l2\n"
            "          i32.lt_u\n"
            "          if\n"
            "            i32.const -1\n"
            "            br $done\n"
            "          end\n"
            "          local.get $l1\n"
            "          local.get $l2\n"
            "          i32.gt_u\n"
            "          if\n"
            "            i32.const 1\n"
            "            br $done\n"
            "          end\n"
            "          i32.const 0\n"
            "          br $done\n"
            "        end\n"
            # b1 = p1[idx], b2 = p2[idx]
            "        local.get $p1\n"
            "        local.get $idx\n"
            "        i32.add\n"
            "        i32.load8_u\n"
            "        local.set $b1\n"
            "        local.get $p2\n"
            "        local.get $idx\n"
            "        i32.add\n"
            "        i32.load8_u\n"
            "        local.set $b2\n"
            # if b1 < b2 → -1
            "        local.get $b1\n"
            "        local.get $b2\n"
            "        i32.lt_u\n"
            "        if\n"
            "          i32.const -1\n"
            "          br $done\n"
            "        end\n"
            # if b1 > b2 → 1
            "        local.get $b1\n"
            "        local.get $b2\n"
            "        i32.gt_u\n"
            "        if\n"
            "          i32.const 1\n"
            "          br $done\n"
            "        end\n"
            # bytes equal → advance
            "        local.get $idx\n"
            "        i32.const 1\n"
            "        i32.add\n"
            "        local.set $idx\n"
            "        br $lp\n"
            "      end\n"
            "      i32.const 0\n"
            "    end\n"
            "  )"
        )

    @staticmethod
    def _emit_string_eq_fn() -> str:
        """Standalone String content-equality helper.

        ``(param $p1 i32)(param $l1 i32)(param $p2 i32)(param $l2 i32)`` → i32.
        Length check, then a byte-by-byte loop — the same algorithm as the
        inline ``_translate_string_eq``, hoisted into a reusable function so a
        String ADT field compares by content, not pointer.
        """
        return (
            "  (func $eq_String "
            "(param $p1 i32) (param $l1 i32) (param $p2 i32) (param $l2 i32) "
            "(result i32)\n"
            "    (local $idx i32)\n"
            "    local.get $l1\n"
            "    local.get $l2\n"
            "    i32.ne\n"
            "    if (result i32)\n"
            "      i32.const 0\n"
            "    else\n"
            "      i32.const 0\n"
            "      local.set $idx\n"
            "      block $done (result i32)\n"
            "        loop $lp\n"
            "          local.get $idx\n"
            "          local.get $l1\n"
            "          i32.ge_u\n"
            "          if\n"
            "            i32.const 1\n"
            "            br $done\n"
            "          end\n"
            "          local.get $p1\n"
            "          local.get $idx\n"
            "          i32.add\n"
            "          i32.load8_u\n"
            "          local.get $p2\n"
            "          local.get $idx\n"
            "          i32.add\n"
            "          i32.load8_u\n"
            "          i32.ne\n"
            "          if\n"
            "            i32.const 0\n"
            "            br $done\n"
            "          end\n"
            "          local.get $idx\n"
            "          i32.const 1\n"
            "          i32.add\n"
            "          local.set $idx\n"
            "          br $lp\n"
            "        end\n"
            "        i32.const 1\n"
            "      end\n"
            "    end\n"
            "  )"
        )

    # -----------------------------------------------------------------
    # String equality
    # -----------------------------------------------------------------

    def _translate_string_eq(
        self, left: list[str], right: list[str],
    ) -> list[str]:
        """Generate WASM for string equality (byte-by-byte).

        Compares two (ptr, len) pairs:
        1. Quick length check — if lengths differ, false
        2. Same pointer shortcut — if ptrs match, true
        3. Byte-by-byte comparison loop
        """
        ptr1 = self.alloc_local("i32")
        len1 = self.alloc_local("i32")
        ptr2 = self.alloc_local("i32")
        len2 = self.alloc_local("i32")
        idx = self.alloc_local("i32")
        result = self.alloc_local("i32")

        instrs: list[str] = []
        # Store both strings
        instrs += left + [f"local.set {len1}", f"local.set {ptr1}"]
        instrs += right + [f"local.set {len2}", f"local.set {ptr2}"]

        # Default: equal (1)
        instrs += ["i32.const 1", f"local.set {result}"]

        # Length check
        instrs += [
            f"local.get {len1}", f"local.get {len2}", "i32.ne",
            "if",
            "  i32.const 0", f"  local.set {result}",
            "else",
        ]

        # Pointer check (fast path for interned strings)
        instrs += [
            f"  local.get {ptr1}", f"  local.get {ptr2}", "  i32.ne",
            "  if",
        ]

        # Byte-by-byte comparison loop
        instrs += [
            "    i32.const 0", f"    local.set {idx}",
            "    block $seq_break",
            "      loop $seq_loop",
            f"        local.get {idx}",
            f"        local.get {len1}",
            "        i32.ge_u",
            "        br_if $seq_break",
            # Compare bytes at idx
            f"        local.get {ptr1}",
            f"        local.get {idx}",
            "        i32.add",
            "        i32.load8_u",
            f"        local.get {ptr2}",
            f"        local.get {idx}",
            "        i32.add",
            "        i32.load8_u",
            "        i32.ne",
            "        if",
            "          i32.const 0",
            f"          local.set {result}",
            "          br $seq_break",
            "        end",
            # Increment idx
            f"        local.get {idx}",
            "        i32.const 1",
            "        i32.add",
            f"        local.set {idx}",
            "        br $seq_loop",
            "      end",  # loop
            "    end",    # block
        ]

        # Close pointer-check if and length-check if
        instrs += ["  end", "end"]
        instrs += [f"local.get {result}"]
        return instrs

    def _emit_euclidean(
        self, left: list[str], right: list[str], op: ast.BinOp,
        checked: str,
    ) -> list[str]:
        """Integer `/` or `%` by spec §4.4's Euclidean rule (#1978): for
        `b != 0`, `a == (a / b) * b + a % b` and `0 <= a % b < |b|`.

        *checked* is the truncating instruction with its record markers
        (`i64.div_s` or `i64.rem_s`): it computes the truncated quotient
        or remainder and is the check, trapping on a zero divisor and, for
        the quotient, on `INT_MIN / -1`.  Where the truncated remainder
        `r` is negative the quotient steps one away from zero (down for a
        positive divisor, up for a negative one) and the remainder gains
        `|b|`.  `|b|` is computed wrapping, so a divisor of `INT_MIN`
        gives `r - INT_MIN`, which is `r + 2^63` and in range.  The
        quotient reads `r` with a second `i64.rem_s` of the same operands,
        which the `i64.div_s` before it has shown cannot trap: the divisor
        is not zero, and `INT_MIN % -1` is `0` in WASM.  The verifier
        states the same rule with the solver's own `div` and `mod`
        (`vera/smt.py`).
        """
        a = self.alloc_local("i64")
        b = self.alloc_local("i64")
        prologue = [*left, f"local.set {a}", *right, f"local.set {b}"]
        if op == ast.BinOp.DIV:
            q = self.alloc_local("i64")
            return [
                *prologue,
                f"local.get {a}",
                f"local.get {b}",
                checked,                     # q = trunc(a / b), or a trap
                f"local.set {q}",
                f"local.get {q}",
                f"local.get {a}",
                f"local.get {b}",
                "i64.rem_s",                 # r: b != 0 here
                "i64.const 0",
                "i64.lt_s",
                "if (result i64)",           # r < 0: step away from zero
                "  i64.const 1",
                "  i64.const -1",
                f"  local.get {b}",
                "  i64.const 0",
                "  i64.gt_s",
                "  select",                  # b > 0 ? 1 : -1
                "else",
                "  i64.const 0",
                "end",
                "i64.sub",                   # q - step
            ]
        r = self.alloc_local("i64")
        return [
            *prologue,
            f"local.get {a}",
            f"local.get {b}",
            checked,                         # r = a rem_s b, or a trap
            f"local.tee {r}",
            "i64.const 0",
            "i64.lt_s",
            "if (result i64)",               # r < 0: r + |b|
            f"  local.get {r}",
            f"  local.get {b}",
            "  i64.const 0",
            f"  local.get {b}",
            "  i64.sub",
            f"  local.get {b}",
            "  i64.const 0",
            "  i64.gt_s",
            "  select",                      # b > 0 ? b : -b (wrapping)
            "  i64.add",
            "else",
            f"  local.get {r}",
            "end",
        ]

    def _translate_f64_mod(
        self, left: list[str], right: list[str]
    ) -> list[str]:
        """Translate f64 modulo by spec §4.4's Euclidean rule (#1978).

        WASM has no f64 remainder instruction, so ``$vera_f64_rem`` computes
        C's ``fmod`` exactly (the truncated remainder of two `Float64`
        values is itself one, so no rounding happens there), and where
        that remainder is negative and the divisor finite, ``|b|`` is added:
        the one rounding the rule states.  A NaN operand, an infinite
        dividend and a zero divisor give NaN, and an infinite divisor the
        dividend, as IEEE 754's remainder does.  The verifier states the
        same value with the solver's IEEE remainder, ``fp.rem``
        (`vera/smt.py`), which differs from ``fmod`` by ``|b|`` exactly
        where its sign differs from the Euclidean one's.
        """
        self._request_f64_rem_helper()
        tmp_a = self.alloc_local("f64")
        tmp_b = self.alloc_local("f64")
        tmp_r = self.alloc_local("f64")
        return [
            *left,
            f"local.set {tmp_a}",
            *right,
            f"local.set {tmp_b}",
            f"local.get {tmp_a}",
            f"local.get {tmp_b}",
            "call $vera_f64_rem",           # fmod(a, b), exact
            f"local.tee {tmp_r}",
            "f64.const 0",
            "f64.lt",
            f"local.get {tmp_b}",
            "f64.abs",
            "f64.const inf",
            "f64.ne",
            "i32.and",
            "if (result f64)",              # r < 0 and b finite
            f"  local.get {tmp_r}",
            f"  local.get {tmp_b}",
            "  f64.abs",
            "  f64.add",                    # r + |b|, rounded once
            "else",
            f"  local.get {tmp_r}",
            "end",
        ]

    def _request_f64_rem_helper(self) -> None:
        """Ensure the module's ``$vera_f64_rem`` helper (#1978)."""
        if "$vera_f64_rem" not in self._adt_eq_helpers:
            self._adt_eq_helpers["$vera_f64_rem"] = _F64_REM_FN

    # -----------------------------------------------------------------
    # Unary operators
    # -----------------------------------------------------------------

    def _translate_unary(
        self, expr: ast.UnaryExpr, env: WasmSlotEnv
    ) -> list[str] | None:
        """Translate unary operators to WAT."""
        operand = self.translate_expr(expr.operand, env)
        # #657 / #630 [E615]: keep as `return None` — translate_expr returns
        # None reachably for a failed string interpolation (#630); this forward
        # propagates the [E615] drop.  Do NOT convert to assert/raise.
        # See vera/skip.py, "Reachable None via the [E615] channel".
        if operand is None:
            return None  # pragma: no cover

        if expr.op == ast.UnaryOp.NOT:
            return operand + ["i32.eqz"]
        if expr.op == ast.UnaryOp.NEG:
            if self._expr_width(expr.operand) == "f64":
                return operand + ["f64.neg"]
            # #1875: the negation of an `Int` is `0 - x`, and where the
            # obligation table lists its `int_overflow` row it takes the
            # subtraction's guard, which traps at `x = -2^63`.  A negated
            # literal and the negation of a `Nat` have no row.
            row = self._row(expr, "int_overflow")
            if self._checked(row):
                return self._emit_overflow_guard(
                    ["i64.const 0"], operand, ast.BinOp.SUB, row=row)
            return ["i64.const 0"] + operand + ["i64.sub"]
        raise CodegenInvariantError("unary operator dispatch fell through", expr)  # pragma: no cover, no mutate — unreachable: the checker admits `!` and `-` alone, so no run reads the message

    # -----------------------------------------------------------------
    # Control flow
    # -----------------------------------------------------------------

    def _translate_if(
        self, expr: ast.IfExpr, env: WasmSlotEnv
    ) -> list[str] | None:
        """Translate if-then-else to WASM if/else."""
        cond = self.translate_expr(expr.condition, env)
        then = self.translate_block(expr.then_branch, env)
        else_ = self.translate_block(expr.else_branch, env)
        if cond is None or then is None or else_ is None:
            return None

        # The block's result is the width of the type the checker gave the
        # `if`, the join of its branches: a branch that always throws has
        # no width, and neither branch need be one code generation could
        # type on its own (#1525).
        result_type = self._expr_width(expr)
        if result_type is None:
            # Unit result — no (result) annotation
            return (
                cond
                + ["if"]
                + ["  " + i for i in then]
                + ["else"]
                + ["  " + i for i in else_]
                + ["end"]
            )

        # i32_pair → two i32 results (ptr, len)
        if result_type == "i32_pair":
            result_annot = "if (result i32 i32)"
        else:
            result_annot = f"if (result {result_type})"

        return (
            cond
            + [result_annot]
            + ["  " + i for i in then]
            + ["else"]
            + ["  " + i for i in else_]
            + ["end"]
        )

    # -----------------------------------------------------------------
    # String literals
    # -----------------------------------------------------------------

    def _translate_string_lit(self, expr: ast.StringLit) -> list[str]:
        """Translate a string literal to (ptr, len) on the stack."""
        offset, length = self.string_pool.intern(expr.value)
        return [f"i32.const {offset}", f"i32.const {length}"]

    # -----------------------------------------------------------------
    # String interpolation
    # -----------------------------------------------------------------

    def _interp_resolved_type_name(self, name: str | None) -> str | None:
        """Resolve an inferred type NAME to the shape that renders it.

        Interpolation is a representation-level question — "which
        `*_to_string` builtin takes this value?" — so it uses the walker
        every representation-level classifier shares
        (:func:`vera.monomorphize.resolve_type_alias`): refinement layers
        unwrap, alias chains follow, and a name that is neither is
        returned unchanged.  Returns *name* untouched when there is no
        alias environment to resolve against or the chain is cyclic
        (E132 rejects that upstream), so the dispatch falls to its loud
        skip rather than guessing.

        The name arrives RENDERED, so a parameterised spelling
        (``Identity<Int>`` for ``type Identity<T> = T``) does not match
        the alias table and is returned unchanged — deliberately, rather
        than re-parsing a rendered name.  Nothing is lost: a value of a
        generic-alias type has no WASM representation at all, so codegen
        refuses such a program at its ``let`` (measured at this revision
        and at the merge base, with and without an interpolation in the
        body).  Should that gap close, this is the seam to thread the
        type arguments through.
        """
        if name is None:
            return None
        env = getattr(self, "_alias_env", None)
        if env is None:
            return name
        resolved = resolve_type_alias(
            ast.NamedType(name=name, type_args=None),
            env.aliases, env.alias_params,
        )
        if isinstance(resolved, ast.NamedType):
            return resolved.name
        return name

    # Type -> `*_to_string` built-in dispatch: the checker's table itself
    # (#1347), not a copy that has to be kept matching it by comment.
    _INTERP_TO_STRING: ClassVar[dict[str, str]] = TO_STRING_BUILTINS

    def _translate_interpolated_string(
        self, expr: ast.InterpolatedString, env: "WasmSlotEnv",
    ) -> list[str] | None:
        """Translate an interpolated string to a chain of string_concat calls.

        Desugars at the WASM level: ``"a\\(x)b"`` becomes
        ``string_concat(string_concat("a", int_to_string(x)), "b")``.
        Each part is translated to ``(ptr, len)`` on the stack, then
        folded left with ``string_concat``.
        """
        # Collect non-empty parts as AST nodes ready for translation.
        # Continue iterating even after the first inference failure so
        # that every offending segment in a single interpolation surfaces
        # as its own [E615] diagnostic — N reports per N failures, not
        # one report per recompile.  `had_failure` tracks whether any
        # segment hit the silent-amplifier-now-loud path so we still
        # return None at the end (the function is dropped via [E602]).
        parts: list[ast.Expr] = []
        had_failure = False
        for p in expr.parts:
            if isinstance(p, str):
                if p:  # skip empty string fragments
                    parts.append(self._built(
                        ast.StringLit(value=p, span=expr.span), STRING))
            else:
                # Determine Vera type for auto-conversion, on its
                # RESOLVED form (#1347): the checker's type of the part
                # (#1525), which holds no alias.  The former walker
                # answered with the type's SPELLING — `Celsius` for a
                # `type Celsius = Float64` slot — and this dispatch looked
                # that up directly, so every alias and every refinement
                # missed the table and fell into the loud-skip branch
                # below: a check-green program dropped with "Cannot
                # interpolate value of unknown type".
                vera_type = self._interp_resolved_type_name(
                    self._type_name_of(p),
                )
                if vera_type == "String" or self._holds_nothing(p) == "never":
                    # A `Never` part (#1870) is concatenated as a `String`
                    # would be: its code ends where control stops
                    # (`WasmContext._end_never`), so the concatenation is
                    # never reached, and the reading repairs nothing.
                    parts.append(p)
                elif vera_type in self._INTERP_TO_STRING:
                    # Wrap with the appropriate `*_to_string` call.
                    fn_name = self._INTERP_TO_STRING[vera_type]
                    wrapper = self._built(ast.FnCall(
                        name=fn_name, args=(p,), span=expr.span,
                    ), STRING)
                    parts.append(wrapper)
                else:
                    # #630 Tier 2 — record every inference failure and
                    # bail at the end.  Pre-#630 this branch silently
                    # wrapped `p` in `int_to_string(...)`, which reads its
                    # arg as `i64`.  When the part's type name is
                    # None or a non-recognised name (e.g. an `i32_pair`
                    # String/Array value the canonicaliser couldn't
                    # walk), the `int_to_string` wrapper produced invalid
                    # WASM — `expected i64, found i32` at validation.
                    # That silent fallthrough was the amplifier that
                    # turned every canonicalisation gap (the ten
                    # triggers of the #602 bug class accumulated
                    # across PRs #627 + #629) into invalid emission
                    # rather than a clean compile-time skip.
                    #
                    # Post-#630: append the failing segment to the
                    # WasmContext failure list so the codegen base's
                    # `_harvest_interp_inference_failures` (called from
                    # `_compile_fn` and `_compile_lifted_closure`) can
                    # emit one [E615] diagnostic per offending segment,
                    # then fall through to the existing [E602] /
                    # closure-drop mechanism — same loud-skip behaviour
                    # that any other unsupported expression triggers,
                    # but now with a specific E-code pointing at the
                    # actual inference gap rather than a generic
                    # "unsupported expressions".  No more silent
                    # miscompilation.
                    self._interp_inference_failures.append(p)
                    had_failure = True
        # #630 [E615] / #657: THIS is the canonical reachable `return None` in
        # codegen.  It is NOT a silent skip — the failing segments were recorded
        # above and are surfaced as [E615] at the _compile_fn boundary.  Every
        # enclosing translator that forwards a translate_expr / translate_block
        # result relies on this None propagating up (see vera/skip.py,
        # "Reachable None via the [E615] channel").  Do NOT convert forwards of
        # it to assert/raise — that would crash instead of dropping via [E615].
        if had_failure:
            return None

        if not parts:  # pragma: no cover
            # All fragments were empty -> empty string
            offset, length = self.string_pool.intern("")
            return [f"i32.const {offset}", f"i32.const {length}"]

        if len(parts) == 1:
            # Single part -- translate directly
            return self.translate_expr(parts[0], env)

        # Left-fold with string_concat: concat(concat(a, b), c) ...
        result = self._built(ast.FnCall(
            name="string_concat",
            args=(parts[0], parts[1]),
            span=expr.span,
        ), STRING)
        for part in parts[2:]:
            result = self._built(ast.FnCall(
                name="string_concat",
                args=(result, part),
                span=expr.span,
            ), STRING)
        return self.translate_expr(result, env)

    # -----------------------------------------------------------------
    # Result references (postconditions)
    # -----------------------------------------------------------------

    def _translate_result_ref(self) -> list[str] | None:
        """Translate @T.result to local.get of the result temp."""
        if self._result_local is not None:
            return [f"local.get {self._result_local}"]
        raise CodegenInvariantError(  # pragma: no cover
            "@T.result reference with no result local bound")

    # -----------------------------------------------------------------
    # Assert and assume
    # -----------------------------------------------------------------

    def _translate_assert(
        self, expr: ast.AssertExpr, env: WasmSlotEnv,
    ) -> list[str] | None:
        """Translate assert(expr) → trap if false.

        Evaluates the condition; if it's false (i32.eqz), signals
        ``assertion_failed`` with the assertion's own text and traps
        (#1479).  Returns no value (Unit).
        """
        cond = self.translate_expr(expr.expr, env)
        # #657 / #630 [E615]: keep as `return None` — translate_expr returns
        # None reachably for a failed string interpolation (#630); this forward
        # propagates the [E615] drop.  Do NOT convert to assert/raise.
        # See vera/skip.py, "Reachable None via the [E615] channel".
        if cond is None:
            return None  # pragma: no cover
        trap = self._emit_trap(
            "wasm/operators.py:_translate_assert", row=self._row(expr, "assert"),
            message=(
                f"Assertion failed{self._at_line(expr)}: "
                f"assert({ast.format_expr(expr.expr)})"
            ))
        return cond + ["i32.eqz", "if", *(f"  {i}" for i in trap), "end"]

    def _translate_assume(self) -> list[str]:
        """Translate assume(expr) → no-op at runtime.

        The verifier uses assume as an axiom; at runtime it has no
        effect.  Returns empty instructions (Unit).
        """
        return []

    # -----------------------------------------------------------------
    # Quantifiers — forall/exists as runtime loops
    # -----------------------------------------------------------------

    def _translate_forall(
        self, expr: ast.ForallExpr, env: WasmSlotEnv,
    ) -> list[str] | None:
        """Translate forall(@T, domain, predicate) → loop returning Bool.

        Iterates counter from 0 to domain-1, inlining the predicate
        body with counter as the @T binding.  Short-circuits on the
        first false result.
        """
        return self._translate_quantifier(expr, env, is_forall=True)

    def _translate_exists(
        self, expr: ast.ExistsExpr, env: WasmSlotEnv,
    ) -> list[str] | None:
        """Translate exists(@T, domain, predicate) → loop returning Bool.

        Iterates counter from 0 to domain-1, inlining the predicate
        body with counter as the @T binding.  Short-circuits on the
        first true result.
        """
        return self._translate_quantifier(expr, env, is_forall=False)

    def _index_refinement_layers(
        self, te: ast.TypeExpr,
    ) -> list[naming.RefinementBinder]:
        """Each refinement a quantifier's index type carries, outermost
        first, following aliases — ``[]`` for a plain ``Int`` or ``Nat``."""
        layers: list[naming.RefinementBinder] = []
        node: ast.TypeExpr | None = te
        while node is not None:
            parts = naming.refinement_binder_parts(node, self._alias_env)
            if parts is None:
                break
            type_implicit_range(parts.predicate, parts.base, self._built)
            layers.append(parts)
            node = parts.base if parts.base_is_refinement else None
        return layers

    def _translate_quantifier(
        self,
        expr: ast.ForallExpr | ast.ExistsExpr,
        env: WasmSlotEnv,
        *,
        is_forall: bool,
    ) -> list[str] | None:
        """Shared implementation for forall/exists compilation.

        Layout:
          counter (i64) = 0
          limit   (i64) = domain
          result  (i32) = 1 (forall) or 0 (exists)
          block $qbreak_N
            loop $qloop_N
              if counter >= limit → br $qbreak_N
              if the index type's refinement holds of counter:
                push counter as @T binding
                evaluate predicate body → i32
                forall: if false → result=0, br $qbreak_N
                exists: if true  → result=1, br $qbreak_N
              counter++
              br $qloop_N
            end
          end
          local.get result

        The index type's refinement is HONOURED (#1506 review): the
        quantifier ranges over the values below the bound that satisfy it,
        so ``forall`` means ``P(i) ==> body(i)`` for each index and
        ``exists`` means ``P(i) && body(i)`` for some.  It was never read —
        the runtime check of ``forall(@{ @Nat | @Nat.0 < 2 }, 5, ...)``
        tested every index below 5, and an ``exists`` over a refinement
        nothing satisfies still answered the body's value.
        """
        # Evaluate domain
        domain_instrs = self.translate_expr(expr.domain, env)
        # #657 / #630 [E615]: keep as `return None` — translate_expr returns
        # None reachably for a failed string interpolation (#630); this forward
        # propagates the [E615] drop.  Do NOT convert to assert/raise.
        # See vera/skip.py, "Reachable None via the [E615] channel".
        if domain_instrs is None:
            return None  # pragma: no cover

        # Translate predicate body with counter as binding
        pred = expr.predicate
        # The backstop for rule 3 (`vera.lowering`): the checker refuses a
        # predicate without one Int or Nat parameter written as a type name,
        # or one typed by a type parameter (E179), so no check-green program
        # reaches the raise.
        if not quantifier_predicate_shape_lowerable(pred):
            raise CodegenInvariantError(  # pragma: no cover
                "a quantifier predicate without exactly one parameter "
                "written as a type name reached code generation; "
                "vera.lowering.quantifier_predicate_shape_lowerable refuses "
                "it, and the checker refuses it at the predicate (E179)",
                expr)
        param_te = pred.params[0]
        assert isinstance(param_te, ast.NamedType)  # noqa: S101
        # #1208: the counter is bound under the parameter's slot name as the
        # checker binds it, the key the body's `@T.n` looks itself up under
        # (`naming.slot_ref_key`).  The name's head alone missed for a
        # parameterised alias: `fn(@Id<Int> -> @Bool)` read `@Id<Int>.0` as
        # a dangling slot (E699), or as an enclosing `@Id<Int>` parameter
        # where one was in scope (PR #1687 review).
        param_type_name = self._type_expr_to_slot_name(param_te)
        assert param_type_name is not None  # noqa: S101 — a name renders
        counter_local = self.alloc_local("i64")
        limit_local = self.alloc_local("i64")
        result_local = self.alloc_local("i32")
        inner_env = env.push(param_type_name, counter_local)

        body_instrs = self.translate_block(pred.body, inner_env)
        # #657 / #630 [E615]: keep as `return None` — translate_block returns
        # None reachably when the predicate body ends in a failed string
        # interpolation (#630); this forward propagates the [E615] drop.  Do NOT
        # convert to assert/raise.  See vera/skip.py, "Reachable None via [E615]".
        if body_instrs is None:
            return None  # pragma: no cover

        # The index type's refinement, each layer of it: `P(counter)` as an
        # i32, outermost first.
        layer_conds: list[list[str]] = []
        for layer in self._index_refinement_layers(expr.binding_type):
            # #1695: the layer's operations are the table's rows of this
            # quantifier's evaluation.
            with self._evaluating(("quantifier", expr.node_id)):
                cond = self.translate_expr(
                    layer.predicate, env.push(layer.binder_name, counter_local))
            if cond is None:
                return None  # pragma: no cover — the [E615] channel above
            layer_conds.append(cond)

        # Unique labels
        qid = self._next_quant_id
        self._next_quant_id += 1
        brk = f"$qbreak_{qid}"
        lp = f"$qloop_{qid}"

        init_val = "1" if is_forall else "0"
        instructions: list[str] = []

        # Initialize
        instructions.extend(domain_instrs)
        instructions.append(f"local.set {limit_local}")
        instructions.append("i64.const 0")
        instructions.append(f"local.set {counter_local}")
        instructions.append(f"i32.const {init_val}")
        instructions.append(f"local.set {result_local}")

        # Loop structure
        instructions.append(f"block {brk}")
        instructions.append(f"  loop {lp}")

        # Termination check: counter >= limit → break
        instructions.append(f"    local.get {counter_local}")
        instructions.append(f"    local.get {limit_local}")
        instructions.append("    i64.ge_s")
        instructions.append(f"    br_if {brk}")

        # Evaluate predicate body (counter is in env as @T), and
        # short-circuit: forall on a false predicate → result=0, break;
        # exists on a true one → result=1, break.
        step: list[str] = list(body_instrs)
        if is_forall:
            step += ["i32.eqz", "if", "  i32.const 0",
                     f"  local.set {result_local}", f"  br {brk}", "end"]
        else:
            step += ["if", "  i32.const 1",
                     f"  local.set {result_local}", f"  br {brk}", "end"]
        # An index outside the refinement is not in the range.  Each layer
        # guards the step, wrapped outermost first so the INNERMOST is
        # tested first and each outer layer only where the ones inside it
        # hold: an outer predicate may be defined only there (`12 / @Pos.0`
        # over a `Pos` that excludes 0), which an eager `i32.and` of the
        # layers would evaluate at every index (PR #1508 review).
        for cond in layer_conds:
            step = [*cond, "if", *(f"  {i}" for i in step), "end"]
        for instr in step:
            instructions.append(f"    {instr}")

        # Increment counter
        instructions.append(f"    local.get {counter_local}")
        instructions.append("    i64.const 1")
        instructions.append("    i64.add")
        instructions.append(f"    local.set {counter_local}")
        instructions.append(f"    br {lp}")

        instructions.append("  end")  # loop
        instructions.append("end")    # block

        # Push result
        instructions.append(f"local.get {result_local}")

        return instructions

    # -----------------------------------------------------------------
    # old/new state expressions (postconditions)
    # -----------------------------------------------------------------

    def _translate_old_expr(self, expr: ast.OldExpr) -> list[str] | None:
        """Translate old(State<T>) → local.get of saved pre-execution state."""
        # The snapshot map is keyed by the cell FAMILY (see
        # `_collect_old_types`), so `old(State<Count>)` reads the `Nat`
        # snapshot (#1205) and `old(State<MaybeInt>)` the `Option<Int>` one
        # (#1209) — one derivation, `_state_effect_family`, on both sides.
        local_idx = self.get_old_state_local(
            self._state_effect_family(expr.effect_ref))
        if local_idx is None:
            # Reachable, and pinned: the checker accepts a contract naming a
            # `State<T>` the function's effect row does not declare, so there
            # is no snapshot to read.  E699 says exactly that ("the type
            # checker should have rejected the input"), which is the honest
            # report until it does — tracked as #1298.
            raise CodegenInvariantError(
                "old(State<T>) has no saved pre-execution state local", expr)
        return [f"local.get {local_idx}"]

    def _translate_new_expr(self, expr: ast.NewExpr) -> list[str] | None:
        """Translate new(State<T>) → call state_get to read current value."""
        state_type_arg(expr.effect_ref)  # shape validation; raises otherwise
        # Keyed by the cell FAMILY, exactly as `_translate_old_expr` above
        # keys the snapshot map — one derivation, `_state_effect_family`, on
        # both sides of the same `ensures` clause (#1285).  This used to read
        # the name-keyed `_effect_ops["get"]`, which holds whichever family
        # the ROW registered first: under `effects(<State<Int>, State<Bool>>)`
        # a `new(State<Bool>)` took `state_get_Int`, feeding an i64 into the
        # Bool comparison's `i32.eq` — check-green, verify-green, and dead at
        # load with wasmtime's raw type mismatch.  A bare `get(())` names no
        # family and so is right to read the name-keyed registry; a contract
        # names one and must not.
        family = self._state_effect_family(expr.effect_ref)
        call_target = self._state_getters.get(family)
        if call_target is None:
            # The `old()` twin above, reached the same way and pinned beside
            # it: a contract naming a family the row does not declare has no
            # cell to read.  Pre-#1285 this branch could not fire, because
            # the name-keyed lookup found SOME getter and read the wrong
            # cell — the defect, in its purest form.
            raise CodegenInvariantError(
                f"new(State<{family}>) has no registered state getter", expr)
        # The read calls the cell, so it records it (#1744).
        self._use_cell(CellNames(
            family=family, base=self._state_effect_family_base(expr.effect_ref),
            type_expr=state_type_arg(expr.effect_ref)))
        return [f"call {call_target}"]

    # -----------------------------------------------------------------
    # @Nat subtraction underflow guard (#520)
    # -----------------------------------------------------------------


    def _emit_nat_sub_guard(
        self, left: list[str], right: list[str], *, row: Row,
    ) -> list[str]:
        """Emit a guarded `i64.sub` that traps on underflow.

        Pattern:

            [left] [right]
            local.set $rhs_tmp     ;; pop rhs into temp
            local.tee $lhs_tmp     ;; pop lhs into temp, leave on stack
            local.get $rhs_tmp     ;; push rhs back (stack: [lhs, rhs])
            i64.lt_s               ;; lhs < rhs?
            if
              <vera.trap nat_underflow> unreachable
            end
            local.get $lhs_tmp
            local.get $rhs_tmp
            i64.sub

        The trap names itself (#1479): it signals ``nat_underflow`` with a
        message quoting the two operands and the ``requires(lhs >= rhs)``
        that discharges the site's ``nat_sub`` obligation, so a reader is
        handed the clause to add rather than a bare ``unreachable``.  Both
        operands are `@Nat`, non-negative i64s (spec §2.2), so the signed
        comparison orders them as the values they are.
        """
        lhs_tmp = self.alloc_local("i64")
        rhs_tmp = self.alloc_local("i64")
        trap = self._emit_trap(
            "wasm/operators.py:_emit_nat_sub_guard", row=row,
            message=self._nat_sub_message(row.node))
        return [
            *left,
            *right,
            f"local.set {rhs_tmp}",
            f"local.tee {lhs_tmp}",
            f"local.get {rhs_tmp}",
            "i64.lt_s",
            "if",
            *(f"  {i}" for i in trap),
            "end",
            f"local.get {lhs_tmp}",
            f"local.get {rhs_tmp}",
            "i64.sub",
        ]

    def _note_quotient_overflow(self, expr: ast.BinaryExpr) -> str:
        """The record entry for a signed division's second trap condition,
        ``INT_MIN / -1``, whose quotient leaves the i64 range (#1479); its
        marker goes on the same ``i64.div_s``.  Returns ``""`` where the
        obligation table lists no `int_overflow` row for the division: a
        `@Nat` dividend is never ``INT_MIN`` and a `@Nat` divisor never -1
        (spec §2.2), and a literal divisor is -1 only as the negation of
        the literal 1 (#1695)."""
        row = self._row(expr, "int_overflow")
        if not self._checked(row):
            return ""
        return self._record_check(
            row, emitter="wasm/operators.py:_note_quotient_overflow")

    def _at_line(self, at: ast.Node | None) -> str:
        """Where a trap message says its check is: `` (line N)`` in a
        program's own code, `` (in library function f)`` in the body of the
        library's ``f``, `` (in the library)`` in the body of a function in
        the library's reserved namespace, or nothing for an unspanned node.  The backtrace
        names the function, and this names the line.

        The one place a check's message is placed, so both hosts print the
        same text (the message is interned in the module).  A library
        function's line is a line of the library's source, which is not a
        line of the user's file, so it is never printed (spec section
        11.8.5): the message names the library function, and the failure is
        placed at the user's function that called it."""
        if self.library_fn is not None:
            from vera.prelude import in_library_namespace

            # #1731: a function in the library's reserved namespace is
            # shared by several built-ins, and its name is not one a
            # program can write, so the message names neither: the
            # failure is placed at the program's call as any library
            # body's is.
            if in_library_namespace(self.library_fn):
                return " (in the library)"
            return f" (in library function {self.library_fn})"
        if at is None or at.span is None:
            return ""
        return f" (line {at.span.line})"

    def _nat_sub_message(self, at: ast.Node | None) -> str:
        """The `nat_underflow` message: the two operands, and the clause that
        discharges the subtraction.  Each is a node rendered whole by
        :func:`ast.format_expr`, so an operand keeps the parentheses its
        precedence needs (#1573): `@Nat.1 - (@Nat.0 - @Nat.2)`."""
        assert isinstance(at, ast.BinaryExpr)  # noqa: S101 — the one caller passes the subtraction
        site = ast.format_expr(at)
        bound = ast.format_expr(
            ast.BinaryExpr(op=ast.BinOp.GE, left=at.left, right=at.right))
        return (
            f"@Nat subtraction `{site}` would be negative"
            f"{self._at_line(at)}: its right operand is larger than its "
            f"left.  Add `requires({bound})` to the enclosing "
            "function, or compute in @Int."
        )

    def _guard_nat_narrowing(
        self, value: list[str], node: ast.Node, *,
        evaluation: Evaluation | None = None,
    ) -> list[str]:
        """*value*, the translation of *node*, behind the `@Int` to `@Nat`
        sign guard iff the obligation table lists a `nat_bind` row at
        *node* with a check of its own (#1695): the one decision every
        binding site reads, where each used to decide for itself.

        The guard is recorded under the emitter whose decision it used to
        be: a component a construction's requirement handed down
        (``Row.handed``) under the composite-coercion emitter, every other
        narrowing under this one, so the record a reconciliation reads
        keeps its classes.
        """
        row = self._row(node, "nat_bind", evaluation=evaluation)
        if not self._checked(row):
            return value
        assert row is not None  # noqa: S101 — `_checked`
        if row.handed:
            return self._emit_negative_i64_guard(
                value, trap=self._emit_component_coercion(row=row))
        return self._emit_nat_bind_guard(value, row=row)

    def _emit_nat_bind_guard(
        self, value: list[str], *, row: Row, at: ast.Node | None = None,
    ) -> list[str]:
        """Emit a guarded value that traps if it is a negative i64.

        The binding-site analogue of :py:meth:`_emit_nat_sub_guard`
        (#552): a runtime safety net for an @Int -> @Nat narrowing the
        verifier could not discharge statically (Tier 3), or that reaches
        codegen without ``vera verify`` having run.  Emitted at the @Nat
        binding sites — ``let @Nat = <Int>``, tuple destructure, top-level
        match bind, ADT sub-pattern bind, concrete constructor field, and
        call argument (#747).  Pattern:

            [value]
            local.tee $tmp     ;; leave value on stack, copy to temp
            i64.const 0
            i64.lt_s           ;; value < 0?
            if
              <vera.trap nat_guard> unreachable
            end
            local.get $tmp     ;; restore the (now-checked) value

        The trap carries its OWN kind (#754): the guard signals
        ``nat_guard`` through ``vera.trap`` immediately before the
        ``unreachable``, so the runtime reports it with a Fix naming the
        `requires(... >= 0)` that would discharge it rather than the generic
        ``unreachable`` paragraph.  The guard never fires on a value the
        verifier proved non-negative, so a Tier-1-clean program pays only
        dead instructions, never a trap.
        """
        # `_emit_trap` raises the import's flag beside the emission, not at
        # module assembly — a guard emitted without it would reference an
        # undeclared `$vera.trap` (the #808 / #1376 discipline).
        trap = self._emit_trap(
            "wasm/operators.py:_emit_nat_bind_guard", row=row, at=at)
        return self._emit_negative_i64_guard(value, trap=trap)

    def _emit_negative_i64_guard(
        self, value: list[str], *, trap: list[str],
    ) -> list[str]:
        """The mechanism behind the @Int->@Nat narrowing guard (#552): leave
        *value* on the stack, but trap when it reads as a negative i64.
        *trap* is the caller's own signal from ``_emit_trap``, naming its
        kind (``nat_guard``) so the runtime reports the boundary that
        failed.

            [value]
            local.tee $tmp     ;; leave value on stack, copy to temp
            i64.const 0
            i64.lt_s           ;; value < 0?
            if <trap> end
            local.get $tmp     ;; restore the (now-checked) value
        """
        tmp = self.alloc_local("i64")
        return [
            *value,
            f"local.tee {tmp}",
            "i64.const 0",
            "i64.lt_s",
            "if",
            *(f"  {i}" for i in trap),
            "end",
            f"local.get {tmp}",
        ]

    def _guard_nat_instantiated_arg(
        self, arg: ast.Expr, instrs: list[str],
    ) -> list[str]:
        """The sign guard at a generic call's argument whose formal the
        checker instantiated at `@Nat`, wrapped around *instrs*, the
        argument's translation.

        A type argument only literals would fix takes the type the call's
        result is expected at (spec §4.2), so `pick(-3, 5)` returned into a
        `@Nat` is `pick` at `Nat`, and the `-3` narrows into the `@Nat`
        formal: the verifier records it there (`nat_bind`, a call
        argument).  Nothing else checks it.  Monomorphisation names the
        clone from the arguments' own types (`pick$Int`), so the clone's
        `@Nat` flags say nothing, a built-in's translator has none, and the
        call's result is a `@Nat` by the checker's types, which the return
        boundary trusts (:func:`vera.narrowing.nat_narrowing`).  A generic
        body computes no `T` of its own, so checking each argument where it
        enters is what makes that trust sound.

        Guarded where the argument narrows by the checker's type of it: the
        question the return boundary asks (#758), and the verifier's
        answer, which records nothing for a generic call the checker
        instantiated at `Nat` (its own arguments are checked at its own
        call).
        """
        return self._guard_nat_narrowing(instrs, arg)

    def _collect_narrowing_return_leaves(self, body: ast.Expr) -> set[int]:
        """The ``id()`` of every tail-position return leaf of a ``@Nat``
        return that the obligation table lists a checked ``@Nat`` return row
        at (#758, #1836).  Each such leaf is guarded inline, never by a wrap
        of the whole body (#983 review), so a non-narrowing @Nat->@Nat
        recursive tail call (`drain(@Int.0 - 1)`) has nothing after it.  A
        narrowing leaf that is a call (an @Int-returning tail call) is a
        checked row at the call, so ``ObligationTable.tail_calls`` lowers it
        to a plain ``call`` and its guard runs (#1849).

        Which leaves narrow is the table's: it lists a row at a leaf by the
        shared rule (:func:`vera.narrowing.nat_narrowing`, a genuine
        @Nat->@Nat tail call is a @Nat there and has no row), over the leaves
        :func:`vera.obligations.table.return_leaves` names, which the
        verifier's per-leaf discharge reads too.
        """
        leaves: set[int] = set()
        #: The leaves this descent decided need no guard, for the record a
        #: reconciliation reads (`CompileResult.unguarded_return_leaves`):
        #: which arms of a guarded join were left unguarded on purpose.
        self._return_leaves_left: list[ast.Expr] = []
        # #1695: the obligation table lists a `nat_bind` row, of the
        # return's evaluation, at each leaf that narrows; the descent here
        # is the same one the table makes.
        for leaf in return_leaves(body):
            if self._checked(self._row(leaf, "nat_bind", evaluation=("return",))):
                leaves.add(id(leaf))
            else:
                self._return_leaves_left.append(leaf)
        return leaves

    def _guard_nat_return_leaf(
        self, expr: ast.Expr, instrs: list[str],
    ) -> list[str]:
        """Wrap a tail-position leaf's WAT with the #758 @Int->@Nat narrowing
        guard when the obligation table lists a checked ``nat_bind`` row of
        the return at *expr* (per-leaf emission, #983 review).

        A no-op at any other leaf, so only the genuine narrowing leaves pay
        the guard; a non-narrowing @Nat->@Nat recursive tail leaf has no row
        and keeps its ``return_call``.  A narrowing leaf that is a call has
        its row at the call, so ``ObligationTable.tail_calls`` lowers it to a
        plain ``call`` and this guard runs after it (#1849).
        """
        return self._guard_nat_narrowing(instrs, expr, evaluation=("return",))


    # -----------------------------------------------------------------
    # @Int / @Nat integer-overflow runtime guard (#798)
    # -----------------------------------------------------------------

    # WASM literal forms for the two's-complement i64 bounds.  ``i64.const``
    # accepts the value ``-9223372036854775808`` directly (the lexer reads a
    # negative literal, not ``-(9223372036854775808)`` whose magnitude is out
    # of the signed range), so emitting ``str(_I64_MIN_CODEGEN)`` is correct.
    _I64_MIN_CODEGEN = -(2**63)

    @contextmanager
    def _handing_down(
        self, expr: ast.Expr, component_ty: object | None,
    ) -> Iterator[None]:
        """Hand *component_ty* to the container literal *expr* stands for,
        for the length of the block (R-1412 F3).

        The checker records a target for the OUTERMOST literal of a nested
        construction and none for the literals inside it, while the
        verifier's descent (``_descend_construction_container``) threads the
        component type down and obligates what it reaches.  This is the
        codegen twin of that threading, over the same positions — the caller
        is a `Tuple` argument, an array-literal element or a ``map_insert``
        value / receiver — and through the same wrappers: an ``if`` or
        ``match`` stands where its arms do, and a block where its tail does.
        The type lands on the `Tuple`, array literal or ``map_insert`` it
        reaches, which reads it through :py:meth:`_container_target_full` /
        :py:meth:`_container_target_refined` when its own span has no
        recorded target.

        Keyed by node rather than held in one ambient variable: an ambient
        value is visible to EVERYTHING translated beneath the component —
        a call argument, a block statement, a branch condition — so an
        unrelated `Tuple` there read the enclosing component's type as its
        own.  Registered for this component's translation only, so a sibling
        never sees another's.
        """
        keys: list[int] = []
        if component_ty is not None:
            self._register_hand_down(expr, component_ty, keys)
        try:
            yield
        finally:
            for key in keys:
                self._handed_down_types.pop(key, None)

    def _register_hand_down(
        self, expr: ast.Expr, component_ty: object, keys: list[int],
    ) -> None:
        if isinstance(expr, ast.IfExpr):
            for arm in (expr.then_branch, expr.else_branch):
                if arm is not None:
                    self._register_hand_down(arm, component_ty, keys)
        elif isinstance(expr, ast.MatchExpr):
            for match_arm in expr.arms:
                self._register_hand_down(match_arm.body, component_ty, keys)
        elif isinstance(expr, ast.Block):
            if expr.expr is not None:
                self._register_hand_down(expr.expr, component_ty, keys)
        elif ((isinstance(expr, ast.ConstructorCall) and expr.name == "Tuple")
                or isinstance(expr, ast.ArrayLit)
                or (isinstance(expr, ast.FnCall)
                    and expr.name == "map_insert")):
            self._handed_down_types[id(expr)] = (expr, component_ty)
            keys.append(id(expr))

    def _handed_down_type(self, expr: ast.Expr) -> object | None:
        entry = self._handed_down_types.get(id(expr))
        if entry is None or entry[0] is not expr:
            return None
        return entry[1]

    def _container_target_full(self, expr: ast.Expr) -> object | None:
        """A container literal's target (R-1412 F3), with the refinement
        unwrapped like :py:meth:`_target_codegen_type_full`.

        The type its position handed down comes FIRST, the recorded one
        second.  The verifier's descent types a nested literal from the
        position alone and never consults the node's own record, and the
        record can be wrong where the position is not: a ``map_insert``
        value's recorded target is the ERASED base, generic unification
        having resolved ``V`` against the ``map_new()`` receiver, so a
        `Tuple` stored as a ``Map<String, Tuple<Nat, Int>>`` value is
        recorded as a ``Tuple<Int, Int>``.  A literal no position reaches
        has nothing handed down, and reads its record as before.
        """
        handed = self._handed_down_type(expr)
        if handed is not None:
            return getattr(handed, "base", handed)
        return self._target_codegen_type_full(expr)

    def _container_target_refined(self, expr: ast.Expr) -> object | None:
        """:py:meth:`_container_target_full` with the refinement intact, like
        :py:meth:`_target_codegen_type_refined`."""
        handed = self._handed_down_type(expr)
        if handed is not None:
            return handed
        return self._target_codegen_type_refined(expr)

    def _target_codegen_type_full(self, expr: ast.Expr) -> object | None:
        """The checker-recorded *target* type of *expr* (the ``expected`` it was
        checked against), unwrapping any refinement to its base — the codegen
        dual of ``ContractVerifier._target_type_of`` (#820).

        Returns the raw ``Type`` so callers can inspect an ``AdtType``'s
        ``type_args`` (a ``Tuple<Int, Int>`` component target, an ``Array<Int>``
        element target).  ``None`` when the target-type table was not threaded
        (an unverified ``transform -> compile``) or the span carries no target.
        """
        table = self._expr_target_types
        key = expr.node_id
        if key is None:
            return None
        ty = table.get(key)
        if ty is None:
            return None
        return getattr(ty, "base", ty)

    def _target_codegen_type_refined(self, expr: ast.Expr) -> object | None:
        """The checker-recorded target of *expr* WITHOUT the refinement
        unwrap :py:meth:`_target_codegen_type_full` performs (#1426).

        The unwrap exists because every caller before #1426 asked a
        base-shaped question — "is this component a `@Nat`?", "an `@Int`?" —
        for which the refinement is noise.  A §2.6.5 guard asks the opposite
        question: the predicate IS the answer, and the base alone cannot
        reconstruct it.  So this reads the same table and hands back what is
        in it.
        """
        table = self._expr_target_types
        key = expr.node_id
        if key is None:
            return None
        return table.get(key)

    @staticmethod
    def refined_type_expr(resolved_ty: object | None) -> ast.TypeExpr | None:
        """A ``TypeExpr`` the §2.6.5 guard lowering can consume, minted from
        a checker-side ``RefinedType`` — or ``None`` when there is no
        refinement to guard (#1426).

        Construction positions know their component's type only as the
        checker's SEMANTIC type: a constructor layout records a field's name
        with the predicate already discarded, a `Tuple` carrier has no
        per-field metadata at all, and an array literal carries a name
        string.  The guard emitter, by contrast, is written against the
        SYNTAX — it chases a `TypeExpr`'s alias chain to a
        `ast.RefinementType`.  The two meet here.

        There is no reverse map from a semantic refinement to the alias that
        declared it, and there could not be a well-defined one: two aliases
        may resolve to structurally identical types.  What makes the
        synthesis exact anyway is that `types.RefinedType` keeps the
        predicate's own AST node, so nothing is reconstructed — the minted
        node carries the same predicate the checker recorded, over a
        `NamedType` naming the RESOLVED base.  Resolving the base is what
        makes the binder agree: `refinement_binder_parts` names the binder
        from the base, the predicate references the base it was written
        over, and a resolved base cannot disagree with itself the way a
        written alias can.

        ``None`` for a non-refinement, for a refinement over a base with no
        nameable head (a function type, a bare type variable), and for a
        refinement OVER a refinement — the last because
        `_emit_bind_refine_guard` refuses that base anyway, and minting a
        node it will only reject reads as a guard that exists.
        """
        if resolved_ty is None or type(resolved_ty).__name__ != "RefinedType":
            return None
        base = getattr(resolved_ty, "base", None)
        predicate = getattr(resolved_ty, "predicate", None)
        if base is None or predicate is None:
            return None
        if type(base).__name__ == "RefinedType":
            return None
        base_name = getattr(base, "name", None)
        if not isinstance(base_name, str):
            return None
        return ast.RefinementType(
            base_type=ast.NamedType(name=base_name, type_args=None),
            predicate=predicate,
        )

    @staticmethod
    def _adt_arg_type(target: object | None, index: int) -> object | None:
        """*target*'s ``index``-th type argument, refinement INTACT (#1426).

        The sibling predicates beside this one answer base-shaped questions
        and unwrap; a §2.6.5 guard needs the refinement itself, so this hands
        back the argument as recorded.  ``None`` whenever the target is not
        an ADT with that many arguments — a `Tuple` carrier with no threaded
        target, an unverified `transform -> compile` — which leaves the
        component where it was rather than guessing at a predicate.
        """
        args = getattr(target, "type_args", None)
        if not isinstance(args, tuple) or index >= len(args):
            return None
        return args[index]


    def _emit_overflow_guard(
        self,
        left: list[str],
        right: list[str],
        op: ast.BinOp,
        *,
        row: Row,
    ) -> list[str]:
        """Dispatch to the per-op guarded arithmetic sequence (#798).

        Each sequence computes the wrapping result, checks whether the true
        (unbounded) result left the i64 range — a @Nat's as an @Int's, since
        a @Nat is the non-negative half of the same i64 (spec §2.2) — and on
        overflow signals ``overflow`` through ``vera.trap`` then traps, so
        the runtime reports the overflow kind and its Fix paragraph (#808)
        rather than the generic ``unreachable``; otherwise it leaves the
        wrapping result on the stack.  @Nat SUB never reaches here (excluded
        by the caller; it is ``nat_sub`` underflow).

        The trap is emitted ONCE, here, and handed to the sequence, which
        splices it at its single trap site — one check, one signal, one
        entry in the per-module record (#1479).
        """
        trap = self._emit_trap("wasm/operators.py:_emit_overflow_guard", row=row)
        if op == ast.BinOp.ADD:
            return self._emit_int_add_guard(left, right, trap)
        if op == ast.BinOp.SUB:
            return self._emit_int_sub_guard(left, right, trap)
        return self._emit_int_mul_guard(left, right, trap)

    def _emit_int_add_guard(
        self, left: list[str], right: list[str], trap: list[str],
    ) -> list[str]:
        """@Int ADD, signed i64.  Overflow iff ``((a^r) & (b^r)) < 0`` —
        the Hacker's-Delight 2-12 test: ``a+b`` overflows iff ``a`` and ``b``
        share a sign but the wrapped result ``r`` has the opposite sign.
        Leaves ``r`` on the stack."""
        a_tmp = self.alloc_local("i64")
        b_tmp = self.alloc_local("i64")
        r_tmp = self.alloc_local("i64")
        return [
            *left,
            f"local.set {a_tmp}",
            *right,
            f"local.set {b_tmp}",
            f"local.get {a_tmp}",
            f"local.get {b_tmp}",
            "i64.add",
            f"local.tee {r_tmp}",          # stack: [r]
            # (a ^ r):
            f"local.get {a_tmp}",
            f"local.get {r_tmp}",
            "i64.xor",                       # stack: [r, (a^r)]
            # (b ^ r):
            f"local.get {b_tmp}",
            f"local.get {r_tmp}",
            "i64.xor",                       # stack: [r, (a^r), (b^r)]
            "i64.and",                       # stack: [r, (a^r)&(b^r)]
            "i64.const 0",
            "i64.lt_s",                      # stack: [r, cond]
            "if",
            *(f"  {i}" for i in trap),
            "end",                           # stack: [r]
        ]

    def _emit_int_sub_guard(
        self, left: list[str], right: list[str], trap: list[str],
    ) -> list[str]:
        """@Int SUB, signed i64, ``a - b`` (left=minuend).  Overflow iff
        ``((a^b) & (a^r)) < 0``: ``a-b`` overflows iff ``a`` and ``b`` differ
        in sign and the result ``r`` differs in sign from ``a``.  Operand
        order is load-bearing (asymmetric test).  Leaves ``r`` on the stack."""
        a_tmp = self.alloc_local("i64")
        b_tmp = self.alloc_local("i64")
        r_tmp = self.alloc_local("i64")
        return [
            *left,
            f"local.set {a_tmp}",
            *right,
            f"local.set {b_tmp}",
            f"local.get {a_tmp}",
            f"local.get {b_tmp}",
            "i64.sub",
            f"local.tee {r_tmp}",          # stack: [r]
            # (a ^ b):
            f"local.get {a_tmp}",
            f"local.get {b_tmp}",
            "i64.xor",                       # stack: [r, (a^b)]
            # (a ^ r):
            f"local.get {a_tmp}",
            f"local.get {r_tmp}",
            "i64.xor",                       # stack: [r, (a^b), (a^r)]
            "i64.and",                       # stack: [r, (a^b)&(a^r)]
            "i64.const 0",
            "i64.lt_s",                      # stack: [r, cond]
            "if",
            *(f"  {i}" for i in trap),
            "end",                           # stack: [r]
        ]

    def _emit_int_mul_guard(
        self, left: list[str], right: list[str], trap: list[str],
    ) -> list[str]:
        """@Int MUL, signed i64 — the dangerous one.  Division round-trip with
        the ``INT_MIN * -1`` special case.

        ``overflow ⟺ a != 0 && ((a == -1 && b == INT_MIN) || (a != -1 && r/a != b))``

        The ``a == 0`` branch avoids ``r/0``; the ``a == -1`` pre-check avoids
        the native ``i64.div_s`` trap on ``INT_MIN / -1`` (testing ``b ==
        INT_MIN`` instead).  The two overflow conditions are folded into ONE
        i32 flag by value-producing ``if`` blocks, and the flag gates the
        single trap site — so the check signals once, whichever condition
        fired.  ``local.set r_tmp`` clears the operand stack before the
        nested blocks, and ``r`` is pushed at the end.  Leaves ``r`` on the
        stack."""
        a_tmp = self.alloc_local("i64")
        b_tmp = self.alloc_local("i64")
        r_tmp = self.alloc_local("i64")
        return [
            *left,
            f"local.set {a_tmp}",
            *right,
            f"local.set {b_tmp}",
            f"local.get {a_tmp}",
            f"local.get {b_tmp}",
            "i64.mul",
            f"local.set {r_tmp}",          # stack empty
            f"local.get {a_tmp}",
            "i64.eqz",
            "if (result i32)",               # a == 0 → safe
            "  i32.const 0",
            "else",
            f"  local.get {a_tmp}",
            "  i64.const -1",
            "  i64.eq",
            "  if (result i32)",             # a == -1: overflow iff b == INT_MIN
            f"    local.get {b_tmp}",
            f"    i64.const {self._I64_MIN_CODEGEN}",
            "    i64.eq",
            "  else",                        # a != 0 && a != -1 → safe to divide
            f"    local.get {r_tmp}",
            f"    local.get {a_tmp}",
            "    i64.div_s",
            f"    local.get {b_tmp}",
            "    i64.ne",                    # r/a != b → overflow
            "  end",
            "end",
            "if",                            # the one trap site
            *(f"  {i}" for i in trap),
            "end",
            f"local.get {r_tmp}",          # stack: [r]
        ]
