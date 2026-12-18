"""Parser built-in translation mixin for WasmContext.

Handles: parse_nat, parse_int, parse_bool, parse_float64, each to the
grammar spec §9.6.15 states (#1869).  All four strip the whitespace
`string_is_whitespace` tests from both ends (through
:func:`~vera.wasm.helpers.emit_is_ascii_whitespace`) and return a
``Result<T, String>`` ADT, the error messages from ``string_pool``.

``parse_nat`` and ``parse_int`` are one inline scanner
(:meth:`CallsParsingMixin._translate_parse_integer`), ``parse_bool`` an
inline comparison, and ``parse_float64`` a call of the generated
:data:`vera.wasm.float_parse.ENTRY`, which reads the decimal exactly.
"""

from __future__ import annotations

from vera import ast
from vera.wasm import float_parse
from vera.wasm.helpers import (
    WasmSlotEnv,
    emit_is_ascii_whitespace,
    gc_shadow_push,
)

#: The scanners' status: the value, an empty text (or a sign alone), a
#: text outside the grammar, a value outside the type.
_OK, _EMPTY, _INVALID, _RANGE = 0, 1, 2, 3


class CallsParsingMixin:
    """Methods for translating parse_* built-in functions."""

    def _translate_parse_nat(
        self, arg: ast.Expr, env: WasmSlotEnv,
    ) -> list[str] | None:
        """Translate parse_nat(s) → Result<Nat, String> (i32 pointer).

        The grammar is ``[+-]? digit+`` between whitespace, as
        ``parse_int``'s, and the value a `Nat`: a ``-`` before a numeral
        that is not zero is ``Err("invalid digit")``, and one above
        ``2^63 - 1`` ``Err("out of range")``.
        """
        return self._translate_parse_integer(arg, env, nat=True)

    def _translate_parse_int(
        self, arg: ast.Expr, env: WasmSlotEnv,
    ) -> list[str] | None:
        """Translate parse_int(s) → Result<Int, String> (i32 pointer).

        The grammar is ``[+-]? digit+`` between whitespace; a numeral
        outside ``-2^63 .. 2^63 - 1`` is ``Err("out of range")``.
        """
        return self._translate_parse_integer(arg, env, nat=False)

    def _emit_strip(
        self, ptr: int, start: int, end: int, byte: int, tag: str,
    ) -> list[str]:
        """Move ``start`` past the whitespace at the front and ``end`` back
        past the whitespace at the back (``start`` is 0 and ``end`` the
        length on entry)."""
        ins = [
            f"block $brk_ls_{tag}",
            f"  loop $lp_ls_{tag}",
            f"    local.get {start}",
            f"    local.get {end}",
            "    i32.ge_u",
            f"    br_if $brk_ls_{tag}",
            f"    local.get {ptr}",
            f"    local.get {start}",
            "    i32.add",
            "    i32.load8_u offset=0",
            f"    local.set {byte}",
            *emit_is_ascii_whitespace(byte, indent="    "),
            "    i32.eqz",
            f"    br_if $brk_ls_{tag}",
            f"    local.get {start}",
            "    i32.const 1",
            "    i32.add",
            f"    local.set {start}",
            f"    br $lp_ls_{tag}",
            "  end",
            "end",
            f"block $brk_ts_{tag}",
            f"  loop $lp_ts_{tag}",
            f"    local.get {end}",
            f"    local.get {start}",
            "    i32.le_u",
            f"    br_if $brk_ts_{tag}",
            f"    local.get {ptr}",
            f"    local.get {end}",
            "    i32.add",
            "    i32.const 1",
            "    i32.sub",
            "    i32.load8_u offset=0",
            f"    local.set {byte}",
            *emit_is_ascii_whitespace(byte, indent="    "),
            "    i32.eqz",
            f"    br_if $brk_ts_{tag}",
            f"    local.get {end}",
            "    i32.const 1",
            "    i32.sub",
            f"    local.set {end}",
            f"    br $lp_ts_{tag}",
            "  end",
            "end",
        ]
        return ins

    def _emit_result(
        self, status: int, ok_store: list[str], messages: dict[int, str],
    ) -> list[str]:
        """The ``Result`` for ``status``: ``Ok`` with the value
        ``ok_store`` writes into the 16-byte cell at ``out`` (it is given
        the pointer on the stack and stores through it), else ``Err`` of
        the message the status names.  Leaves the pointer on the stack."""
        # It allocates and roots here, so it declares the allocator here
        # (`$gc_sp` exists only in a module that sets this), whatever its
        # callers have set.
        self.needs_alloc = True
        out = self.alloc_local("i32")
        msg_ptr = self.alloc_local("i32")
        msg_len = self.alloc_local("i32")
        ins = [
            f"local.get {status}",
            "i32.eqz",
            "if",
            "  i32.const 16",
            "  call $alloc",
            f"  local.tee {out}",
            "  i32.const 0",
            "  i32.store",            # tag = 0 (Ok)
            *["  " + i for i in gc_shadow_push(out)],
            f"  local.get {out}",
            *["  " + i for i in ok_store],
            "else",
        ]
        # The message: the last status's, unless an earlier one matches.
        codes = sorted(messages)
        last_off, last_len = self.string_pool.intern(messages[codes[-1]])
        ins += [f"  i32.const {last_off}", f"  local.set {msg_ptr}",
                f"  i32.const {last_len}", f"  local.set {msg_len}"]
        for code in codes[:-1]:
            off, length = self.string_pool.intern(messages[code])
            ins += [
                f"  local.get {status}",
                f"  i32.const {code}",
                "  i32.eq",
                "  if",
                f"    i32.const {off}",
                f"    local.set {msg_ptr}",
                f"    i32.const {length}",
                f"    local.set {msg_len}",
                "  end",
            ]
        ins += [
            "  i32.const 16",
            "  call $alloc",
            f"  local.tee {out}",
            "  i32.const 1",
            "  i32.store",            # tag = 1 (Err)
            *["  " + i for i in gc_shadow_push(out)],
            f"  local.get {out}",
            f"  local.get {msg_ptr}",
            "  i32.store offset=4",   # string ptr
            f"  local.get {out}",
            f"  local.get {msg_len}",
            "  i32.store offset=8",   # string len
            "end",
            f"local.get {out}",
        ]
        return ins

    def _translate_parse_integer(
        self, arg: ast.Expr, env: WasmSlotEnv, *, nat: bool,
    ) -> list[str] | None:
        """``parse_nat`` (``nat``) or ``parse_int``: ``[+-]? digit+``
        between whitespace.

        Returns an ADT heap object:
          Ok(Nat|Int): [tag=0 : i32] [pad 4] [value : i64]   (16 bytes)
          Err(String): [tag=1 : i32] [ptr : i32] [len : i32]  (16 bytes)

        The text is held to the grammar before its value to the type: a
        stripped text that is empty or a sign alone is ``"empty string"``,
        any other text outside the grammar ``"invalid digit"``; then, for
        ``parse_nat``, a ``-`` before a numeral that is not zero is
        ``"invalid digit"``, and a numeral outside the type ``"out of
        range"``.  The digits accumulate with a check before each, so the
        accumulator never wraps: past the bound it stops, and the digits
        after are still read.  ``parse_nat`` accumulates upwards to
        ``2^63 - 1``; ``parse_int`` downwards to ``-2^63``, which holds the
        magnitude of every `Int`, and negates at the end.
        """
        arg_instrs = self.translate_expr(arg, env)
        if arg_instrs is None:
            return None

        self.needs_alloc = True
        tag = "pn" if nat else "pi"

        ptr = self.alloc_local("i32")
        end = self.alloc_local("i32")
        idx = self.alloc_local("i32")
        result = self.alloc_local("i64")
        byte = self.alloc_local("i32")
        is_neg = self.alloc_local("i32")
        digit = self.alloc_local("i64")
        too_big = self.alloc_local("i32")
        status = self.alloc_local("i32")

        ins: list[str] = []
        ins.extend(arg_instrs)
        ins.append(f"local.set {end}")
        ins.append(f"local.set {ptr}")
        for local, kind in ((result, "i64"), (idx, "i32"), (is_neg, "i32"),
                            (too_big, "i32"), (status, "i32")):
            ins.append(f"{kind}.const 0")
            ins.append(f"local.set {local}")

        ins.append(f"block $done_{tag}")
        ins.extend(self._emit_strip(ptr, idx, end, byte, tag))

        # An empty text, or a sign alone: "empty string".
        empty_check = [
            f"local.get {idx}",
            f"local.get {end}",
            "i32.eq",
            "if",
            f"  i32.const {_EMPTY}",
            f"  local.set {status}",
            f"  br $done_{tag}",
            "end",
        ]
        ins.extend(empty_check)
        # [+-]?
        ins += [
            f"local.get {ptr}",
            f"local.get {idx}",
            "i32.add",
            "i32.load8_u offset=0",
            f"local.set {byte}",
            f"local.get {byte}",
            "i32.const 45",
            "i32.eq",
            f"local.get {byte}",
            "i32.const 43",
            "i32.eq",
            "i32.or",
            "if",
            f"  local.get {byte}",
            "  i32.const 45",
            "  i32.eq",
            f"  local.set {is_neg}",
            f"  local.get {idx}",
            "  i32.const 1",
            "  i32.add",
            f"  local.set {idx}",
            "end",
        ]
        ins.extend(empty_check)

        # digit+, accumulated with a check before each digit.
        if nat:
            # Refused where it would pass 2^63 - 1 = 10 * q + 7.
            q, last = (2 ** 63 - 1) // 10, (2 ** 63 - 1) % 10
            past, cmp, step = "i64.gt_s", "i64.gt_s", "i64.add"
        else:
            # Accumulated negatively; refused where it would pass
            # -2^63 = 10 * q - 8.
            q, last = -((2 ** 63) // 10), (2 ** 63) % 10
            past, cmp, step = "i64.lt_s", "i64.gt_s", "i64.sub"
        ins += [
            f"block $brk_{tag}",
            f"  loop $lp_{tag}",
            f"    local.get {idx}",
            f"    local.get {end}",
            "    i32.ge_u",
            f"    br_if $brk_{tag}",
            f"    local.get {ptr}",
            f"    local.get {idx}",
            "    i32.add",
            "    i32.load8_u offset=0",
            "    i32.const 48",
            "    i32.sub",
            f"    local.tee {byte}",
            "    i32.const 10",
            "    i32.ge_u",
            "    if",
            f"      i32.const {_INVALID}",
            f"      local.set {status}",
            f"      br $done_{tag}",
            "    end",
            f"    local.get {byte}",
            "    i64.extend_i32_u",
            f"    local.set {digit}",
            f"    local.get {too_big}",
            f"    local.get {result}",
            f"    i64.const {q}",
            f"    {past}",
            "    i32.or",
            f"    local.get {result}",
            f"    i64.const {q}",
            "    i64.eq",
            f"    local.get {digit}",
            f"    i64.const {last}",
            f"    {cmp}",
            "    i32.and",
            "    i32.or",
            "    if",
            "      i32.const 1",
            f"      local.set {too_big}",
            "    else",
            f"      local.get {result}",
            "      i64.const 10",
            "      i64.mul",
            f"      local.get {digit}",
            f"      {step}",
            f"      local.set {result}",
            "    end",
            f"    local.get {idx}",
            "    i32.const 1",
            "    i32.add",
            f"    local.set {idx}",
            f"    br $lp_{tag}",
            "  end",
            "end",
        ]

        # The value to the type.
        if nat:
            ins += [
                # A `-` before a numeral that is not zero.
                f"local.get {is_neg}",
                f"local.get {too_big}",
                f"local.get {result}",
                "i64.const 0",
                "i64.ne",
                "i32.or",
                "i32.and",
                "if",
                f"  i32.const {_INVALID}",
                f"  local.set {status}",
                f"  br $done_{tag}",
                "end",
            ]
        else:
            # The magnitude of -2^63 is no `Int`.
            ins += [
                f"local.get {is_neg}",
                "i32.eqz",
                f"local.get {result}",
                f"i64.const {-(2 ** 63)}",
                "i64.eq",
                "i32.and",
                "if",
                "  i32.const 1",
                f"  local.set {too_big}",
                "end",
            ]
        ins += [
            f"local.get {too_big}",
            "if",
            f"  i32.const {_RANGE}",
            f"  local.set {status}",
            f"  br $done_{tag}",
            "end",
        ]
        if not nat:
            ins += [
                f"local.get {is_neg}",
                "i32.eqz",
                "if",
                "  i64.const 0",
                f"  local.get {result}",
                "  i64.sub",
                f"  local.set {result}",
                "end",
            ]
        ins.append("end")  # block $done

        ins.extend(self._emit_result(
            status,
            [f"local.get {result}", "i64.store offset=8"],
            {_EMPTY: "empty string", _INVALID: "invalid digit",
             _RANGE: "out of range"},
        ))
        return ins

    def _translate_parse_bool(
        self, arg: ast.Expr, env: WasmSlotEnv,
    ) -> list[str] | None:
        """Translate parse_bool(s) → Result<Bool, String> (i32 pointer).

        Accepts only strict lowercase "true" or "false" between
        whitespace.  Returns Ok(1) for true, Ok(0) for false, or
        Err("expected true or false") otherwise.

        ADT layout (16 bytes):
          Ok(Bool):    [tag=0 : i32] [value : i32] [pad 8]
          Err(String): [tag=1 : i32] [ptr : i32]   [len : i32]
        """
        arg_instrs = self.translate_expr(arg, env)
        if arg_instrs is None:
            return None

        self.needs_alloc = True

        ptr = self.alloc_local("i32")
        slen = self.alloc_local("i32")
        start = self.alloc_local("i32")
        end = self.alloc_local("i32")
        content_len = self.alloc_local("i32")
        byte = self.alloc_local("i32")
        out = self.alloc_local("i32")

        err_off, err_len = self.string_pool.intern("expected true or false")

        ins: list[str] = []

        # Evaluate string → (ptr, len)
        ins.extend(arg_instrs)
        ins.append(f"local.set {slen}")
        ins.append(f"local.set {ptr}")

        ins.append("i32.const 0")
        ins.append(f"local.set {start}")
        ins.append(f"local.get {slen}")
        ins.append(f"local.set {end}")
        ins.extend(self._emit_strip(ptr, start, end, byte, "pb"))

        # content_len = end - start
        ins.append(f"local.get {end}")
        ins.append(f"local.get {start}")
        ins.append("i32.sub")
        ins.append(f"local.set {content_len}")

        ins.append("block $done_pb")
        ins.append("block $err_pb")

        for word, value in (("true", 1), ("false", 0)):
            ins.append(f"local.get {content_len}")
            ins.append(f"i32.const {len(word)}")
            ins.append("i32.eq")
            ins.append("if")
            for i, ch in enumerate(word):
                ins.append(f"  local.get {ptr}")
                ins.append(f"  local.get {start}")
                ins.append("  i32.add")
                ins.append(f"  i32.load8_u offset={i}")
                ins.append(f"  i32.const {ord(ch)}")
                ins.append("  i32.eq")
                if i:
                    ins.append("  i32.and")
            ins.append("  if")
            ins.append("    i32.const 16")
            ins.append("    call $alloc")
            ins.append(f"    local.tee {out}")
            ins.append("    i32.const 0")
            ins.append("    i32.store")          # tag = 0 (Ok)
            ins.extend(["    " + i for i in gc_shadow_push(out)])
            ins.append(f"    local.get {out}")
            ins.append(f"    i32.const {value}")
            ins.append("    i32.store offset=4")  # Bool
            ins.append("    br $done_pb")
            ins.append("  end")
            ins.append("end")

        # -- Fall through to Err ------------------------------------------
        ins.append("br $err_pb")

        ins.append("end")  # block $err_pb

        # -- Err path: allocate 16 bytes, tag=1, String at offsets 4,8 ----
        ins.append("i32.const 16")
        ins.append("call $alloc")
        ins.append(f"local.tee {out}")
        ins.append("i32.const 1")
        ins.append("i32.store")           # tag = 1 (Err)
        ins.extend(gc_shadow_push(out))
        ins.append(f"local.get {out}")
        ins.append(f"i32.const {err_off}")
        ins.append("i32.store offset=4")  # string ptr
        ins.append(f"local.get {out}")
        ins.append(f"i32.const {err_len}")
        ins.append("i32.store offset=8")  # string len

        ins.append("end")  # block $done_pb

        ins.append(f"local.get {out}")
        return ins

    def _translate_parse_float64(
        self, arg: ast.Expr, env: WasmSlotEnv,
    ) -> list[str] | None:
        """Translate parse_float64(s) → Result<Float64, String> (i32 ptr).

        A call of the module's one generated
        :data:`vera.wasm.float_parse.ENTRY`, which reads the grammar and
        returns a status and the `Float64` nearest the decimal (spec
        §9.6.15, #1869); see :mod:`vera.wasm.float_parse`.

        ADT layout (16 bytes):
          Ok(Float64): [tag=0 : i32] [pad 4] [value : f64]
          Err(String): [tag=1 : i32] [ptr : i32] [len : i32]
        """
        arg_instrs = self.translate_expr(arg, env)
        if arg_instrs is None:
            return None

        self.needs_alloc = True
        self._show_hash_helpers.update(
            float_parse.helpers(float_parse.scratch(self.string_pool)))

        status = self.alloc_local("i32")
        value = self.alloc_local("f64")

        ins: list[str] = [
            *arg_instrs,
            f"call {float_parse.ENTRY}",
            f"local.set {value}",
            f"local.set {status}",
        ]
        ins.extend(self._emit_result(
            status,
            [f"local.get {value}", "f64.store offset=8"],
            {float_parse.EMPTY: "empty string",
             float_parse.INVALID: "invalid character",
             float_parse.OUT_OF_RANGE: "out of range"},
        ))
        return ins
