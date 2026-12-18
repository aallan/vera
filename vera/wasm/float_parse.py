"""The generated function `parse_float64` calls (spec §9.6.15, #1869).

It reads the grammar ``-? digit+ ("." digit+)? ([eE] [+-]? digit+)?``
between the whitespace `string_is_whitespace` tests, and answers the `Float64`
nearest the exact value of the decimal, rounded once, a tie to the even
significand.  A decimal whose nearest `Float64` is not finite is out of
range; one that rounds to zero is a zero with the decimal's sign.

The value is ``0.d1 d2 ... dn * 10^K`` with ``d1`` the first non-zero digit
(the digits are read from the text where they lie, the point skipped).  It
is found in two steps over the exact integers of :mod:`vera.wasm.bignum`,
the arithmetic `float_to_string` prints by:

1. A candidate no greater than the value and less than two units in the
   last place below it: the first nineteen digits ``T`` (or all of them),
   whose value ``T * 10^(K - p)`` is within ``10^-18`` of the whole, divided
   exactly to a 64-bit quotient, then cut to the double's grid.
2. The correction: the midpoint ``h`` between the candidate and the double
   above it, ``(2m + 1) * 2^(e - 1)``, is compared with the decimal digit by
   digit, ``h / 10^K``'s digits made as the printer makes its own (multiply
   by ten, subtract the divisor); above ``h``, or at it with an odd
   candidate, the candidate steps up, at most twice.  ``h`` has at most 767
   significant digits, so the comparison ends within that many steps however
   long the text is, and the digits past it are only scanned for one that is
   not zero.  A step past the largest double is out of range.

Before step 1 the exponent ``K`` settles the extremes alone: from ``310``
the value is at least ``10^309``, past every double; to ``-324`` it is below
``10^-324``, under half the smallest subnormal, and rounds to zero.  Between
them every number either step holds is below 1210 bits: the quotient's
dividend is at most ``2^63 * 10^342`` and the midpoint's numerator at most
``2^54 * 10^323``.  The exponent's digits saturate past ``10^14``, far beyond
both cuts, so no exponent wraps.

The working memory is two numbers in the data region, reserved once per
module (:func:`scratch`), not a heap block: nothing here allocates, so the
collector never runs during a read and the text needs no root beyond its
caller's, and no block of working memory is left on the heap for the
allocator, which reuses a free block whole, to hand to the 16-byte
``Result`` cell the caller keeps.  The reader calls nothing that can reach
itself, so one region serves every call.  Nothing here divides or can
trap.
"""

from __future__ import annotations

from vera.wasm import bignum
from vera.wasm.helpers import StringPool, emit_is_ascii_whitespace

#: The bytes of working memory: two numbers of :mod:`vera.wasm.bignum`'s
#: 160 bytes each.
SCRATCH_BYTES = 320

#: Whether a leading ``+`` is read (spec §9.6.15: it is not).  The one
#: switch for that rule: `tests/test_parsing_grammar_1869.py` holds its own
#: copy equal to this one.
ACCEPTS_PLUS = False

#: The name `parse_float64` calls: ``(param i32 i32) (result i32 f64)``, a
#: status (0 the value, 1 an empty text or a sign alone, 2 a text outside the
#: grammar, 3 out of range) and the value.
ENTRY = "$vera_parse_float64"

#: Status codes, as `ENTRY` returns them.
OK, EMPTY, INVALID, OUT_OF_RANGE = 0, 1, 2, 3

#: The index of the first byte at or after ``$i`` (and before ``$end``) that
#: is not an ASCII digit.
_SKIP_DIGITS = """\
  (func $vera_atof_skip (param $p i32) (param $i i32) (param $end i32) (result i32)
    block $done
      loop $next
        local.get $i
        local.get $end
        i32.ge_u
        br_if $done
        local.get $p
        local.get $i
        i32.add
        i32.load8_u
        i32.const 48
        i32.sub
        i32.const 10
        i32.ge_u
        br_if $done
        local.get $i
        i32.const 1
        i32.add
        local.set $i
        br $next
      end
    end
    local.get $i
  )"""

#: The sign of ``V - h``: ``V = 0.d1...dn * 10^$k``, its digits the bytes
#: from ``$fz`` to ``$me`` (the point skipped), and ``h`` the midpoint above
#: the positive double ``$bits``.  ``$sc`` is two numbers of working memory.
_CMP = """\
  (func $vera_atof_cmp (param $p i32) (param $fz i32) (param $me i32)
      (param $k i32) (param $bits i64) (param $sc i32) (result i32)
    (local $r i32) (local $s i32) (local $m i64) (local $e i32) (local $j i32)
    (local $b i32) (local $d i32)
    local.get $sc
    local.set $r
    local.get $sc
    i32.const 160
    i32.add
    local.set $s
    ;; the double is m * 2^e
    local.get $bits
    i64.const 52
    i64.shr_u
    i64.eqz
    if
      local.get $bits
      local.set $m
      i32.const -1074
      local.set $e
    else
      local.get $bits
      i64.const 4503599627370495
      i64.and
      i64.const 4503599627370496
      i64.or
      local.set $m
      local.get $bits
      i64.const 52
      i64.shr_u
      i32.wrap_i64
      i32.const 1075
      i32.sub
      local.set $e
    end
    ;; r / s = h / 10^k, h = (2m + 1) * 2^(e - 1)
    local.get $r
    local.get $m
    i64.const 1
    i64.shl
    i64.const 1
    i64.or
    call $vera_bn_set
    local.get $s
    i64.const 1
    call $vera_bn_set
    local.get $e
    i32.const 1
    i32.ge_s
    if
      local.get $r
      local.get $e
      i32.const 1
      i32.sub
      call $vera_bn_shl
    else
      local.get $s
      i32.const 1
      local.get $e
      i32.sub
      call $vera_bn_shl
    end
    local.get $k
    i32.const 0
    i32.ge_s
    if
      local.get $s
      local.get $k
      call $vera_bn_mul_pow10
    else
      local.get $r
      i32.const 0
      local.get $k
      i32.sub
      call $vera_bn_mul_pow10
    end
    ;; h >= 10^k > V
    local.get $r
    local.get $s
    call $vera_bn_cmp
    i32.const 0
    i32.ge_s
    if
      i32.const -1
      return
    end
    local.get $fz
    local.set $j
    block $done
      loop $next
        local.get $j
        local.get $me
        i32.ge_u
        br_if $done
        local.get $p
        local.get $j
        i32.add
        i32.load8_u
        local.set $b
        local.get $j
        i32.const 1
        i32.add
        local.set $j
        local.get $b
        i32.const 46
        i32.eq
        br_if $next
        ;; h's next digit
        local.get $r
        i64.const 10
        call $vera_bn_mul
        i32.const 0
        local.set $d
        block $q_done
          loop $q
            local.get $r
            local.get $s
            call $vera_bn_cmp
            i32.const 0
            i32.lt_s
            br_if $q_done
            local.get $r
            local.get $r
            local.get $s
            call $vera_bn_sub
            local.get $d
            i32.const 1
            i32.add
            local.set $d
            br $q
          end
        end
        local.get $b
        i32.const 48
        i32.sub
        local.get $d
        i32.ne
        if
          i32.const 1
          i32.const -1
          local.get $b
          i32.const 48
          i32.sub
          local.get $d
          i32.gt_u
          select
          return
        end
        ;; h ends here: V is above it if any later digit is not zero
        local.get $r
        call $vera_bn_bitlen
        i32.eqz
        if
          block $z_done
            loop $z
              local.get $j
              local.get $me
              i32.ge_u
              br_if $z_done
              local.get $p
              local.get $j
              i32.add
              i32.load8_u
              local.set $b
              local.get $b
              i32.const 48
              i32.ne
              local.get $b
              i32.const 46
              i32.ne
              i32.and
              if
                i32.const 1
                return
              end
              local.get $j
              i32.const 1
              i32.add
              local.set $j
              br $z
            end
          end
          i32.const 0
          return
        end
        br $next
      end
    end
    ;; V's digits end before h's
    i32.const -1
  )"""

_ENTRY_HEAD = """\
  (func $vera_parse_float64 (param $p i32) (param $n i32) (result i32 f64)
    (local $i i32) (local $end i32) (local $b i32) (local $neg i32)
    (local $is i32) (local $ie i32) (local $me i32) (local $es i32)
    (local $exp i64) (local $eneg i32) (local $fz i32) (local $k i64)
    (local $kk i32) (local $t i64) (local $cnt i32) (local $j i32)
    (local $q i32) (local $sc i32) (local $num i32) (local $den i32)
    (local $sh i32) (local $qv i64) (local $lz i32) (local $biased i32)
    (local $shift i32) (local $bits i64)
    ;; the whitespace at both ends
    block $l_done
      loop $l
        local.get $i
        local.get $n
        i32.ge_u
        br_if $l_done
        local.get $p
        local.get $i
        i32.add
        i32.load8_u
        call $vera_atof_ws
        i32.eqz
        br_if $l_done
        local.get $i
        i32.const 1
        i32.add
        local.set $i
        br $l
      end
    end
    local.get $n
    local.set $end
    block $r_done
      loop $r
        local.get $end
        local.get $i
        i32.le_u
        br_if $r_done
        local.get $p
        local.get $end
        i32.add
        i32.const 1
        i32.sub
        i32.load8_u
        call $vera_atof_ws
        i32.eqz
        br_if $r_done
        local.get $end
        i32.const 1
        i32.sub
        local.set $end
        br $r
      end
    end
    local.get $i
    local.get $end
    i32.eq
    if
      i32.const 1
      f64.const 0
      return
    end
    ;; the sign
    local.get $p
    local.get $i
    i32.add
    i32.load8_u
    local.set $b
    local.get $b
    i32.const 45
    i32.eq
    if
      i32.const 1
      local.set $neg
      local.get $i
      i32.const 1
      i32.add
      local.set $i
    end
"""

#: Read when `ACCEPTS_PLUS` is on.
_PLUS = """\
    local.get $b
    i32.const 43
    i32.eq
    if
      local.get $i
      i32.const 1
      i32.add
      local.set $i
    end
"""

_ENTRY_TAIL = """\
    local.get $i
    local.get $end
    i32.eq
    if
      i32.const 1
      f64.const 0
      return
    end
    ;; digit+
    local.get $i
    local.set $is
    local.get $p
    local.get $i
    local.get $end
    call $vera_atof_skip
    local.set $i
    local.get $i
    local.set $ie
    local.get $i
    local.set $me
    local.get $ie
    local.get $is
    i32.eq
    if
      i32.const 2
      f64.const 0
      return
    end
    ;; ("." digit+)?
    local.get $i
    local.get $end
    i32.lt_u
    if
      local.get $p
      local.get $i
      i32.add
      i32.load8_u
      i32.const 46
      i32.eq
      if
        local.get $p
        local.get $i
        i32.const 1
        i32.add
        local.tee $j
        local.get $end
        call $vera_atof_skip
        local.set $i
        local.get $i
        local.get $j
        i32.eq
        if
          i32.const 2
          f64.const 0
          return
        end
        local.get $i
        local.set $me
      end
    end
    ;; ([eE] [+-]? digit+)?, its digits saturating past 10^14
    local.get $i
    local.get $end
    i32.lt_u
    if
      local.get $p
      local.get $i
      i32.add
      i32.load8_u
      i32.const 32
      i32.or
      i32.const 101
      i32.eq
      if
        local.get $i
        i32.const 1
        i32.add
        local.set $i
        local.get $i
        local.get $end
        i32.lt_u
        if
          local.get $p
          local.get $i
          i32.add
          i32.load8_u
          local.set $b
          local.get $b
          i32.const 45
          i32.eq
          local.get $b
          i32.const 43
          i32.eq
          i32.or
          if
            local.get $b
            i32.const 45
            i32.eq
            local.set $eneg
            local.get $i
            i32.const 1
            i32.add
            local.set $i
          end
        end
        local.get $i
        local.set $es
        block $x_done
          loop $x
            local.get $i
            local.get $end
            i32.ge_u
            br_if $x_done
            local.get $p
            local.get $i
            i32.add
            i32.load8_u
            i32.const 48
            i32.sub
            local.tee $b
            i32.const 10
            i32.ge_u
            br_if $x_done
            local.get $exp
            i64.const 100000000000000
            i64.lt_s
            if
              local.get $exp
              i64.const 10
              i64.mul
              local.get $b
              i64.extend_i32_u
              i64.add
              local.set $exp
            end
            local.get $i
            i32.const 1
            i32.add
            local.set $i
            br $x
          end
        end
        local.get $i
        local.get $es
        i32.eq
        if
          i32.const 2
          f64.const 0
          return
        end
        local.get $eneg
        if
          i64.const 0
          local.get $exp
          i64.sub
          local.set $exp
        end
      end
    end
    ;; the whole text read
    local.get $i
    local.get $end
    i32.ne
    if
      i32.const 2
      f64.const 0
      return
    end
    ;; the first digit that is not zero
    local.get $is
    local.set $fz
    block $f_done
      loop $f
        local.get $fz
        local.get $me
        i32.ge_u
        br_if $f_done
        local.get $p
        local.get $fz
        i32.add
        i32.load8_u
        local.set $b
        local.get $b
        i32.const 48
        i32.ne
        local.get $b
        i32.const 46
        i32.ne
        i32.and
        br_if $f_done
        local.get $fz
        i32.const 1
        i32.add
        local.set $fz
        br $f
      end
    end
    ;; K: the integer digits from it, or minus the zeros after the point
    ;; before it; then the exponent
    local.get $ie
    i64.extend_i32_u
    local.get $fz
    i64.extend_i32_u
    i64.sub
    local.get $fz
    local.get $ie
    i32.gt_u
    i64.extend_i32_u
    i64.add
    local.get $exp
    i64.add
    local.set $k
    ;; every digit zero, or a value below 10^-324: a zero of the sign
    local.get $fz
    local.get $me
    i32.ge_u
    local.get $k
    i64.const -324
    i64.le_s
    i32.or
    if
      i32.const 0
      f64.const -0
      f64.const 0
      local.get $neg
      select
      return
    end
    ;; a value of 10^309 or more
    local.get $k
    i64.const 310
    i64.ge_s
    if
      i32.const 3
      f64.const 0
      return
    end
    local.get $k
    i32.wrap_i64
    local.set $kk
    ;; T: the first nineteen digits at most, cnt of them
    local.get $fz
    local.set $j
    block $t_done
      loop $t
        local.get $j
        local.get $me
        i32.ge_u
        local.get $cnt
        i32.const 19
        i32.ge_u
        i32.or
        br_if $t_done
        local.get $p
        local.get $j
        i32.add
        i32.load8_u
        local.set $b
        local.get $b
        i32.const 46
        i32.ne
        if
          local.get $t
          i64.const 10
          i64.mul
          local.get $b
          i32.const 48
          i32.sub
          i64.extend_i32_u
          i64.add
          local.set $t
          local.get $cnt
          i32.const 1
          i32.add
          local.set $cnt
        end
        local.get $j
        i32.const 1
        i32.add
        local.set $j
        br $t
      end
    end
    ;; num / den = T * 10^q exactly, then scaled by 2^sh so that the
    ;; quotient Q lies in [2^62, 2^64)
    local.get $kk
    local.get $cnt
    i32.sub
    local.set $q
    i32.const @SCRATCH@
    local.set $sc
    local.get $sc
    local.set $num
    local.get $sc
    i32.const 160
    i32.add
    local.set $den
    local.get $num
    local.get $t
    call $vera_bn_set
    local.get $den
    i64.const 1
    call $vera_bn_set
    local.get $q
    i32.const 0
    i32.ge_s
    if
      local.get $num
      local.get $q
      call $vera_bn_mul_pow10
    else
      local.get $den
      i32.const 0
      local.get $q
      i32.sub
      call $vera_bn_mul_pow10
    end
    i32.const 63
    local.get $num
    call $vera_bn_bitlen
    local.get $den
    call $vera_bn_bitlen
    i32.sub
    i32.sub
    local.set $sh
    local.get $sh
    i32.const 0
    i32.ge_s
    if
      local.get $num
      local.get $sh
      call $vera_bn_shl
    else
      local.get $den
      i32.const 0
      local.get $sh
      i32.sub
      call $vera_bn_shl
    end
    ;; Q = floor(num / den), a bit at a time against den * 2^63
    local.get $den
    i32.const 63
    call $vera_bn_shl
    i32.const 0
    local.set $j
    block $d_done
      loop $d
        local.get $j
        i32.const 64
        i32.ge_u
        br_if $d_done
        local.get $qv
        i64.const 1
        i64.shl
        local.set $qv
        local.get $num
        local.get $den
        call $vera_bn_cmp
        i32.const 0
        i32.ge_s
        if
          local.get $num
          local.get $num
          local.get $den
          call $vera_bn_sub
          local.get $qv
          i64.const 1
          i64.or
          local.set $qv
        end
        local.get $num
        i32.const 1
        call $vera_bn_shl
        local.get $j
        i32.const 1
        i32.add
        local.set $j
        br $d
      end
    end
    ;; the candidate: Q cut to the double's grid, its leading bit at
    ;; 2^(63 - sh - lz)
    local.get $qv
    i64.clz
    i32.wrap_i64
    local.set $lz
    local.get $qv
    local.get $lz
    i64.extend_i32_u
    i64.shl
    local.set $qv
    i32.const 1086
    local.get $sh
    i32.sub
    local.get $lz
    i32.sub
    local.set $biased
    local.get $biased
    i32.const 2047
    i32.ge_s
    if
      i32.const 3
      f64.const 0
      return
    end
    i32.const 11
    local.set $shift
    local.get $biased
    i32.const 1
    i32.lt_s
    if
      i32.const 12
      local.get $biased
      i32.sub
      local.set $shift
    end
    local.get $shift
    i32.const 64
    i32.lt_u
    if
      local.get $qv
      local.get $shift
      i64.extend_i32_u
      i64.shr_u
      local.set $bits
    end
    local.get $biased
    i32.const 1
    i32.ge_s
    if
      local.get $bits
      local.get $biased
      i32.const 1
      i32.sub
      i64.extend_i32_u
      i64.const 52
      i64.shl
      i64.add
      local.set $bits
    end
    ;; the correction: up while the value is above the midpoint, or at it
    ;; with an odd candidate
    block $c_done
      loop $c
        local.get $p
        local.get $fz
        local.get $me
        local.get $kk
        local.get $bits
        local.get $sc
        call $vera_atof_cmp
        local.tee $j
        i32.const 0
        i32.gt_s
        local.get $j
        i32.eqz
        local.get $bits
        i32.wrap_i64
        i32.const 1
        i32.and
        i32.and
        i32.or
        i32.eqz
        br_if $c_done
        local.get $bits
        i64.const 1
        i64.add
        local.tee $bits
        i64.const 9218868437227405312
        i64.eq
        if
          i32.const 3
          f64.const 0
          return
        end
        br $c
      end
    end
    i32.const 0
    local.get $bits
    local.get $neg
    i64.extend_i32_u
    i64.const 63
    i64.shl
    i64.or
    f64.reinterpret_i64
  )"""


def _whitespace_function() -> str:
    """The whitespace predicate, from the one emitter every whitespace
    test goes through (:func:`vera.wasm.helpers.emit_is_ascii_whitespace`)."""
    body = "\n".join(emit_is_ascii_whitespace("$b", indent="    "))
    return (
        "  (func $vera_atof_ws (param $b i32) (result i32)\n"
        f"{body}\n"
        "  )"
    )


def scratch(pool: StringPool) -> int:
    """The address of the reader's working memory in *pool*'s module: two
    numbers, 320 bytes, 8-aligned, reserved once in the data region."""
    base = pool.reserve_once(ENTRY, SCRATCH_BYTES + 7)
    return (base + 7) & -8


def helpers(scratch_at: int) -> dict[str, str]:
    """Every function `parse_float64` needs, by name; *scratch_at* is the
    working memory's address (:func:`scratch`)."""
    entry = _ENTRY_HEAD + (_PLUS if ACCEPTS_PLUS else "") + _ENTRY_TAIL
    entry = entry.replace("@SCRATCH@", str(scratch_at))
    return {
        **bignum.HELPERS,
        **bignum.BITLEN,
        "$vera_atof_ws": _whitespace_function(),
        "$vera_atof_skip": _SKIP_DIGITS,
        "$vera_atof_cmp": _CMP,
        ENTRY: entry,
    }
