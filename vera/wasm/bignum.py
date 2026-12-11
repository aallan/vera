"""Exact non-negative integers for the generated `Float64` functions: the
arithmetic `float_to_string` prints by and `parse_float64` reads by (spec
§9.6.11 and §9.6.15, #1978, #1869).

A number is 40 little-endian 32-bit limbs, 1280 bits, at a pointer the
caller owns; every routine works in place on numbers of that one width, and
none allocates, divides or traps.  The widest number either caller holds is
below 1210 bits (the bounds are stated where each caller builds its numbers).
"""

from __future__ import annotations

#: Sets the number at ``$p`` to the 64-bit ``$v``: every limb cleared,
#: then the low two written.
_BN_SET = """\
  (func $vera_bn_set (param $p i32) (param $v i64)
    (local $i i32)
    i32.const 0
    local.set $i
    block $done
      loop $next
        local.get $i
        i32.const 160
        i32.ge_u
        br_if $done
        local.get $p
        local.get $i
        i32.add
        i32.const 0
        i32.store
        local.get $i
        i32.const 4
        i32.add
        local.set $i
        br $next
      end
    end
    local.get $p
    local.get $v
    i64.store
  )"""

#: Shifts the number at ``$p`` left by ``$n`` bits, in place: each limb,
#: highest first, is taken from the two limbs ``$n / 32`` and one more below
#: it, which no earlier step has written.
_BN_SHL = """\
  (func $vera_bn_shl (param $p i32) (param $n i32)
    (local $w i32) (local $s i32) (local $i i32) (local $j i32)
    (local $hi i64) (local $lo i64)
    local.get $n
    i32.const 5
    i32.shr_u
    local.set $w
    local.get $n
    i32.const 31
    i32.and
    local.set $s
    i32.const 39
    local.set $i
    block $done
      loop $next
        local.get $i
        i32.const 0
        i32.lt_s
        br_if $done
        local.get $i
        local.get $w
        i32.sub
        local.set $j
        i64.const 0
        local.set $hi
        i64.const 0
        local.set $lo
        local.get $j
        i32.const 0
        i32.ge_s
        if
          local.get $p
          local.get $j
          i32.const 2
          i32.shl
          i32.add
          i64.load32_u
          local.set $hi
        end
        local.get $j
        i32.const 1
        i32.ge_s
        if
          local.get $p
          local.get $j
          i32.const 1
          i32.sub
          i32.const 2
          i32.shl
          i32.add
          i64.load32_u
          local.set $lo
        end
        local.get $p
        local.get $i
        i32.const 2
        i32.shl
        i32.add
        local.get $hi
        i64.const 32
        i64.shl
        local.get $lo
        i64.or
        i32.const 32
        local.get $s
        i32.sub
        i64.extend_i32_u
        i64.shr_u
        i64.store32
        local.get $i
        i32.const 1
        i32.sub
        local.set $i
        br $next
      end
    end
  )"""

#: Multiplies the number at ``$p`` by ``$m`` (below 2^32), in place.
_BN_MUL = """\
  (func $vera_bn_mul (param $p i32) (param $m i64)
    (local $i i32) (local $a i32) (local $t i64)
    i64.const 0
    local.set $t
    i32.const 0
    local.set $i
    block $done
      loop $next
        local.get $i
        i32.const 160
        i32.ge_u
        br_if $done
        local.get $p
        local.get $i
        i32.add
        local.set $a
        local.get $a
        i64.load32_u
        local.get $m
        i64.mul
        local.get $t
        i64.const 32
        i64.shr_u
        i64.add
        local.set $t
        local.get $a
        local.get $t
        i64.store32
        local.get $i
        i32.const 4
        i32.add
        local.set $i
        br $next
      end
    end
  )"""

#: Multiplies the number at ``$p`` by 10^``$k``, nine digits at a time.
_BN_MUL_POW10 = """\
  (func $vera_bn_mul_pow10 (param $p i32) (param $k i32)
    (local $m i64)
    block $done
      loop $next
        local.get $k
        i32.const 9
        i32.lt_s
        br_if $done
        local.get $p
        i64.const 1000000000
        call $vera_bn_mul
        local.get $k
        i32.const 9
        i32.sub
        local.set $k
        br $next
      end
    end
    i64.const 1
    local.set $m
    block $done2
      loop $next2
        local.get $k
        i32.const 0
        i32.le_s
        br_if $done2
        local.get $m
        i64.const 10
        i64.mul
        local.set $m
        local.get $k
        i32.const 1
        i32.sub
        local.set $k
        br $next2
      end
    end
    local.get $p
    local.get $m
    call $vera_bn_mul
  )"""

#: ``$d = $a + $b``; ``$d`` may be ``$a``.
_BN_ADD = """\
  (func $vera_bn_add (param $d i32) (param $a i32) (param $b i32)
    (local $i i32) (local $t i64)
    i64.const 0
    local.set $t
    i32.const 0
    local.set $i
    block $done
      loop $next
        local.get $i
        i32.const 160
        i32.ge_u
        br_if $done
        local.get $a
        local.get $i
        i32.add
        i64.load32_u
        local.get $b
        local.get $i
        i32.add
        i64.load32_u
        i64.add
        local.get $t
        i64.const 32
        i64.shr_u
        i64.add
        local.set $t
        local.get $d
        local.get $i
        i32.add
        local.get $t
        i64.store32
        local.get $i
        i32.const 4
        i32.add
        local.set $i
        br $next
      end
    end
  )"""

#: ``$d = $a - $b`` where ``$a >= $b``; ``$d`` may be ``$a``.
_BN_SUB = """\
  (func $vera_bn_sub (param $d i32) (param $a i32) (param $b i32)
    (local $i i32) (local $t i64) (local $borrow i64)
    i64.const 0
    local.set $borrow
    i32.const 0
    local.set $i
    block $done
      loop $next
        local.get $i
        i32.const 160
        i32.ge_u
        br_if $done
        local.get $a
        local.get $i
        i32.add
        i64.load32_u
        local.get $b
        local.get $i
        i32.add
        i64.load32_u
        i64.sub
        local.get $borrow
        i64.sub
        local.set $t
        local.get $d
        local.get $i
        i32.add
        local.get $t
        i64.store32
        local.get $t
        i64.const 0
        i64.lt_s
        i64.extend_i32_u
        local.set $borrow
        local.get $i
        i32.const 4
        i32.add
        local.set $i
        br $next
      end
    end
  )"""

#: -1, 0 or 1 as ``$a`` is below, equal to or above ``$b``.
_BN_CMP = """\
  (func $vera_bn_cmp (param $a i32) (param $b i32) (result i32)
    (local $i i32) (local $x i32) (local $y i32)
    i32.const 156
    local.set $i
    block $done
      loop $next
        local.get $i
        i32.const 0
        i32.lt_s
        br_if $done
        local.get $a
        local.get $i
        i32.add
        i32.load
        local.set $x
        local.get $b
        local.get $i
        i32.add
        i32.load
        local.set $y
        local.get $x
        local.get $y
        i32.ne
        if
          i32.const 1
          i32.const -1
          local.get $x
          local.get $y
          i32.gt_u
          select
          return
        end
        local.get $i
        i32.const 4
        i32.sub
        local.set $i
        br $next
      end
    end
    i32.const 0
  )"""

#: The number of bits of the number at ``$p``: 0 for zero, else one more
#: than the place of its highest set bit.
_BN_BITLEN = """\
  (func $vera_bn_bitlen (param $p i32) (result i32)
    (local $i i32) (local $x i32)
    i32.const 39
    local.set $i
    block $done
      loop $next
        local.get $i
        i32.const 0
        i32.lt_s
        br_if $done
        local.get $p
        local.get $i
        i32.const 2
        i32.shl
        i32.add
        i32.load
        local.set $x
        local.get $x
        if
          local.get $i
          i32.const 5
          i32.shl
          i32.const 32
          i32.add
          local.get $x
          i32.clz
          i32.sub
          return
        end
        local.get $i
        i32.const 1
        i32.sub
        local.set $i
        br $next
      end
    end
    i32.const 0
  )"""

#: The arithmetic both callers use, by name.
HELPERS: dict[str, str] = {
    "$vera_bn_add": _BN_ADD,
    "$vera_bn_cmp": _BN_CMP,
    "$vera_bn_mul": _BN_MUL,
    "$vera_bn_mul_pow10": _BN_MUL_POW10,
    "$vera_bn_set": _BN_SET,
    "$vera_bn_shl": _BN_SHL,
    "$vera_bn_sub": _BN_SUB,
}

#: The bit length, which `parse_float64` alone uses (to scale its quotient).
BITLEN: dict[str, str] = {"$vera_bn_bitlen": _BN_BITLEN}
