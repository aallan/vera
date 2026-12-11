"""The text of a `Float64`: the generated functions `float_to_string` calls
(spec §9.6.11, #1978).

`float_to_string` prints the shortest decimal that reads back as the same
value, the digits nearest the value where more than one string of that
length reads back, and an exact tie between two of them to the even digit.
The digits are placed as ECMAScript's ``Number::toString`` places them
(the rule `json_stringify` writes a number by, §9.7.1), and a whole value
written without an exponent keeps ``.0``: ``42.0``, ``0.1``, ``1e+21``,
``1e-7``.  A zero prints ``0.0`` whatever its sign; NaN and the infinities
print ``nan``, ``inf`` and ``-inf``.

The digits come from Burger and Dybvig's free-format algorithm ("Printing
Floating-Point Numbers Quickly and Accurately", PLDI 1996) over exact
integers: four numbers (the scaled value ``r`` over ``s``, and the two
half-gaps to the neighbouring doubles ``m+`` and ``m-``) held as 40
little-endian 32-bit limbs each, 1280 bits, where the largest any double
needs is 1082 bits.  The arithmetic is exact, so the result is the same on
every host that runs the module, and no instruction here can trap: the
scratch space and the text are each one ``$alloc``, the digit and exponent
extraction subtracts powers of ten rather than dividing, and the one
float-to-integer conversion (the estimate of the decimal exponent, a
magnitude below 400) saturates.

The functions are emitted once per module that renders a `Float64`, as the
generated helpers are (:data:`HELPERS`, merged through
``WasmContext._show_hash_helpers``).
"""

from __future__ import annotations

import math

from vera.wasm.json_serde import format_json_number

#: The name `float_to_string` calls: ``(param f64) (result i32 i32)``.
ENTRY = "$vera_float_to_string"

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

#: Writes the ASCII byte ``$c`` at ``$buf + $at``.
_PUT = """\
  (func $vera_ftoa_put (param $buf i32) (param $at i32) (param $c i32)
    local.get $buf
    local.get $at
    i32.add
    local.get $c
    i32.store8
  )"""

#: The entry: the value's digits (``$digs``, ``$nd`` of them, the decimal
#: point ``$k`` places after the first), then its text.
#:
#: ``$ok`` is whether the boundaries themselves read back as the value: a
#: correctly rounded reading takes a tie to the even significand.  ``$uneq``
#: is a power of two above the smallest normal, whose lower neighbour is
#: half as far away as its upper one.  The estimate of ``$k`` is from the
#: binary exponent and never above it; the loop after it raises it to the
#: exact one.
_ENTRY = """\
  (func $vera_float_to_string (param $x f64) (result i32 i32)
    (local $buf i32) (local $len i32) (local $sgn i32) (local $kind i32)
    (local $bits i64) (local $be i32) (local $frac i64) (local $f i64)
    (local $e i32) (local $ok i32) (local $uneq i32) (local $sc i32)
    (local $r i32) (local $s i32) (local $mp i32) (local $mm i32)
    (local $t i32) (local $k i32) (local $digs i64) (local $nd i32)
    (local $d i32) (local $c i32) (local $lo i32) (local $hi i32)
    (local $i i32) (local $pw i64) (local $base i32) (local $split i32)
    (local $ex i32) (local $at i32)
    ;; kind: 0 a finite non-zero value, 1 nan, 2 an infinity, 3 a zero
    i32.const 0
    local.set $kind
    local.get $x
    f64.const 0
    f64.lt
    local.set $sgn
    local.get $x
    local.get $x
    f64.ne
    if
      i32.const 1
      local.set $kind
      i32.const 0
      local.set $sgn
    else
      local.get $x
      f64.abs
      f64.const inf
      f64.eq
      if
        i32.const 2
        local.set $kind
      else
        local.get $x
        f64.const 0
        f64.eq
        if
          i32.const 3
          local.set $kind
        end
      end
    end
    local.get $kind
    i32.eqz
    if
      local.get $x
      f64.abs
      i64.reinterpret_f64
      local.set $bits
      local.get $bits
      i64.const 52
      i64.shr_u
      i32.wrap_i64
      local.set $be
      local.get $bits
      i64.const 4503599627370495
      i64.and
      local.set $frac
      local.get $be
      i32.eqz
      if
        local.get $frac
        local.set $f
        i32.const -1074
        local.set $e
      else
        local.get $frac
        i64.const 4503599627370496
        i64.or
        local.set $f
        local.get $be
        i32.const 1075
        i32.sub
        local.set $e
      end
      local.get $f
      i64.const 1
      i64.and
      i64.eqz
      local.set $ok
      local.get $frac
      i64.eqz
      local.get $be
      i32.const 1
      i32.gt_u
      i32.and
      local.set $uneq
      i32.const 800
      call $alloc
      local.set $sc
      local.get $sc
      local.set $r
      local.get $sc
      i32.const 160
      i32.add
      local.set $s
      local.get $sc
      i32.const 320
      i32.add
      local.set $mp
      local.get $sc
      i32.const 480
      i32.add
      local.set $mm
      local.get $sc
      i32.const 640
      i32.add
      local.set $t
      ;; r / s is the value; m+ / s and m- / s the half-gaps, all over 2
      local.get $r
      local.get $f
      call $vera_bn_set
      local.get $mp
      i64.const 1
      call $vera_bn_set
      local.get $mm
      i64.const 1
      call $vera_bn_set
      local.get $e
      i32.const 0
      i32.ge_s
      if
        local.get $r
        local.get $e
        i32.const 1
        i32.add
        local.get $uneq
        i32.add
        call $vera_bn_shl
        local.get $s
        i64.const 2
        local.get $uneq
        i64.extend_i32_u
        i64.shl
        call $vera_bn_set
        local.get $mp
        local.get $e
        local.get $uneq
        i32.add
        call $vera_bn_shl
        local.get $mm
        local.get $e
        call $vera_bn_shl
      else
        local.get $r
        i32.const 1
        local.get $uneq
        i32.add
        call $vera_bn_shl
        local.get $s
        i64.const 1
        call $vera_bn_set
        local.get $s
        i32.const 1
        local.get $uneq
        i32.add
        local.get $e
        i32.sub
        call $vera_bn_shl
        local.get $mp
        local.get $uneq
        call $vera_bn_shl
      end
      ;; k <= ceil(log10(value)): from the exponent of the leading bit
      local.get $e
      i32.const 63
      local.get $f
      i64.clz
      i32.wrap_i64
      i32.sub
      i32.add
      f64.convert_i32_s
      f64.const 0.30102999566398114
      f64.mul
      f64.const 1e-10
      f64.sub
      f64.ceil
      i32.trunc_sat_f64_s
      local.set $k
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
        local.get $mp
        i32.const 0
        local.get $k
        i32.sub
        call $vera_bn_mul_pow10
        local.get $mm
        i32.const 0
        local.get $k
        i32.sub
        call $vera_bn_mul_pow10
      end
      ;; raise k while the upper boundary reaches 10^k
      block $fixed
        loop $fix
          local.get $t
          local.get $r
          local.get $mp
          call $vera_bn_add
          local.get $t
          local.get $s
          call $vera_bn_cmp
          local.set $c
          local.get $c
          i32.const 0
          i32.gt_s
          local.get $c
          i32.eqz
          local.get $ok
          i32.and
          i32.or
          i32.eqz
          br_if $fixed
          local.get $s
          i64.const 10
          call $vera_bn_mul
          local.get $k
          i32.const 1
          i32.add
          local.set $k
          br $fix
        end
      end
      ;; generate: a digit at a time until one ends the shortest string
      i64.const 0
      local.set $digs
      i32.const 0
      local.set $nd
      block $gen_done
        loop $gen
          local.get $r
          i64.const 10
          call $vera_bn_mul
          local.get $mp
          i64.const 10
          call $vera_bn_mul
          local.get $mm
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
          ;; lo: the string ending here reads back (r below m-)
          local.get $r
          local.get $mm
          call $vera_bn_cmp
          local.set $c
          local.get $c
          i32.const 0
          i32.lt_s
          local.get $c
          i32.eqz
          local.get $ok
          i32.and
          i32.or
          local.set $lo
          ;; hi: the string with its last digit raised reads back
          local.get $t
          local.get $r
          local.get $mp
          call $vera_bn_add
          local.get $t
          local.get $s
          call $vera_bn_cmp
          local.set $c
          local.get $c
          i32.const 0
          i32.gt_s
          local.get $c
          i32.eqz
          local.get $ok
          i32.and
          i32.or
          local.set $hi
          local.get $lo
          local.get $hi
          i32.or
          if
            local.get $lo
            local.get $hi
            i32.and
            if
              ;; both read back: the nearer, a tie to the even digit
              local.get $t
              local.get $r
              local.get $r
              call $vera_bn_add
              local.get $t
              local.get $s
              call $vera_bn_cmp
              local.set $c
              local.get $c
              i32.const 0
              i32.gt_s
              local.get $c
              i32.eqz
              local.get $d
              i32.const 1
              i32.and
              i32.and
              i32.or
              local.get $d
              i32.add
              local.set $d
            else
              local.get $d
              local.get $hi
              i32.add
              local.set $d
            end
          end
          local.get $digs
          i64.const 10
          i64.mul
          local.get $d
          i64.extend_i32_u
          i64.add
          local.set $digs
          local.get $nd
          i32.const 1
          i32.add
          local.set $nd
          local.get $lo
          local.get $hi
          i32.or
          br_if $gen_done
          br $gen
        end
      end
    end
    i32.const 32
    call $alloc
    local.set $buf
    local.get $kind
    i32.const 1
    i32.eq
    if
      local.get $buf
      i32.const 0
      i32.const 110
      call $vera_ftoa_put
      local.get $buf
      i32.const 1
      i32.const 97
      call $vera_ftoa_put
      local.get $buf
      i32.const 2
      i32.const 110
      call $vera_ftoa_put
      local.get $buf
      i32.const 3
      return
    end
    local.get $kind
    i32.const 3
    i32.eq
    if
      local.get $buf
      i32.const 0
      i32.const 48
      call $vera_ftoa_put
      local.get $buf
      i32.const 1
      i32.const 46
      call $vera_ftoa_put
      local.get $buf
      i32.const 2
      i32.const 48
      call $vera_ftoa_put
      local.get $buf
      i32.const 3
      return
    end
    local.get $sgn
    if
      local.get $buf
      i32.const 0
      i32.const 45
      call $vera_ftoa_put
    end
    local.get $kind
    i32.const 2
    i32.eq
    if
      local.get $buf
      local.get $sgn
      i32.const 105
      call $vera_ftoa_put
      local.get $buf
      local.get $sgn
      i32.const 1
      i32.add
      i32.const 110
      call $vera_ftoa_put
      local.get $buf
      local.get $sgn
      i32.const 2
      i32.add
      i32.const 102
      call $vera_ftoa_put
      local.get $buf
      local.get $sgn
      i32.const 3
      i32.add
      return
    end
    ;; where the digits go: digit i at base + i, one further from split on
    ;; (the decimal point between)
    local.get $sgn
    local.set $base
    local.get $nd
    local.set $split
    local.get $nd
    local.get $k
    i32.le_s
    local.get $k
    i32.const 21
    i32.le_s
    i32.and
    if
      ;; a whole value: the digits, k - nd zeros, ".0"
      local.get $nd
      local.set $i
      block $z_done
        loop $z
          local.get $i
          local.get $k
          i32.ge_s
          br_if $z_done
          local.get $buf
          local.get $sgn
          local.get $i
          i32.add
          i32.const 48
          call $vera_ftoa_put
          local.get $i
          i32.const 1
          i32.add
          local.set $i
          br $z
        end
      end
      local.get $buf
      local.get $sgn
      local.get $k
      i32.add
      i32.const 46
      call $vera_ftoa_put
      local.get $buf
      local.get $sgn
      local.get $k
      i32.add
      i32.const 1
      i32.add
      i32.const 48
      call $vera_ftoa_put
      local.get $sgn
      local.get $k
      i32.add
      i32.const 2
      i32.add
      local.set $len
    else
      local.get $k
      i32.const 0
      i32.gt_s
      local.get $k
      i32.const 21
      i32.le_s
      i32.and
      if
        ;; the point inside the digits
        local.get $k
        local.set $split
        local.get $buf
        local.get $sgn
        local.get $k
        i32.add
        i32.const 46
        call $vera_ftoa_put
        local.get $sgn
        local.get $nd
        i32.add
        i32.const 1
        i32.add
        local.set $len
      else
        local.get $k
        i32.const -6
        i32.gt_s
        local.get $k
        i32.const 0
        i32.le_s
        i32.and
        if
          ;; "0." and -k zeros before the digits
          local.get $buf
          local.get $sgn
          i32.const 48
          call $vera_ftoa_put
          local.get $buf
          local.get $sgn
          i32.const 1
          i32.add
          i32.const 46
          call $vera_ftoa_put
          i32.const 0
          local.set $i
          block $lz_done
            loop $lz
              local.get $i
              i32.const 0
              local.get $k
              i32.sub
              i32.ge_s
              br_if $lz_done
              local.get $buf
              local.get $sgn
              i32.const 2
              i32.add
              local.get $i
              i32.add
              i32.const 48
              call $vera_ftoa_put
              local.get $i
              i32.const 1
              i32.add
              local.set $i
              br $lz
            end
          end
          local.get $sgn
          i32.const 2
          i32.add
          local.get $k
          i32.sub
          local.set $base
          local.get $base
          local.get $nd
          i32.add
          local.set $len
        else
          ;; the exponent form: d[.ddd]e+x or d[.ddd]e-x
          i32.const 1
          local.set $split
          local.get $sgn
          local.get $nd
          i32.add
          local.set $at
          local.get $nd
          i32.const 1
          i32.gt_s
          if
            local.get $buf
            local.get $sgn
            i32.const 1
            i32.add
            i32.const 46
            call $vera_ftoa_put
            local.get $at
            i32.const 1
            i32.add
            local.set $at
          end
          local.get $buf
          local.get $at
          i32.const 101
          call $vera_ftoa_put
          local.get $k
          i32.const 1
          i32.sub
          local.set $ex
          local.get $buf
          local.get $at
          i32.const 1
          i32.add
          i32.const 43
          i32.const 45
          local.get $ex
          i32.const 0
          i32.ge_s
          select
          call $vera_ftoa_put
          local.get $at
          i32.const 2
          i32.add
          local.set $at
          local.get $ex
          i32.const 0
          i32.lt_s
          if
            i32.const 0
            local.get $ex
            i32.sub
            local.set $ex
          end
          ;; the exponent's digits, by subtracting 100s, then 10s
          i32.const 0
          local.set $d
          block $h_done
            loop $h
              local.get $ex
              i32.const 100
              i32.lt_s
              br_if $h_done
              local.get $ex
              i32.const 100
              i32.sub
              local.set $ex
              local.get $d
              i32.const 1
              i32.add
              local.set $d
              br $h
            end
          end
          local.get $d
          if
            local.get $buf
            local.get $at
            local.get $d
            i32.const 48
            i32.add
            call $vera_ftoa_put
            local.get $at
            i32.const 1
            i32.add
            local.set $at
          end
          local.get $d
          local.set $c
          i32.const 0
          local.set $d
          block $te_done
            loop $te
              local.get $ex
              i32.const 10
              i32.lt_s
              br_if $te_done
              local.get $ex
              i32.const 10
              i32.sub
              local.set $ex
              local.get $d
              i32.const 1
              i32.add
              local.set $d
              br $te
            end
          end
          local.get $d
          local.get $c
          i32.or
          if
            local.get $buf
            local.get $at
            local.get $d
            i32.const 48
            i32.add
            call $vera_ftoa_put
            local.get $at
            i32.const 1
            i32.add
            local.set $at
          end
          local.get $buf
          local.get $at
          local.get $ex
          i32.const 48
          i32.add
          call $vera_ftoa_put
          local.get $at
          i32.const 1
          i32.add
          local.set $len
        end
      end
    end
    ;; the digits, most significant first, by subtracting powers of ten
    i32.const 0
    local.set $i
    block $w_done
      loop $w
        local.get $i
        local.get $nd
        i32.ge_s
        br_if $w_done
        i64.const 1
        local.set $pw
        local.get $nd
        i32.const 1
        i32.sub
        local.get $i
        i32.sub
        local.set $c
        block $p_done
          loop $p
            local.get $c
            i32.eqz
            br_if $p_done
            local.get $pw
            i64.const 10
            i64.mul
            local.set $pw
            local.get $c
            i32.const 1
            i32.sub
            local.set $c
            br $p
          end
        end
        i32.const 0
        local.set $d
        block $sd_done
          loop $sd
            local.get $digs
            local.get $pw
            i64.lt_u
            br_if $sd_done
            local.get $digs
            local.get $pw
            i64.sub
            local.set $digs
            local.get $d
            i32.const 1
            i32.add
            local.set $d
            br $sd
          end
        end
        local.get $buf
        local.get $base
        local.get $i
        i32.add
        local.get $i
        local.get $split
        i32.ge_s
        i32.add
        local.get $d
        i32.const 48
        i32.add
        call $vera_ftoa_put
        local.get $i
        i32.const 1
        i32.add
        local.set $i
        br $w
      end
    end
    local.get $buf
    local.get $len
  )"""

#: Every function `float_to_string` needs, by name.
HELPERS: dict[str, str] = {
    "$vera_bn_add": _BN_ADD,
    "$vera_bn_cmp": _BN_CMP,
    "$vera_bn_mul": _BN_MUL,
    "$vera_bn_mul_pow10": _BN_MUL_POW10,
    "$vera_bn_set": _BN_SET,
    "$vera_bn_shl": _BN_SHL,
    "$vera_bn_sub": _BN_SUB,
    "$vera_ftoa_put": _PUT,
    ENTRY: _ENTRY,
}


def float_text(value: float) -> str:
    """The text `float_to_string` gives *value*, for a host that holds the
    `Float64` itself: the command line's printer of a returned value
    (``vera run --fn``).  The digits and their placement are
    `json_stringify`'s (:func:`~vera.wasm.json_serde.format_json_number`,
    which writes either zero as ``0``); the rest is this function's."""
    if math.isnan(value):
        return "nan"
    if math.isinf(value):
        return "inf" if value > 0 else "-inf"
    text = format_json_number(value)
    return text if "." in text or "e" in text else text + ".0"
