"""FDLIBM 5.3 transliterated into Python: the first of the maths instrument's
two oracles (``tests/test_maths_in_module_1731.py``, spec section 9.6.10).

Written from FDLIBM's C files (``e_log.c``, ``e_log10.c``, ``s_sin.c``,
``s_cos.c``, ``s_tan.c``, ``k_sin.c``, ``k_cos.c``, ``k_tan.c``,
``e_rem_pio2.c``, ``k_rem_pio2.c``, ``s_scalbn.c``, ``s_floor.c``,
``s_copysign.c``, ``s_fabs.c``, ``e_sqrt.c``, ``e_asin.c``, ``e_acos.c``,
``s_atan.c``, ``e_atan2.c``), statement for statement, and not from the
library's Vera code.  A word is read and written with ``struct`` alone, a C
``int`` is emulated on Python integers, and every floating-point step is one
Python float operation, which is one IEEE 754 operation rounded to nearest;
no ``math`` function is called, since the platform's ``math`` is the thing
that differs from host to host.  ``sqrt`` and ``floor`` are FDLIBM's own
bit-by-bit ``e_sqrt.c`` and ``s_floor.c``.

What it can see: a transcription mistake in the port or in this file, since
the two are written independently from the same source.  What it cannot
see: a mistake in FDLIBM itself, which both copy; the second oracle (a
high-precision reference) is the one that bounds the error.

``log2`` is not in FDLIBM; it is spec section 9.6.10's formula over ``log``.

FDLIBM's notices (``THIRD_PARTY_LICENSES.md``).  Every file transliterated
here but ``k_tan.c`` carries this one:

Copyright (C) 1993 by Sun Microsystems, Inc. All rights reserved.

Developed at SunSoft, a Sun Microsystems, Inc. business.
Permission to use, copy, modify, and distribute this
software is freely granted, provided that this notice
is preserved.

and ``k_tan.c`` 1.5 04/04/22 this one:

Copyright 2004 Sun Microsystems, Inc.  All Rights Reserved.

Permission to use, copy, modify, and distribute this
software is freely granted, provided that this notice
is preserved.
"""

from __future__ import annotations

import struct

# ---------------------------------------------------------------------------
# Words and C integers
# ---------------------------------------------------------------------------


def bits(x: float) -> int:
    """The 64 bits of *x*, unsigned."""
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def from_bits(b: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", b & 0xFFFFFFFFFFFFFFFF))[0]


def i32(v: int) -> int:
    """*v* as a C ``int``: its low 32 bits, two's complement."""
    v &= 0xFFFFFFFF
    return v - (1 << 32) if v & 0x80000000 else v


def u32(v: int) -> int:
    """*v* as a C ``unsigned``."""
    return v & 0xFFFFFFFF


def HI(x: float) -> int:
    """``__HI(x)``: the high word, a signed ``int``."""
    return i32(bits(x) >> 32)


def LO(x: float) -> int:
    """``__LO(x)`` read into an ``unsigned``."""
    return bits(x) & 0xFFFFFFFF


def LO_int(x: float) -> int:
    """``__LO(x)`` read into an ``int``."""
    return i32(bits(x))


def words(hi: int, lo: int) -> float:
    """The double whose high word is *hi* and low word *lo*."""
    return from_bits((u32(hi) << 32) | u32(lo))


def set_hi(x: float, hi: int) -> float:
    """``__HI(x) = hi``."""
    return words(hi, LO(x))


def set_lo(x: float, lo: int) -> float:
    """``__LO(x) = lo``."""
    return words(HI(x), lo)


def neg(x: float) -> float:
    """Unary minus: the sign bit flipped, as C's ``-x`` is."""
    return from_bits(bits(x) ^ 0x8000000000000000)


def div(a: float, b: float) -> float:
    """``a / b`` as IEEE 754 divides, a zero divisor included (Python raises
    there)."""
    if b != 0.0:
        return a / b
    if a != a or a == 0.0:
        return from_bits(0x7FF8000000000000)
    negative = (bits(a) ^ bits(b)) >> 63
    return from_bits(0xFFF0000000000000 if negative else 0x7FF0000000000000)


def to_int(x: float) -> int:
    """``(int)x``: truncation toward zero (the values met are in range)."""
    return int(x)


# ---------------------------------------------------------------------------
# s_fabs.c, s_copysign.c, s_floor.c, s_scalbn.c, e_sqrt.c
# ---------------------------------------------------------------------------


def fabs(x: float) -> float:
    return set_hi(x, HI(x) & 0x7FFFFFFF)


def copysign(x: float, y: float) -> float:
    return set_hi(x, (HI(x) & 0x7FFFFFFF) | (HI(y) & i32(0x80000000)))


HUGE = 1.0e300
TINY = 1.0e-300


def floor(x: float) -> float:
    i0 = HI(x)
    i1 = LO(x)
    j0 = ((i0 >> 20) & 0x7FF) - 0x3FF
    if j0 < 20:
        if j0 < 0:
            if HUGE + x > 0.0:
                if i0 >= 0:
                    i0 = i1 = 0
                elif ((i0 & 0x7FFFFFFF) | i1) != 0:
                    i0 = i32(0xBFF00000)
                    i1 = 0
        else:
            i = 0x000FFFFF >> j0
            if ((i0 & i) | i1) == 0:
                return x
            if HUGE + x > 0.0:
                if i0 < 0:
                    i0 = i32(i0 + (0x00100000 >> j0))
                i0 &= ~i
                i1 = 0
    elif j0 > 51:
        if j0 == 0x400:
            return x + x
        return x
    else:
        i = u32(0xFFFFFFFF) >> (j0 - 20)
        if (i1 & i) == 0:
            return x
        if HUGE + x > 0.0:
            if i0 < 0:
                if j0 == 20:
                    i0 = i32(i0 + 1)
                else:
                    j = u32(i1 + (1 << (52 - j0)))
                    if j < i1:
                        i0 = i32(i0 + 1)
                    i1 = j
            i1 &= u32(~i)
    return words(i0, i1)


TWO54 = 1.80143985094819840000e+16
TWOM54 = 5.55111512312578270212e-17


def scalbn(x: float, n: int) -> float:
    hx = HI(x)
    lx = LO_int(x)
    k = (hx & 0x7FF00000) >> 20
    if k == 0:
        if (lx | (hx & 0x7FFFFFFF)) == 0:
            return x
        x *= TWO54
        hx = HI(x)
        k = ((hx & 0x7FF00000) >> 20) - 54
        if n < -50000:
            return TINY * x
    if k == 0x7FF:
        return x + x
    k = k + n
    if k > 0x7FE:
        return HUGE * copysign(HUGE, x)
    if k > 0:
        return set_hi(x, (hx & i32(0x800FFFFF)) | (k << 20))
    if k <= -54:
        if n > 50000:
            return HUGE * copysign(HUGE, x)
        return TINY * copysign(TINY, x)
    k += 54
    x = set_hi(x, (hx & i32(0x800FFFFF)) | (k << 20))
    return x * TWOM54


def sqrt(x: float) -> float:
    sign = i32(0x80000000)
    ix0 = HI(x)
    ix1 = LO(x)
    if (ix0 & 0x7FF00000) == 0x7FF00000:
        return x * x + x
    if ix0 <= 0:
        if ((ix0 & ~sign) | ix1) == 0:
            return x
        if ix0 < 0:
            return div(x - x, x - x)
    m = ix0 >> 20
    if m == 0:
        while ix0 == 0:
            m -= 21
            ix0 |= ix1 >> 11
            ix1 = u32(ix1 << 21)
        i = 0
        while (ix0 & 0x00100000) == 0:
            ix0 = i32(ix0 << 1)
            i += 1
        m -= i - 1
        ix0 |= (ix1 >> (32 - i)) if i else 0
        ix1 = u32(ix1 << i)
    m -= 1023
    ix0 = (ix0 & 0x000FFFFF) | 0x00100000
    if m & 1:
        ix0 = i32(ix0 + ix0 + ((ix1 & u32(sign)) >> 31))
        ix1 = u32(ix1 + ix1)
    m >>= 1
    ix0 = i32(ix0 + ix0 + ((ix1 & u32(sign)) >> 31))
    ix1 = u32(ix1 + ix1)
    q = q1 = s0 = s1 = 0
    r = 0x00200000
    while r != 0:
        t = s0 + r
        if t <= ix0:
            s0 = t + r
            ix0 -= t
            q += r
        ix0 = i32(ix0 + ix0 + ((ix1 & u32(sign)) >> 31))
        ix1 = u32(ix1 + ix1)
        r >>= 1
    r = u32(sign)
    while r != 0:
        t1 = u32(s1 + r)
        t = s0
        if t < ix0 or (t == ix0 and t1 <= ix1):
            s1 = u32(t1 + r)
            if (t1 & u32(sign)) == u32(sign) and (s1 & u32(sign)) == 0:
                s0 += 1
            ix0 -= t
            if ix1 < t1:
                ix0 -= 1
            ix1 = u32(ix1 - t1)
            q1 = u32(q1 + r)
        ix0 = i32(ix0 + ix0 + ((ix1 & u32(sign)) >> 31))
        ix1 = u32(ix1 + ix1)
        r >>= 1
    if (ix0 | ix1) != 0:
        z = 1.0 - TINY
        if z >= 1.0:
            z = 1.0 + TINY
            if q1 == 0xFFFFFFFF:
                q1 = 0
                q += 1
            elif z > 1.0:
                if q1 == 0xFFFFFFFE:
                    q += 1
                q1 = u32(q1 + 2)
            else:
                q1 = u32(q1 + (q1 & 1))
    ix0 = (q >> 1) + 0x3FE00000
    ix1 = q1 >> 1
    if (q & 1) == 1:
        ix1 |= u32(sign)
    ix0 += m << 20
    return words(ix0, ix1)


# ---------------------------------------------------------------------------
# e_log.c, e_log10.c, and log2 (spec 9.6.10)
# ---------------------------------------------------------------------------

LN2_HI = 6.93147180369123816490e-01
LN2_LO = 1.90821492927058770002e-10
LG1 = 6.666666666666735130e-01
LG2 = 3.999999999940941908e-01
LG3 = 2.857142874366239149e-01
LG4 = 2.222219843214978396e-01
LG5 = 1.818357216161805012e-01
LG6 = 1.531383769920937332e-01
LG7 = 1.479819860511658591e-01


def log(x: float) -> float:
    zero = 0.0
    hx = HI(x)
    lx = LO(x)
    k = 0
    if hx < 0x00100000:
        if ((hx & 0x7FFFFFFF) | lx) == 0:
            return div(neg(TWO54), zero)
        if hx < 0:
            return div(x - x, zero)
        k -= 54
        x *= TWO54
        hx = HI(x)
    if hx >= 0x7FF00000:
        return x + x
    k += (hx >> 20) - 1023
    hx &= 0x000FFFFF
    i = (hx + 0x95F64) & 0x100000
    x = set_hi(x, hx | (i ^ 0x3FF00000))
    k += i >> 20
    f = x - 1.0
    if (0x000FFFFF & (2 + hx)) < 3:
        if f == zero:
            if k == 0:
                return zero
            dk = float(k)
            return dk * LN2_HI + dk * LN2_LO
        R = f * f * (0.5 - 0.33333333333333333 * f)
        if k == 0:
            return f - R
        dk = float(k)
        return dk * LN2_HI - ((R - dk * LN2_LO) - f)
    s = f / (2.0 + f)
    dk = float(k)
    z = s * s
    i = hx - 0x6147A
    w = z * z
    j = 0x6B851 - hx
    t1 = w * (LG2 + w * (LG4 + w * LG6))
    t2 = z * (LG1 + w * (LG3 + w * (LG5 + w * LG7)))
    i |= j
    R = t2 + t1
    if i > 0:
        hfsq = 0.5 * f * f
        if k == 0:
            return f - (hfsq - s * (hfsq + R))
        return dk * LN2_HI - ((hfsq - (s * (hfsq + R) + dk * LN2_LO)) - f)
    if k == 0:
        return f - s * (f - R)
    return dk * LN2_HI - ((s * (f - R) - dk * LN2_LO) - f)


IVLN10 = 4.34294481903251816668e-01
LOG10_2HI = 3.01029995663611771306e-01
LOG10_2LO = 3.69423907715893078616e-13


def log10(x: float) -> float:
    zero = 0.0
    hx = HI(x)
    lx = LO(x)
    k = 0
    if hx < 0x00100000:
        if ((hx & 0x7FFFFFFF) | lx) == 0:
            return div(neg(TWO54), zero)
        if hx < 0:
            return div(x - x, zero)
        k -= 54
        x *= TWO54
        hx = HI(x)
    if hx >= 0x7FF00000:
        return x + x
    k += (hx >> 20) - 1023
    i = (u32(k) & 0x80000000) >> 31
    hx = (hx & 0x000FFFFF) | ((0x3FF - i) << 20)
    y = float(k + i)
    x = set_hi(x, hx)
    z = y * LOG10_2LO + IVLN10 * log(x)
    return z + y * LOG10_2HI


LN2 = 0.6931471805599453


def log2(x: float) -> float:
    """Spec 9.6.10: log(2m) / ln2 + (e - 1) for x >= 1, log(m) / ln2 + e
    below, with x = m * 2^e and 0.5 <= m < 1; log(x) off the finite
    positives."""
    if not (x > 0.0) or HI(x) >= 0x7FF00000:
        return log(x)
    e = 0
    if HI(x) < 0x00100000:
        e = -54
        x *= TWO54
    hx = HI(x)
    e += (hx >> 20) - 1022
    m = set_hi(x, (hx & 0x000FFFFF) | 0x3FE00000)
    if e >= 1:
        return log(2.0 * m) / LN2 + float(e - 1)
    return log(m) / LN2 + float(e)


# ---------------------------------------------------------------------------
# k_sin.c, k_cos.c, k_tan.c
# ---------------------------------------------------------------------------

S1 = -1.66666666666666324348e-01
S2 = 8.33333333332248946124e-03
S3 = -1.98412698298579493134e-04
S4 = 2.75573137070700676789e-06
S5 = -2.50507602534068634195e-08
S6 = 1.58969099521155010221e-10


def kernel_sin(x: float, y: float, iy: int) -> float:
    ix = HI(x) & 0x7FFFFFFF
    if ix < 0x3E400000:
        if to_int(x) == 0:
            return x
    z = x * x
    v = z * x
    r = S2 + z * (S3 + z * (S4 + z * (S5 + z * S6)))
    if iy == 0:
        return x + v * (S1 + z * r)
    return x - ((z * (0.5 * y - v * r) - y) - v * S1)


C1 = 4.16666666666666019037e-02
C2 = -1.38888888888741095749e-03
C3 = 2.48015872894767294178e-05
C4 = -2.75573143513906633035e-07
C5 = 2.08757232129817482790e-09
C6 = -1.13596475577881948265e-11


def kernel_cos(x: float, y: float) -> float:
    ix = HI(x) & 0x7FFFFFFF
    if ix < 0x3E400000:
        if to_int(x) == 0:
            return 1.0
    z = x * x
    r = z * (C1 + z * (C2 + z * (C3 + z * (C4 + z * (C5 + z * C6)))))
    if ix < 0x3FD33333:
        return 1.0 - (0.5 * z - (z * r - x * y))
    if ix > 0x3FE90000:
        qx = 0.28125
    else:
        qx = words(ix - 0x00200000, 0)
    hz = 0.5 * z - qx
    a = 1.0 - qx
    return a - (hz - (z * r - x * y))


T = (
    3.33333333333334091986e-01,
    1.33333333333201242699e-01,
    5.39682539762260521377e-02,
    2.18694882948595424599e-02,
    8.86323982359930005737e-03,
    3.59207910759131235356e-03,
    1.45620945432529025516e-03,
    5.88041240820264096874e-04,
    2.46463134818469906812e-04,
    7.81794442939557092300e-05,
    7.14072491382608190305e-05,
    -1.85586374855275456654e-05,
    2.59073051863633712884e-05,
)
PIO4 = 7.85398163397448278999e-01
PIO4LO = 3.06161699786838301793e-17


def kernel_tan(x: float, y: float, iy: int) -> float:
    hx = HI(x)
    ix = hx & 0x7FFFFFFF
    if ix < 0x3E300000:
        if to_int(x) == 0:
            if ((ix | LO(x)) | (iy + 1)) == 0:
                return div(1.0, fabs(x))
            if iy == 1:
                return x
            z = w = x + y
            z = set_lo(z, 0)
            v = y - (z - x)
            t = a = div(-1.0, w)
            t = set_lo(t, 0)
            s = 1.0 + t * z
            return t + a * (s + t * v)
    if ix >= 0x3FE59428:
        if hx < 0:
            x = neg(x)
            y = neg(y)
        z = PIO4 - x
        w = PIO4LO - y
        x = z + w
        y = 0.0
    z = x * x
    w = z * z
    r = T[1] + w * (T[3] + w * (T[5] + w * (T[7] + w * (T[9] + w * T[11]))))
    v = z * (T[2] + w * (T[4] + w * (T[6] + w * (T[8] + w * (T[10] + w * T[12])))))
    s = z * x
    r = y + z * (s * (r + v) + y)
    r += T[0] * s
    w = x + r
    if ix >= 0x3FE59428:
        v = float(iy)
        return float(1 - ((hx >> 30) & 2)) * (v - 2.0 * (x - (w * w / (w + v) - r)))
    if iy == 1:
        return w
    z = w
    z = set_lo(z, 0)
    v = r - (z - x)
    t = a = div(-1.0, w)
    t = set_lo(t, 0)
    s = 1.0 + t * z
    return t + a * (s + t * v)


# ---------------------------------------------------------------------------
# k_rem_pio2.c, e_rem_pio2.c
# ---------------------------------------------------------------------------

INIT_JK = (2, 3, 4, 6)
PIO2 = (
    1.57079625129699707031e+00,
    7.54978941586159635335e-08,
    5.39030252995776476554e-15,
    3.28200341580791294123e-22,
    1.27065575308067607349e-29,
    1.22933308981111328932e-36,
    2.73370053816464559624e-44,
    2.16741683877804819444e-51,
)
TWO24 = 1.67772160000000000000e+07
TWON24 = 5.96046447753906250000e-08


def kernel_rem_pio2(x: list[float], e0: int, nx: int, prec: int,
                    ipio2: tuple[int, ...]) -> tuple[int, list[float]]:
    """Returns ``n & 7`` and ``y``."""
    iq = [0] * 20
    f = [0.0] * 20
    fq = [0.0] * 20
    q = [0.0] * 20
    y = [0.0, 0.0, 0.0]
    jk = INIT_JK[prec]
    jp = jk
    jx = nx - 1
    jv = int((e0 - 3) / 24)  # C division truncates toward zero
    if jv < 0:
        jv = 0
    q0 = e0 - 24 * (jv + 1)
    j = jv - jx
    m = jx + jk
    for i in range(m + 1):
        f[i] = 0.0 if j < 0 else float(ipio2[j])
        j += 1
    for i in range(jk + 1):
        fw = 0.0
        for j in range(jx + 1):
            fw += x[j] * f[jx + i - j]
        q[i] = fw
    jz = jk
    while True:  # recompute:
        i = 0
        j = jz
        z = q[jz]
        while j > 0:
            fw = float(to_int(TWON24 * z))
            iq[i] = to_int(z - TWO24 * fw)
            z = q[j - 1] + fw
            i += 1
            j -= 1
        z = scalbn(z, q0)
        z -= 8.0 * floor(z * 0.125)
        n = to_int(z)
        z -= float(n)
        ih = 0
        if q0 > 0:
            i = iq[jz - 1] >> (24 - q0)
            n += i
            iq[jz - 1] -= i << (24 - q0)
            ih = iq[jz - 1] >> (23 - q0)
        elif q0 == 0:
            ih = iq[jz - 1] >> 23
        elif z >= 0.5:
            ih = 2
        if ih > 0:
            n += 1
            carry = 0
            for i in range(jz):
                j = iq[i]
                if carry == 0:
                    if j != 0:
                        carry = 1
                        iq[i] = 0x1000000 - j
                else:
                    iq[i] = 0xFFFFFF - j
            if q0 > 0:
                if q0 == 1:
                    iq[jz - 1] &= 0x7FFFFF
                elif q0 == 2:
                    iq[jz - 1] &= 0x3FFFFF
            if ih == 2:
                z = 1.0 - z
                if carry != 0:
                    z -= scalbn(1.0, q0)
        if z == 0.0:
            j = 0
            for i in range(jz - 1, jk - 1, -1):
                j |= iq[i]
            if j == 0:
                k = 1
                while iq[jk - k] == 0:
                    k += 1
                for i in range(jz + 1, jz + k + 1):
                    f[jx + i] = float(ipio2[jv + i])
                    fw = 0.0
                    for j in range(jx + 1):
                        fw += x[j] * f[jx + i - j]
                    q[i] = fw
                jz += k
                continue
        break
    if z == 0.0:
        jz -= 1
        q0 -= 24
        while iq[jz] == 0:
            jz -= 1
            q0 -= 24
    else:
        z = scalbn(z, -q0)
        if z >= TWO24:
            fw = float(to_int(TWON24 * z))
            iq[jz] = to_int(z - TWO24 * fw)
            jz += 1
            q0 += 24
            iq[jz] = to_int(fw)
        else:
            iq[jz] = to_int(z)
    fw = scalbn(1.0, q0)
    for i in range(jz, -1, -1):
        q[i] = fw * float(iq[i])
        fw *= TWON24
    for i in range(jz, -1, -1):
        fw = 0.0
        k = 0
        while k <= jp and k <= jz - i:
            fw += PIO2[k] * q[i + k]
            k += 1
        fq[jz - i] = fw
    # prec 2 (the case e_rem_pio2 asks for)
    assert prec in (1, 2)
    fw = 0.0
    for i in range(jz, -1, -1):
        fw += fq[i]
    y[0] = fw if ih == 0 else neg(fw)
    fw = fq[0] - fw
    for i in range(1, jz + 1):
        fw += fq[i]
    y[1] = fw if ih == 0 else neg(fw)
    return n & 7, y


TWO_OVER_PI = (
    0xA2F983, 0x6E4E44, 0x1529FC, 0x2757D1, 0xF534DD, 0xC0DB62,
    0x95993C, 0x439041, 0xFE5163, 0xABDEBB, 0xC561B7, 0x246E3A,
    0x424DD2, 0xE00649, 0x2EEA09, 0xD1921C, 0xFE1DEB, 0x1CB129,
    0xA73EE8, 0x8235F5, 0x2EBB44, 0x84E99C, 0x7026B4, 0x5F7E41,
    0x3991D6, 0x398353, 0x39F49C, 0x845F8B, 0xBDF928, 0x3B1FF8,
    0x97FFDE, 0x05980F, 0xEF2F11, 0x8B5A0A, 0x6D1F6D, 0x367ECF,
    0x27CB09, 0xB74F46, 0x3F669E, 0x5FEA2D, 0x7527BA, 0xC7EBE5,
    0xF17B3D, 0x0739F7, 0x8A5292, 0xEA6BFB, 0x5FB11F, 0x8D5D08,
    0x560330, 0x46FC7B, 0x6BABF0, 0xCFBC20, 0x9AF436, 0x1DA9E3,
    0x91615E, 0xE61B08, 0x659985, 0x5F14A0, 0x68408D, 0xFFD880,
    0x4D7327, 0x310606, 0x1556CA, 0x73A8C9, 0x60E27B, 0xC08C6B,
)
NPIO2_HW = (
    0x3FF921FB, 0x400921FB, 0x4012D97C, 0x401921FB, 0x401F6A7A, 0x4022D97C,
    0x4025FDBB, 0x402921FB, 0x402C463A, 0x402F6A7A, 0x4031475C, 0x4032D97C,
    0x40346B9C, 0x4035FDBB, 0x40378FDB, 0x403921FB, 0x403AB41B, 0x403C463A,
    0x403DD85A, 0x403F6A7A, 0x40407E4C, 0x4041475C, 0x4042106C, 0x4042D97C,
    0x4043A28C, 0x40446B9C, 0x404534AC, 0x4045FDBB, 0x4046C6CB, 0x40478FDB,
    0x404858EB, 0x404921FB,
)
INVPIO2 = 6.36619772367581382433e-01
PIO2_1 = 1.57079632673412561417e+00
PIO2_1T = 6.07710050650619224932e-11
PIO2_2 = 6.07710050630396597660e-11
PIO2_2T = 2.02226624879595063154e-21
PIO2_3 = 2.02226624871116645580e-21
PIO2_3T = 8.47842766036889956997e-32


def rem_pio2(x: float) -> tuple[int, float, float]:
    """``__ieee754_rem_pio2``: n, y[0], y[1]."""
    hx = HI(x)
    ix = hx & 0x7FFFFFFF
    if ix <= 0x3FE921FB:
        return 0, x, 0.0
    if ix < 0x4002D97C:
        if hx > 0:
            z = x - PIO2_1
            if ix != 0x3FF921FB:
                y0 = z - PIO2_1T
                y1 = (z - y0) - PIO2_1T
            else:
                z -= PIO2_2
                y0 = z - PIO2_2T
                y1 = (z - y0) - PIO2_2T
            return 1, y0, y1
        z = x + PIO2_1
        if ix != 0x3FF921FB:
            y0 = z + PIO2_1T
            y1 = (z - y0) + PIO2_1T
        else:
            z += PIO2_2
            y0 = z + PIO2_2T
            y1 = (z - y0) + PIO2_2T
        return -1, y0, y1
    if ix <= 0x413921FB:
        t = fabs(x)
        n = to_int(t * INVPIO2 + 0.5)
        fn = float(n)
        r = t - fn * PIO2_1
        w = fn * PIO2_1T
        if n < 32 and ix != NPIO2_HW[n - 1]:
            y0 = r - w
        else:
            j = ix >> 20
            y0 = r - w
            i = j - ((HI(y0) >> 20) & 0x7FF)
            if i > 16:
                t = r
                w = fn * PIO2_2
                r = t - w
                w = fn * PIO2_2T - ((t - r) - w)
                y0 = r - w
                i = j - ((HI(y0) >> 20) & 0x7FF)
                if i > 49:
                    t = r
                    w = fn * PIO2_3
                    r = t - w
                    w = fn * PIO2_3T - ((t - r) - w)
                    y0 = r - w
        y1 = (r - y0) - w
        if hx < 0:
            return -n, neg(y0), neg(y1)
        return n, y0, y1
    if ix >= 0x7FF00000:
        y0 = x - x
        return 0, y0, y0
    e0 = (ix >> 20) - 1046
    z = words(ix - (e0 << 20), LO(x))
    tx = [0.0, 0.0, 0.0]
    for i in range(2):
        tx[i] = float(to_int(z))
        z = (z - tx[i]) * TWO24
    tx[2] = z
    nx = 3
    while tx[nx - 1] == 0.0:
        nx -= 1
    n, y = kernel_rem_pio2(tx, e0, nx, 2, TWO_OVER_PI)
    if hx < 0:
        return -n, neg(y[0]), neg(y[1])
    return n, y[0], y[1]


# ---------------------------------------------------------------------------
# s_sin.c, s_cos.c, s_tan.c
# ---------------------------------------------------------------------------


def sin(x: float) -> float:
    ix = HI(x) & 0x7FFFFFFF
    if ix <= 0x3FE921FB:
        return kernel_sin(x, 0.0, 0)
    if ix >= 0x7FF00000:
        return x - x
    n, y0, y1 = rem_pio2(x)
    case = n & 3
    if case == 0:
        return kernel_sin(y0, y1, 1)
    if case == 1:
        return kernel_cos(y0, y1)
    if case == 2:
        return neg(kernel_sin(y0, y1, 1))
    return neg(kernel_cos(y0, y1))


def cos(x: float) -> float:
    ix = HI(x) & 0x7FFFFFFF
    if ix <= 0x3FE921FB:
        return kernel_cos(x, 0.0)
    if ix >= 0x7FF00000:
        return x - x
    n, y0, y1 = rem_pio2(x)
    case = n & 3
    if case == 0:
        return kernel_cos(y0, y1)
    if case == 1:
        return neg(kernel_sin(y0, y1, 1))
    if case == 2:
        return neg(kernel_cos(y0, y1))
    return kernel_sin(y0, y1, 1)


def tan(x: float) -> float:
    ix = HI(x) & 0x7FFFFFFF
    if ix <= 0x3FE921FB:
        return kernel_tan(x, 0.0, 1)
    if ix >= 0x7FF00000:
        return x - x
    n, y0, y1 = rem_pio2(x)
    return kernel_tan(y0, y1, 1 - ((n & 1) << 1))


# ---------------------------------------------------------------------------
# e_asin.c, e_acos.c
# ---------------------------------------------------------------------------

PIO2_HI = 1.57079632679489655800e+00
PIO2_LO = 6.12323399573676603587e-17
PIO4_HI = 7.85398163397448278999e-01
PS0 = 1.66666666666666657415e-01
PS1 = -3.25565818622400915405e-01
PS2 = 2.01212532134862925881e-01
PS3 = -4.00555345006794114027e-02
PS4 = 7.91534994289814532176e-04
PS5 = 3.47933107596021167570e-05
QS1 = -2.40339491173441421878e+00
QS2 = 2.02094576023350569471e+00
QS3 = -6.88283971605453293030e-01
QS4 = 7.70381505559019352791e-02


def asin(x: float) -> float:
    hx = HI(x)
    ix = hx & 0x7FFFFFFF
    if ix >= 0x3FF00000:
        if ((ix - 0x3FF00000) | LO(x)) == 0:
            return x * PIO2_HI + x * PIO2_LO
        return div(x - x, x - x)
    if ix < 0x3FE00000:
        if ix < 0x3E400000:
            if HUGE + x > 1.0:
                return x
            # FDLIBM falls through with t unset, unreachable for any x
            # this branch admits (HUGE + x > 1 holds for every one).
            raise AssertionError("unreachable")
        t = x * x
        p = t * (PS0 + t * (PS1 + t * (PS2 + t * (PS3 + t * (PS4 + t * PS5)))))
        q = 1.0 + t * (QS1 + t * (QS2 + t * (QS3 + t * QS4)))
        w = p / q
        return x + x * w
    w = 1.0 - fabs(x)
    t = w * 0.5
    p = t * (PS0 + t * (PS1 + t * (PS2 + t * (PS3 + t * (PS4 + t * PS5)))))
    q = 1.0 + t * (QS1 + t * (QS2 + t * (QS3 + t * QS4)))
    s = sqrt(t)
    if ix >= 0x3FEF3333:
        w = p / q
        t = PIO2_HI - (2.0 * (s + s * w) - PIO2_LO)
    else:
        w = s
        w = set_lo(w, 0)
        c = (t - w * w) / (s + w)
        r = p / q
        p = 2.0 * s * r - (PIO2_LO - 2.0 * c)
        q = PIO4_HI - 2.0 * w
        t = PIO4_HI - (p - q)
    if hx > 0:
        return t
    return neg(t)


PI = 3.14159265358979311600e+00


def acos(x: float) -> float:
    hx = HI(x)
    ix = hx & 0x7FFFFFFF
    if ix >= 0x3FF00000:
        if ((ix - 0x3FF00000) | LO(x)) == 0:
            if hx > 0:
                return 0.0
            return PI + 2.0 * PIO2_LO
        return div(x - x, x - x)
    if ix < 0x3FE00000:
        if ix <= 0x3C600000:
            return PIO2_HI + PIO2_LO
        z = x * x
        p = z * (PS0 + z * (PS1 + z * (PS2 + z * (PS3 + z * (PS4 + z * PS5)))))
        q = 1.0 + z * (QS1 + z * (QS2 + z * (QS3 + z * QS4)))
        r = p / q
        return PIO2_HI - (x - (PIO2_LO - x * r))
    if hx < 0:
        z = (1.0 + x) * 0.5
        p = z * (PS0 + z * (PS1 + z * (PS2 + z * (PS3 + z * (PS4 + z * PS5)))))
        q = 1.0 + z * (QS1 + z * (QS2 + z * (QS3 + z * QS4)))
        s = sqrt(z)
        r = p / q
        w = r * s - PIO2_LO
        return PI - 2.0 * (s + w)
    z = (1.0 - x) * 0.5
    s = sqrt(z)
    df = s
    df = set_lo(df, 0)
    c = (z - df * df) / (s + df)
    p = z * (PS0 + z * (PS1 + z * (PS2 + z * (PS3 + z * (PS4 + z * PS5)))))
    q = 1.0 + z * (QS1 + z * (QS2 + z * (QS3 + z * QS4)))
    r = p / q
    w = r * s + c
    return 2.0 * (df + w)


# ---------------------------------------------------------------------------
# s_atan.c, e_atan2.c
# ---------------------------------------------------------------------------

ATANHI = (
    4.63647609000806093515e-01,
    7.85398163397448278999e-01,
    9.82793723247329054082e-01,
    1.57079632679489655800e+00,
)
ATANLO = (
    2.26987774529616870924e-17,
    3.06161699786838301793e-17,
    1.39033110312309984516e-17,
    6.12323399573676603587e-17,
)
AT = (
    3.33333333333329318027e-01,
    -1.99999999998764832476e-01,
    1.42857142725034663711e-01,
    -1.11111104054623557880e-01,
    9.09088713343650656196e-02,
    -7.69187620504482999495e-02,
    6.66107313738753120669e-02,
    -5.83357013379057348645e-02,
    4.97687799461593236017e-02,
    -3.65315727442169155270e-02,
    1.62858201153657823623e-02,
)


def atan(x: float) -> float:
    hx = HI(x)
    ix = hx & 0x7FFFFFFF
    if ix >= 0x44100000:
        if ix > 0x7FF00000 or (ix == 0x7FF00000 and LO(x) != 0):
            return x + x
        if hx > 0:
            return ATANHI[3] + ATANLO[3]
        return neg(ATANHI[3]) - ATANLO[3]
    if ix < 0x3FDC0000:
        if ix < 0x3E200000:
            if HUGE + x > 1.0:
                return x
        ident = -1
    else:
        x = fabs(x)
        if ix < 0x3FF30000:
            if ix < 0x3FE60000:
                ident = 0
                x = (2.0 * x - 1.0) / (2.0 + x)
            else:
                ident = 1
                x = (x - 1.0) / (x + 1.0)
        elif ix < 0x40038000:
            ident = 2
            x = (x - 1.5) / (1.0 + 1.5 * x)
        else:
            ident = 3
            x = div(-1.0, x)
    z = x * x
    w = z * z
    s1 = z * (AT[0] + w * (AT[2] + w * (AT[4] + w * (AT[6] + w * (AT[8] + w * AT[10])))))
    s2 = w * (AT[1] + w * (AT[3] + w * (AT[5] + w * (AT[7] + w * AT[9]))))
    if ident < 0:
        return x - x * (s1 + s2)
    z = ATANHI[ident] - ((x * (s1 + s2) - ATANLO[ident]) - x)
    return neg(z) if hx < 0 else z


PI_O_4 = 7.8539816339744827900E-01
PI_O_2 = 1.5707963267948965580E+00
PI_LO = 1.2246467991473531772E-16


def atan2(y: float, x: float) -> float:
    hx = HI(x)
    ix = hx & 0x7FFFFFFF
    lx = LO(x)
    hy = HI(y)
    iy = hy & 0x7FFFFFFF
    ly = LO(y)
    if ((ix | (u32(lx | u32(-lx)) >> 31)) > 0x7FF00000
            or (iy | (u32(ly | u32(-ly)) >> 31)) > 0x7FF00000):
        return x + y
    if ((hx - 0x3FF00000) | lx) == 0:
        return atan(y)
    m = ((hy >> 31) & 1) | ((hx >> 30) & 2)
    if (iy | ly) == 0:
        if m in (0, 1):
            return y
        if m == 2:
            return PI + TINY
        return neg(PI) - TINY
    if (ix | lx) == 0:
        return neg(PI_O_2) - TINY if hy < 0 else PI_O_2 + TINY
    if ix == 0x7FF00000:
        if iy == 0x7FF00000:
            if m == 0:
                return PI_O_4 + TINY
            if m == 1:
                return neg(PI_O_4) - TINY
            if m == 2:
                return 3.0 * PI_O_4 + TINY
            return -3.0 * PI_O_4 - TINY
        if m == 0:
            return 0.0
        if m == 1:
            return neg(0.0)
        if m == 2:
            return PI + TINY
        return neg(PI) - TINY
    if iy == 0x7FF00000:
        return neg(PI_O_2) - TINY if hy < 0 else PI_O_2 + TINY
    k = (iy - ix) >> 20
    if k > 60:
        z = PI_O_2 + 0.5 * PI_LO
    elif hx < 0 and k < -60:
        z = 0.0
    else:
        z = atan(fabs(y / x))
    if m == 0:
        return z
    if m == 1:
        return set_hi(z, HI(z) ^ i32(0x80000000))
    if m == 2:
        return PI - (z - PI_LO)
    return (z - PI_LO) - PI


#: The ten, by the name a program calls each.
FUNCTIONS = {
    "log": log, "log2": log2, "log10": log10,
    "sin": sin, "cos": cos, "tan": tan,
    "asin": asin, "acos": acos, "atan": atan, "atan2": atan2,
}
