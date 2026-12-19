# Third-party licences

Vera is MIT-licensed (`LICENSE`). This file holds the notices of work Vera's own files are derived from. It ships in the wheel and the source distribution beside `LICENSE`.

## FDLIBM 5.3

The logarithms and the trigonometric functions of the standard library, `vera/library/math.vera`, are a port of FDLIBM 5.3 (Freely Distributable LIBM), developed at Sun Microsystems, from its files `e_log.c`, `e_log10.c`, `s_sin.c`, `s_cos.c`, `s_tan.c`, `k_sin.c`, `k_cos.c`, `k_tan.c`, `e_rem_pio2.c`, `k_rem_pio2.c`, `s_scalbn.c`, `e_asin.c`, `e_acos.c`, `s_atan.c` and `e_atan2.c` (spec section 9.6.10). The test oracle `tests/maths_fdlibm_oracle.py` is a transliteration of the same files, with `s_floor.c`, `s_copysign.c`, `s_fabs.c` and `e_sqrt.c`.

Every one of those files but `k_tan.c` carries this notice:

```text
Copyright (C) 1993 by Sun Microsystems, Inc. All rights reserved.

Developed at SunSoft, a Sun Microsystems, Inc. business.
Permission to use, copy, modify, and distribute this
software is freely granted, provided that this notice
is preserved.
```

`k_tan.c` (version 1.5, 04/04/22) carries this one:

```text
Copyright 2004 Sun Microsystems, Inc.  All Rights Reserved.

Permission to use, copy, modify, and distribute this
software is freely granted, provided that this notice
is preserved.
```
