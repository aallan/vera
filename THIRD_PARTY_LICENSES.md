# Third-party licences

Vera is MIT-licensed (`LICENSE`). This file holds the notices of work Vera's own files are derived from, and of work the repository holds a copy of. It ships in the wheel and the source distribution beside `LICENSE`.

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

<!-- render_lists:begin unicode-version -->
## Unicode Character Database 18.0.0
<!-- render_lists:end unicode-version -->

The tables of the standard library's text functions, in `vera/library/unicode.vera`, are derived from the data files `DerivedCoreProperties.txt`, `DerivedGeneralCategory.txt`, `GraphemeBreakProperty.txt`, `PropList.txt`, `SpecialCasing.txt`, `UnicodeData.txt` and `emoji-data.txt` (spec section 9.6.22). `scripts/unicode_tables.py` makes them, and holds no data but digests. The test fixture in `tests/fixtures/unicode/` is a copy of the file `GraphemeBreakTest.txt`.

The files are under this licence:

```text
UNICODE LICENSE V3

COPYRIGHT AND PERMISSION NOTICE

Copyright © 1991-2026 Unicode, Inc.

NOTICE TO USER: Carefully read the following legal agreement. BY
DOWNLOADING, INSTALLING, COPYING OR OTHERWISE USING DATA FILES, AND/OR
SOFTWARE, YOU UNEQUIVOCALLY ACCEPT, AND AGREE TO BE BOUND BY, ALL OF THE
TERMS AND CONDITIONS OF THIS AGREEMENT. IF YOU DO NOT AGREE, DO NOT
DOWNLOAD, INSTALL, COPY, DISTRIBUTE OR USE THE DATA FILES OR SOFTWARE.

Permission is hereby granted, free of charge, to any person obtaining a
copy of data files and any associated documentation (the "Data Files") or
software and any associated documentation (the "Software") to deal in the
Data Files or Software without restriction, including without limitation
the rights to use, copy, modify, merge, publish, distribute, and/or sell
copies of the Data Files or Software, and to permit persons to whom the
Data Files or Software are furnished to do so, provided that either (a)
this copyright and permission notice appear with all copies of the Data
Files or Software, or (b) this copyright and permission notice appear in
associated Documentation.

THE DATA FILES AND SOFTWARE ARE PROVIDED "AS IS", WITHOUT WARRANTY OF ANY
KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF
MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT OF
THIRD PARTY RIGHTS.

IN NO EVENT SHALL THE COPYRIGHT HOLDER OR HOLDERS INCLUDED IN THIS NOTICE
BE LIABLE FOR ANY CLAIM, OR ANY SPECIAL INDIRECT OR CONSEQUENTIAL DAMAGES,
OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS,
WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION,
ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THE DATA
FILES OR SOFTWARE.

Except as contained in this notice, the name of a copyright holder shall
not be used in advertising or otherwise to promote the sale, use or other
dealings in these Data Files or Software without prior written
authorization of the copyright holder.
```
