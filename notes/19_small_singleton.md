# The small-singleton reduction for `H` on `I`

## 1. The triple

Let `H` be on `I = {1,2,3}` and put

```
z := x_1 + x_2 + x_3 = -(x_4 + x_5),        |z| small.
```

Then

```
(-z) + x_1 + (x_2 + x_3) = 0,        x_2 + x_3 = z - x_1.
```

This is a three-term equation with small term `z` and the two larger
terms `x_1` and `x_2+x_3`.  If the three terms are pairwise coprime,
Theorem 2.2 applies to the triple

```
a = |z|,   b = |x_1|,   c = |x_2+x_3|,
```

provided the signs line up.  In the orientation `0 < z < x_1` (which
holds in the prime family, `z=2`, `x_1=H`) it gives

```
log(|x_1|/|z|) / log_2^*(|x_1|)  ≤  exp( κ F(R_bc) ),
R_bc := rad( x_1 · (x_2+x_3) ) = rad( x_1 · (x_1-z) ).        (19.1)
```

**Important:** Theorem 2.2 uses `rad(bc)`, not `rad(abc)`.  The small
term `z` is **not** in `R_bc`.  The quantity

```
R_abc := rad( z · x_1 · (x_1-z) ) ≤ rad(z) · R_bc              (19.2)
```

with equality iff `gcd(z, x_1(x_1-z)) = 1` (in particular when
`d = gcd(z,x_1) = 1`, as in the prime family).  It is only an
**upper bound**.  Using
`R_abc` in place of `R_bc` inflates the family-A ratios by the factor
`rad(z)`; in the prime family `z=2`, by `2`.

The denominator `log_2^*` is not optional; Theorem 2.2 is stated with
it (note 20, (20.5)), and note 20 absorbs it separately.

## 2. The radical is not bounded by `R`

Let

```
R := rad(x_1 x_2 x_3 x_4 x_5).
```

`R_bc` contains `rad(x_1)`, which divides `R`, but also
`rad(x_1-z) = rad(x_2+x_3)`, an auxiliary sum.  Its primes need not lie
in `R`; `R_bc` can exceed `R`.

Prime-family examples (`z=2`, `x_1=H`, `R_bc=rad(H(H-2))`):

| `H` | `R` | `R_bc` | `R_bc/R` |
|---|---|---|---|
| 17 | 714 | 255 | 0.357 |
| 23 | 7590 | 483 | 0.064 |
| 13721 | 54 746 790 | 188 238 399 | 3.438 |

For `H=17`, `x_2+x_3=-15`, and the prime `5` is not in `R`; nevertheless
`R_bc=255≤R=714` because the new prime is small.  For `H=13721`,
`R_bc>R`.  So the question is quantitative: is `R_bc ≤ C R`, or at
least `R_bc ≤ R^{1+o(1)}`?

The old estimate `R_abc=rad(z·x_1·(x_1-z))` is the upper bound
`rad(z)·R_bc`; for `z=2` it doubles the family-A ratio.  The table in
the earlier version of this note used `R_abc`; its values were too
large by a factor 2.

## 3. Family A: numerical behaviour

For prime `H ≡ 5 (mod 6)`, `a=(H-3)/2`, `z=2`, the correct ratio is

```
R_bc/R = rad(H-2) / ( 3 · rad((H-1)/2) · rad((H-3)/2) ).        (19.3)
```

The factor `3` is `rad(x_4)=rad(3)`; `H` cancels because `R` contains
`H` and `R_bc` contains `H`.  The old formula had an extra factor `2`
from `rad(z)=2`.

Smooth-successor searches (`a+1` S-smooth, `H=2a+3` prime) give:

| `S` (primes) | smooth `b=a+1` | hits | max `R_bc/R` |
|---|---|---|---|
| `≤ 17` | 919 814 | 12 549 | `3.438` |
| `≤ 19` | 2 088 013 | 31 214 | `3.438` |
| `≤ 23` | 4 254 753 | 67 900 | `8.678` |
| `≤ 29` (`a ≤ 10^14`) | 4 633 644 | 86 446 | `29.145` |
| `≤ 31` (`a ≤ 10^14`) | 7 826 886 | 151 938 | `29.145` |
| `≤ 37` (`a ≤ 10^14`) | 12 408 241 | 248 798 | `29.145` |
| `≤ 31` (`a ≤ 10^15`) | 13 723 431 | 240 575 | `29.145` |

Record:

```
a = 84 397 424 534 527,
H = 168 794 849 069 057,

rad(a)     = 13 · 103 · 179 · 389,
rad(a+1)   = 2 · 7 · 17 · 29,
rad(2a+1)  = 3 · 5 · 11 · 211 · 1 616 112 299,

R_bc/R = rad(2a+1) / ( 3 · rad(a) · rad(a+1) )
       = 29.145... .
```

The earlier value `58.289` was `R_abc/R`, twice this.  The second
record is `8.678` at `a=13 287 035 238 784`.

**Retracted conjecture.**  The guess `R_abc/R ≤ 4573/665 ≈ 6.877` in
the old normalization (equivalently `R_bc/R ≤ 4573/1330 ≈ 3.438` at
`H=13721`) is **false**: the family-A record is `29.145`.  Any common
constant must be at least the family-B `153.374` (below), and whether
a uniform constant exists is open.

**What is not refuted.**  `R_bc ≤ R^{1+o(1)}` is not contradicted by
the data: for the `29.145` example,
`log(R_bc/R)/log R ≈ 0.055`, so `R_bc ≈ R^{1.055}`.  A subpolynomial
growth is still compatible with the searches.

## 4. Family B

This is the note 18/24 six-term family (`H` on `J`, triple
`(-1,H,-(H-1))`), not the `H`-on-`I` convention of §1.  For
`H=2a+3`, `z=-1`,

```
R_bc = rad(H · (H-1)),      R = rad(H · (H+1)/2 · (H-3)/2),
R_bc/R = rad(2(a+1)) / ( rad(a) · rad(a+2) ).                  (19.4)
```

Since `rad(z)=rad(-1)=1`, the old `R_abc` and `R_bc` coincide; the
family-B numbers are unaffected by the correction.

The old maximum `5.196` at `H=140453` (`a=5^2·53^2`,
`a+2=3^5·17^2`) is not the record.  Note 18's family is defined for
**every** `H≡5 (mod 12)`, not only prime `H`; the ratio formula does not
use primality of `H`.  A targeted search without the `H`-prime filter
(`S≤47`, `a≥2`, `a≤10^13`, 140 hits; 57 with `H` prime) finds the
same record, with second `19.694` at `a=9 447 152 317` (composite
`H`).  A separate run (`S≤53`, `a≥2`, `a≤10^12`) has 72 prime-`H`
hits and the same maximum.  The record is

```
a      = 7 263 025 = 5^2 · 7^4 · 11^2,        rad(a)   = 385,
a+2    = 7 263 027 = 3^11 · 41,                rad(a+2) = 123,
2a+2   = 14 526 052 = 2^2 · 37 · 61 · 1609,    rad(2a+2)= 7 263 026,
H      = 14 526 053   (prime, H ≡ 5 mod 12),

R_bc/R = 153.374004856... .
```

This `153.374` is for the note-24 triple with `z=-1` (the sum of the
three `I`-terms).  For the note-29 universal triple, which uses the
small pair `(-1,-1)` with sum `-2`, the same tuple gives
`R_bc^+ = rad(H(H-2))` and
`R_bc^+/R = (H-2)/47355 ≈ 306.75`; the two triples are different.

**Square structure.**  Both family-B records have `a=x^2` with
`x≡±1 (mod 6)` (so `a≡1 mod 6`):

```
x=265:   a=70 225,    a+2=3^5·17^2,    ratio 5.196,
x=2695:  a=7 263 025, a+2=3^11·41,     ratio 153.374.
```

For `a=x^2`, `R_bc/R = rad(2(x^2+1))/(rad(x)rad(x^2+2))`.  Large
ratios require `x` and `x^2+2` S-smooth; this is a Ramanujan–Nagell /
S-unit condition (notes 25/26).

A square search with `S≤61` must restrict to `x≡±1 mod6`; even `x`
give `a≡0` or `4 mod6`, not a family-B tuple (the six-term tuple fails
pairwise coprimality and the printed ratio is off by a factor 2).
With the correct restriction and no `H`-prime filter, there are 15
hits up to `x=3,037,000,499` (the largest `x` with `H<2^64`); the
maximum is still `153.374` at `x=2695`, the second `5.196` at
`x=265`.  The `H`-prime subset is `x=1,5,7,23,265,2695`.

## 5. What is needed

The small-singleton reduction gives the bound

```
log H ≤ exp(C F(R_bc)).                                       (19.5)
```

To turn this into the desired `log H ≪_ε R^ε`, one needs

```
R_bc ≤ C R        (or at least R_bc ≤ R^{1+o(1)}).             (19.6)
```

This is the radical estimate `R_bc = rad(x_1·(x_1-z)) ≤ C R`.

Without it, one only has the trivial bound

```
R_bc ≤ |x_1·(x_1-z)| ≤ H^2,                                  (19.7)
```

which gives a subexponential bound in `H`, not `R^ε`.

For fixed `S`, the S-unit theory gives a constant `C(S)`, but no
uniform `C`; see note 26.  The family-B square records are sparse
Ramanujan–Nagell solutions (note 25), consistent with the numerical
plateau.

The small-singleton route is not a formal consequence of Theorem 2.2;
it needs (19.6).
