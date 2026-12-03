# The square examples: a Ramanujan–Nagell equation

The family-B records of note 19 have `a = x^2`:

```
x = 265   -> a = 70 225,    a+2 = 70 227  = 3^5·17^2,   ratio 5.196,
x = 2695  -> a = 7 263 025, a+2 = 7 263 027 = 3^11·41,    ratio 153.374.
```

For `a=x^2`, the auxiliary radical is

```
R''/R = rad(2(x^2+1)) / (rad(x) · rad(x^2+2)),
H = 2x^2+3.
```

So the large family-B ratios come from solutions of the
**Ramanujan–Nagell-type equation**

```
x^2 + 2 = y,        y S-smooth,
```

with `x` also having small radical (in the records, `x` is itself
S-smooth).

## 1. A complete list for a small `S`

Take `S = {2,3,17,41}`.  Enumerating all S-smooth `y ≤ 10^16`
(14 611 values) and testing `y−2` for a square gives exactly 14
solutions:

| `x` | `y=x^2+2` | factorization of `y` | family-B ratio |
|---|---|---|---|
| 1 | 3 | `3` | 0.667 |
| 2 | 6 | `2·3` | 0.833 |
| 4 | 18 | `2·3^2` | (H not prime) |
| 5 | 27 | `3^3` | 1.733 |
| 7 | 51 | `3·17` | 0.028 |
| 10 | 102 | `2·3·17` | (H not prime) |
| 11 | 123 | `3·41` | (H not prime) |
| 22 | 486 | `2·3^5` | 7.348 |
| 24 | 578 | `2·17^2` | (H not prime) |
| 71 | 5043 | `3·41^2` | (H not prime) |
| 112 | 12546 | `2·3^2·17·41` | (H not prime) |
| 194 | 37638 | `2·3^2·17·41` | (H not prime) |
| 265 | 70227 | `3^5·17^2` | 5.196 |
| 2695 | 7263027 | `3^11·41` | **153.374** |

The list is complete for this `S` and this range because every
S-smooth `y` was enumerated.  The `x`-values are irregular:
`1,2,4,5,7,10,11,22,24,71,112,194,265,2695`; there is no visible
recurrence.

The two family-B records are the last two entries.  In particular,
`x=2695` is the largest solution for `S={2,3,17,41}` up to `10^16`;
this explains the numerical plateau at `153.374` for this `S`.

For the larger set `S ≤ 61`, a streaming square search over
`x ≤ 3·10^9` (the full range with `H=2x^2+3 < 2^64`) gives the same
10 hits; the maximum is still `x=2695`, and the new solutions
`x=23,82` have small ratios.  So the record is stable for this `S`
across the deterministic 64-bit range.

## 2. Why this is an S-unit problem

The ring `Z[√−2]` is a unique factorization domain, and

```
x^2 + 2 = (x + √−2)(x − √−2).
```

If `x` is odd, the two factors are coprime up to units, so each is an
S-unit times a square; if `x` is even, `x^2+2 = 2·m` with `m` odd and a
similar analysis applies.  Thus the solutions are **S-unit equations**
in `Z[√−2]`.

For a fixed finite `S`, the S-unit equation has only finitely many
solutions, and effective bounds are available via linear forms in
logarithms (Baker).  But:

- the bounds are enormous;
- the set of solutions depends on `S`;
- the examples show no simple parametric family.

## 3. Consequence for the radical ratio

The family-B records are sparse S-unit solutions, not a generic
construction.  This is consistent with the numerical plateau:
enlarging `S` adds few solutions, and the largest ones grow slowly.
It does **not** prove that `R''/R` is bounded; it identifies the
number-theoretic structure behind the large values.

A proof of `R'' ≤ C R` (or of `R'' ≤ R^{1+o(1)}`) for family B would
require a uniform effective bound for these S-unit equations as `S`
varies, which is far beyond the elementary toolkit.  This is the same
wall as in note 19, now in a more explicit form.  The fixed-`S`
finiteness and the resulting `C(S)` are discussed in note 26.
