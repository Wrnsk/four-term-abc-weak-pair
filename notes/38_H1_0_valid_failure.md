# H1_0 is false: a valid zero-pair family with `H` off all pairs

> **Update (note 42).**  Evertse's multi-term `S`-unit theorem shows
> that `rad(2^a+3^b+1)` is unbounded along this family, so linear H1_0
> is **false**, not merely "not refuted".  See
> `notes/42_linear_H1_false_Q_record.md` §1.

Note 35's zero-pair family had a nonzero small pair containing `H`,
so it was a partition artifact.  This note gives a different family
where the **only** small pair is the zero pair and `H` is off every
pair; the H1_0 ratio is unbounded.

## 1. The family

For even `a` and suitable `b`, put

```
A = 2^a,   B = 3^b,   H = A + B,
tuple:  (1, -1, H, -A, -B).
```

It sums to zero and is pairwise coprime.  `H > A,B` is the maximum.
The small pair is `(1,-1)` with sum `0`; all other pairs are large:

```
H - A = B,   H - B = A,   H ± 1,   A ± 1,   B ± 1,   |A - B|.
```

For `τ=1/2` and the table below, all of these exceed `T(H)` (in
particular `|A-B| > T(H)` for the three table rows), so `H` is off
every pair and `(1,-1)` is the only small pair.

## 2. The ratio

The zero pair gives the triple `(1,H,-(H+1))`, so

```
R_bc^+ = rad(H(H+1)) = rad(H)·rad(H+1),
R = rad(1·1·H·A·B) = rad(H)·rad(A)·rad(B) = 6·rad(H).
```

Hence

```
R_bc^+/R = rad(H+1)/6 = rad(A+B+1)/6.                        (38.1)
```

## 3. Values

```
a=20, b=12: H = 1580017, rad(H+1) = 143638,
            ratio = 23939.67,
a=24, b=15: H = 31126123, rad(H+1) = 15563062,
            ratio = 2593843.67,
a=30, b=19: H = 2236003291, rad(H+1) = 1118001646,
            ratio = 186333607.67.
```

The ratio grows with `a` (with dips when `H+1` has repeated factors).

## 4. Consequence

- Linear H1_0 is **false**: `rad(2^a+3^b+1)` is unbounded along this
  family by Evertse's multi-term `S`-unit theorem (note 42).
- The weak form `R_bc^+ ≤ R^{1+ε}` is a separate question.
- The **quadratic** H1_0_2 (`≤C R^2`) is open.  The H1_0 search record
  `(a,b)=(98,64)` has `Q=R_bc/R²=86.8055`; a finite `Q` does not
  refute an existential constant (notes 39 and 61).
- Together with note 37 (linear H1 false, quadratic H1_2 open), the
  radical route survives in **quadratic** form; the no-small-pair /
  full abc-type input is the alternative.

This is the valid counterpart of note 35's caution.
