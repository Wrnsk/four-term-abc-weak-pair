# H1 lower bound: a valid family with `H` off all small pairs

Note 36 recorded a family where the huge ratio came from choosing a
pair not containing `H`.  This note gives a different family where `H`
is genuinely off **every** small pair and the H1 ratio is large.  This
is a **lower bound** for the constant, not a proof that H1 is false:
H1 is existential in `C`, and a finite ratio only forces `C` to be
large.

## 1. The family

For even `a` and suitable `b`, put

```
A = 2^a,   B = 3^b,   H = A + B - 2,
tuple:  (1, 1, H, -A, -B).
```

It sums to zero.  For the tested pairs, `gcd(H,A)=gcd(H,B)=1`, and
`gcd(A,B)=1`, so the tuple is pairwise coprime.  `H > A,B` is the
maximum.  The small pair is `(1,1)` with sum `2`; the pairs containing
`H` have sums

```
H - A = B - 2,   H - B = A - 2,   H ± 1,
```

all large.  For `τ=1/2` and the table below, the minimum of these is
still `> T(H)` (checked numerically), so `H` is off every small pair.

## 2. The ratio

With the small pair `M={1,1}`, `z=2`, `L={H,-A,-B}`, `a=H`:

```
R  = rad(1·1·H·A·B) = rad(H)·rad(A)·rad(B) = 6·rad(H),
R_bc^+ = rad(H(H+2)) = rad(H)·rad(A+B)
```

(the last equality because `gcd(H,H+2)=gcd(H,2)=1`, `H` odd).  Hence

```
R_bc^+/R = rad(A+B)/6.                                       (37.1)
```

## 3. Values

```
a=20, b=12: A+B = 1580017, rad(A+B) = 1580017,
            H = 1580015, ratio = 263336.17,
a=24, b=15: A+B = 31126123, rad(A+B) = 4446589,
            ratio = 741098.17,
a=30, b=19: A+B = 2236003291 (rad = A+B),
            ratio = 372667215.17.
```

The ratio grows with `a` (with dips when `A+B` has repeated factors).
For `a=30`, `H` is off all small pairs and the H1 quotient is
`3.7·10^8`.

## 4. Consequence

- Linear H1 is **not refuted**: it fails for every `C < 3.7·10^8`, but
  a finite ratio does not prove that the ratio is unbounded.  H1 may
  still hold with a larger constant.
- The weak form `R_bc^+ ≤ R^{1+ε}` is likewise not refuted by a finite
  value.  If one had a sequence with `rad(H)` and `rad(A+B)` both of
  size `H`, then `R_bc^+ ≈ H²` and `R ≈ 6H`, so the exponent would
  approach `2`; no such infinite sequence is proved here.
- The **quadratic** H1_2 (`≤C R^2`) is open.  The valid example
  `(1,1,H,-2^18,-3^13)` has `Q=R_bc/R²=793.36`; a finite `Q` does not
  refute an existential constant, and `K=3.12>2` alone is not a
  refutation (note 39).
- H1_0 (`n=5,z=0`) has a similar large lower bound from note 38; it is
  not refuted, and its quadratic H1_0_2 is open.

This is the valid counterpart of note 36's caution.
