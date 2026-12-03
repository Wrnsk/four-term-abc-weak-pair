# H1 fails: a valid family with `H` off all small pairs

Note 36 recorded a family where the huge ratio came from choosing a
pair not containing `H`.  This note gives a different family where `H`
is genuinely off **every** small pair, and the H1 ratio still grows.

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
a=20, b=12: A+B = 1580017 (prime),
            H = 1580015, ratio = 263336.17,
a=24, b=15: A+B = 31126123 = 7·4446589? (rad 4446589),
            ratio = 741098.17,
a=30, b=19: A+B = 2236003291 (rad = A+B),
            ratio = 372667215.17.
```

The ratio grows with `a` (with dips when `A+B` has repeated factors).
For `a=30`, `H` is off all small pairs and the H1 quotient is
`3.7·10^8`.

## 4. Consequence

- Linear H1 is **false** for any constant `C < 3.7·10^8`; the sequence
  grows.
- Even `R_bc^+ ≤ R^{1+ε}` fails along such families when `rad(H)` and
  `rad(A+B)` are of size `H`: then `R_bc^+ ≈ H²` while `R ≈ 6H`.
- But the **quadratic** H1_2 (`≤C R^2`) is not refuted: the exponent is
  `K=log(R_bc)/log(R)≈1.85<2` (note 39).  So the linear route is dead,
  while the quadratic route remains open.
- H1_0 (`n=5,z=0`) is **also linearly false**, but for a different
  family: note 38 gives `(1,-1,H,-2^a,-3^b)` with only the zero pair;
  its quadratic H1_0_2 is open.

This is the valid counterpart of note 36's caution.
