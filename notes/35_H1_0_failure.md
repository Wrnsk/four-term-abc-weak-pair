# H1_0 fails: a family with growing radical ratio

## 1. The family

For `k ≥ 2` consider the `n=5` tuple

```
(1, -1, 2^k+1, -1, -2^k).
```

It sums to zero, is pairwise coprime, has `H = 2^k+1`, and the small
pair `(1,-1)` has zero sum.  The remaining triple is

```
2^k+1, -1, -2^k,        sum = 0.
```

## 2. The ratio

Let `b = 2^k`, `H = b+1`.  Then

```
R  = rad(1·1·H·1·b) = rad(H)·rad(b) = 2·rad(H),
R_bc^+ = rad(H(H+1)) = rad(H)·rad(H+1)
```

(the last equality because `gcd(H,H+1)=1`).  Hence

```
R_bc^+/R = rad(H+1)/2 = rad(2^k+2)/2 = rad(2(2^{k-1}+1))/2.
```

This is exactly the H1_0 quotient.

## 3. Values

```
k=19: H+1 = 524290 = 2·5·13·37·109,   rad = 524290,   ratio = 262145,
k=25: H+1 = 33554434 = 2·97·257·673,   rad = 33554434, ratio = 16777217,
k=35: H+1 = 34359738370 = 2·5·137·953·26317,
      rad = 34359738370, ratio = 17179869185.
```

The values grow roughly like `2^{k-1}` along the subsequence where
`2^{k-1}+1` is squarefree (or has a large radical); there are dips when
`2^{k-1}+1` has repeated factors, but the computed maximum keeps
growing.

## 4. Consequence

- H1_0 with a uniform constant `C` is **false** for every
  `C < 17 179 869 185`; the data already refute any small constant.
- The sequence strongly suggests that `rad(2^k+2)/2` is unbounded; in
  any case it is not bounded by any constant supported by the project's
  other data.
- Therefore the `n=5`, `z=0` case **cannot** be closed by the
  constant radical estimate H1_0.  It requires a different argument
  (full abc-type or no-small-pair input), or remains open.
- This also shows that `z=0` is not a technicality: it contains a
  family with a growing radical ratio, unlike the nonzero-small-pair
  records (`306.7479`).

The nonzero-small-pair H1 is a separate estimate and is not refuted by
this family (the family has `z=0`).
