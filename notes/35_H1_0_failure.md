# A partition caution for H1_0

An earlier version of this note claimed that H1_0 is false, using the
family `(1,-1,2^k+1,-1,-2^k)`.  That conclusion was **wrong**: the
family has a nonzero small pair containing `H`, so the reduction uses
that pair, not the zero pair, and the ratio is `1`, not
`rad(2^k+2)/2`.

This note records the correction.

## 1. The family

```
(1, -1, 2^k+1, -1, -2^k),        H = 2^k+1.
```

It has the zero pair `(1,-1)` and the **nonzero** small pair

```
(2^k+1, -2^k),        sum = 1.
```

The second pair contains `H`.

## 2. The wrong partition

If one insists on using the zero pair `(1,-1)` as `M`, then

```
R = 2·rad(H),        R_bc^+ = rad(H(H+2)),
R_bc^+/R = rad(2^k+2)/2,
```

which reaches `17 179 869 185` at `k=35`.  But this is **not** the
partition chosen by the reduction when a small pair containing `H`
exists.

## 3. The correct partition

Use the pair `L = {2^k+1, -2^k}` containing `H`; the complement is
`M = {1,-1,-1}`, with `z = -1`.  The universal triple is

```
z + a + w = -1 + (2^k+1) + (-2^k) = 0,
a = H,  w = -2^k.
```

Its theorem radical is

```
R_bc = rad(H·2^k) ≤ R,
```

so `R_bc/R = 1`.  The tuple is covered by the small-pair-containing-`H`
case (note 29/28), with no radical estimate needed.

## 4. Consequence

- The family does **not** refute H1_0.
- H1_0 is the estimate for the case where the **only** small pair is
  the zero pair and `H` is off it.  In this family `H` is on a nonzero
  small pair, so the case does not apply.
- H1_0 is **not refuted**; note 38 gives a different valid family
  `(1,-1,H,-2^a,-3^b)`, with only the zero pair and `H` off all pairs,
  whose ratio `1.86·10^8` is a **lower bound** on the constant.  The
  ratio above is a warning about choosing the wrong partition, not a
  refutation.
